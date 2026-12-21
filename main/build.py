"""Verify the proposed two-module build in an empty directory. Use Python 3.12 and Lean 4.19.0."""
from pathlib import Path
import tempfile,sys,os,subprocess,hashlib
if not __debug__:raise RuntimeError("Enable Python assertions")
src=Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as folder:
    p=Path(folder)
    def lean(*args):
        r=subprocess.run([sys.argv[1],*args],cwd=p,env=dict(os.environ,LEAN_PATH=str(p)),capture_output=True,encoding='utf8')
        if r.returncode or r.stderr:raise RuntimeError(r.stdout+r.stderr)
        return r.stdout.strip()
    version=lean('--version')
    print(version)
    assert 'version 4.19.0' in version
    lines=[]
    for name,count,digest in [
        ('OutboardSpectrum',21,'95d9d5239792371fff2cc11cdc3d8222221cbe7f691a8f8d0c3fbb7f1ca39748'),
        ('AllCovers',9,'d973f9b938cfe5a35c466e7daacffefc70875d75a30adda2a562ce0e0de8cf68')]:
        f=name+'.lean'
        data=(src/f).read_bytes()
        assert hashlib.sha256(data).hexdigest()==digest
        (p/f).write_bytes(data)
        result=lean('-o',name+'.olean',f).splitlines()
        assert len(result)==count and all(r.startswith("'Outboard.") for r in result)
        for line in result:
            if line.endswith('does not depend on any axioms'):continue
            assert 'depends on axioms: [' in line and line.endswith(']')
            assert set(line.split('[')[1][:-1].split(', ')) <= {'propext','Classical.choice','Quot.sound'}
        lines.extend(result)
        print(f,'PASS',count,'declaration reports')
    assert lines==(src/'combined-lean.log').read_text(encoding='utf8').splitlines()
    print('PASS. All 30 reports match. Only the two reviewed modules were loaded from the project.')
