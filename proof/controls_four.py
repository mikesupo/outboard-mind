"""Targeted controls for the row 118 four-clue classification."""
from pathlib import Path
import sys,os,subprocess,tempfile
if not __debug__:raise RuntimeError('Enable assertions')
tests=[
('seed at origin','newSets4.contains (shift4 [(0,0,0),(1,0,2),(1,4,0),(3,6,0)] 0 0) = true',True),
('changed sheet','newSets4.contains (shift4 [(0,0,0),(1,0,1),(1,4,0),(3,6,0)] 0 0) = true',False),
('changed start','newSets4.contains (shift4 [(0,0,0),(1,0,2),(1,5,0),(3,6,0)] 0 0) = true',False),
('only three seeds','(seeds4.take 3).length * 21 = 84',False),
('triple plus one','extensions4.contains (full.take 4) = true',True),
('extension called indispensable','newSets4.contains (full.take 4) = true',False),
('all successful sets are extensions','extensions4.length = successful4.length',False),
('wrong four rule count','rules4.length = 503',False)]
with tempfile.TemporaryDirectory() as d:
 for title,target,good in tests:
    path=Path(d)/'Probe.lean'
    path.write_bytes(('import FourCases\nopen ECM Sheet33\nexample : '+target+' := by native_decide\n').encode())
    r=subprocess.run([sys.argv[1],path.name],cwd=d,env=dict(os.environ,LEAN_PATH=str(Path(sys.argv[2]).resolve())),capture_output=True,encoding='utf8')
    msg=r.stdout+r.stderr
    if good:assert r.returncode==0 and not msg,msg
    else:assert r.returncode!=0 and ('evaluated to false' in msg or 'is false' in msg),msg
    print('PASS' if good else 'REJECTED',title)
