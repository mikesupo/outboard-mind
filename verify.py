"""Run from the extracted kit. Supply an absolute Lean 4.19.0 executable for a full rebuild."""
from pathlib import Path
import hashlib,sys,subprocess
if not __debug__: raise RuntimeError('Enable assertions')
root=Path(__file__).resolve().parent
for line in (root/'SHA256SUMS').read_text(encoding='utf8').splitlines():
    h,n=line.split('  ',1)
    if hashlib.sha256((root/n).read_bytes()).hexdigest()!=h:raise ValueError(n)
print('PASS. File digests match SHA256SUMS.',flush=True)
def run(n,*args,compare=None):
    print(n,flush=True)
    r=subprocess.run([sys.executable,'-I','-X','utf8',str(root/n),*args],cwd=root,check=True,stdout=subprocess.PIPE if compare else None)
    if compare:
        if r.stdout.decode('utf8').splitlines()!=(root/'proof'/compare).read_text(encoding='utf8').splitlines():
            raise ValueError('Output differs from '+compare)
        print('PASS. Output matches',compare,flush=True)
if len(sys.argv)>2:raise ValueError('Expected at most one argument, an absolute Lean executable path.')
for n in ['verify_freeze.py','check_main.py','check.py','main/spectrum_check.py']:run(n)
for n,log in [('check_rows','rows.log'),('test_transport','test_transport.log'),('make_links','make_links.log'),('check_deletions','deletions.log'),('crosscheck','crosscheck.log'),('overlap_check','overlap.csv'),('check_minima','minima.log'),('check_sets','sets.csv'),('check_four','fourpy.log')]:
    run('proof/'+n+'.py',compare=log)
if len(sys.argv)==2:
    run('main/build.py',sys.argv[1])
    run('verify_freeze.py',sys.argv[1])
    print('PASS. Python checks, both Lean builds and controls.')
else:print('PASS. Python checks only. Supply the Lean executable to include both builds and controls.')
