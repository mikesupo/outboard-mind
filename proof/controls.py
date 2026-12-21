"""Run after a local build of Mirror.lean and its dependencies. Use python -I -X utf8 controls.py LEAN_BIN MODULE_DIR."""
from pathlib import Path
import sys,tempfile,subprocess,os
if not __debug__:raise RuntimeError('Enable assertions')
p=Path(sys.argv[2]).resolve()
tests=[
('positive','core.length = 98 ∧ exceptional.length = 105',True),
('wrong core size','core.length = 97',False),
('drop the wrong seven','sameSet core ((indices.filter (fun x => !(x.1 == 1 && x.2.2 == 1))).map (edge row98)) = true',False),
('claim that two deletions suffice for the printed balanced witness','count full w118 ≤ 2',False),
('the core witness saves another deletion','count core wc ≤ 5',False),
('the row 98 witness saves another deletion','count exceptional w98 ≤ 6',False),
('omit the sheet renaming','sameSet (other.map (fun e => let f := fun a : V => (a.1,2-a.2); (f e.1,f e.2.1,f e.2.2))) (archive row106) = true',False),
('remove a core clue and retain all individual isolation targets','core.all (fun e => (withoutEdge core (edge row98 (0,0,0))).contains e) = true',False)]
with tempfile.TemporaryDirectory() as d:
 for name,claim,ok in tests:
    tmp=Path(d)/'Test.lean'
    tmp.write_bytes(('import Mirror\nopen ECM Sheet33\nexample : '+claim+' := by native_decide\n').encode())
    r=subprocess.run([sys.argv[1],tmp.name],cwd=d,env=dict(os.environ,LEAN_PATH=str(p)),capture_output=True,encoding='utf8')
    msg=r.stdout+r.stderr
    if ok:assert r.returncode==0 and not msg,msg
    else:assert r.returncode!=0 and ('evaluated to false' in msg or 'is false' in msg),msg
    print('PASS' if ok else 'REJECTED',name)
print('Controls passed.')
