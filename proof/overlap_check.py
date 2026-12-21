"""Independent integer check of all 223 values from the WITNESS file.
Use --lean LEAN_BIN BUILD_DIR to compare with all 39 values evaluated by Lean.
BUILD_DIR must contain freshly built modules. Use a directory you keep.
rebuild.py removes its own temporary build directory."""
from collections import defaultdict
from itertools import permutations
from pathlib import Path
import ast,hashlib,os,subprocess,sys,tempfile
import numpy as np
if not __debug__:raise RuntimeError('Enable assertions')
p=Path(__file__).resolve().parent
data=(p/'cover33_sym.txt').read_bytes()
assert hashlib.sha256(data).hexdigest()=='b4b8f4f6c8438d807b464de3488ff8c438140284ae5ca95a827db44d63c49061'
rows=[tuple(map(int,x.split()[1:])) for x in data.decode().splitlines() if x.startswith('WITNESS ')]
P=list(permutations(range(3)))
def value(row):
    incidence=np.zeros((105,21),dtype=np.int64)
    for k,code in enumerate(row):
        a,b=[(1,2),(1,3),(1,4),(1,5),(2,4)][k]
        for u in range(21):
            i,j=divmod(u,3)
            incidence[21*k+u,[u,3*((i+a)%7)+P[code//6][j],3*((i+b)%7)+P[code%6][j]]]=1
    assert np.all(incidence.sum(axis=1)==3)
    q=incidence@incidence.T
    assert np.array_equal(q,q.T) and q.max()==3
    # 105 terms of size at most 9 in each entry. Cubes and their sum fit.
    assert 105**2*(105*9)**3<2**63
    b=q@q
    return int((b**3).sum())
classes=defaultdict(list)
assert len(rows)==223
for i,row in enumerate(rows,1):
    classes[value(row)].append(i)
assert len(classes)==39
assert sorted(map(len,classes.values()))==[2,2,3]+[6]*36
assert next(g for g in classes.values() if 98 in g)==[98,106]
print('first_row,overlap_value,member_rows')
for v,group in classes.items():
    print(str(group[0])+','+str(v)+','+' '.join(map(str,group)))
if len(sys.argv)>1:
    assert len(sys.argv)==4 and sys.argv[1]=='--lean'
    with tempfile.TemporaryDirectory() as work:
        probe=Path(work)/'ReadValues.lean'
        probe.write_bytes(b'import Separate\nopen ECM\n#eval reps.map fingerprint\n')
        r=subprocess.run([sys.argv[2],probe.name],cwd=work,env=dict(os.environ,LEAN_PATH=str(Path(sys.argv[3]).resolve())),capture_output=True,encoding='utf8')
        assert r.returncode==0 and not r.stderr,r.stdout+r.stderr
        assert ast.literal_eval(r.stdout)==list(classes),r.stdout
    print('PASS. All 39 representative values match Lean in order.',file=sys.stderr)
