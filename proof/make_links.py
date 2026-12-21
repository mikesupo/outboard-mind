"""Reconstruct a map from each row to the earliest matching input row.
Run with --emit PATH to write a candidate Links.lean. Default compares bytes.
The Lean verifier checks every map directly against its own table."""
from itertools import permutations,product
from pathlib import Path
from collections import Counter
import sys,hashlib
if not __debug__:raise RuntimeError('Enable assertions')
p=Path(__file__).resolve().parent
data=(p/'cover33_sym.txt').read_bytes()
assert hashlib.sha256(data).hexdigest()=='b4b8f4f6c8438d807b464de3488ff8c438140284ae5ca95a827db44d63c49061'
rows=[tuple(map(int,x.split()[1:])) for x in data.decode().splitlines() if x.startswith('WITNESS ')]
P=list(permutations(range(3)))
V=list(product(range(7),range(3)))
steps=list(product(range(1,7),range(6)))
def inverse(step):
    m,k=step
    return pow(m,-1,7),P.index(tuple(P[k].index(i) for i in range(3)))
def archive(row):
    return [((i,j),((i+a)%7,P[c//6][j]),((i+b)%7,P[c%6][j]))
        for (a,b),c in zip([(1,2),(1,3),(1,4),(1,5),(2,4)],row,strict=True) for i,j in V]
def image(es,step):
    m,k=step
    f={(i,j):(m*i%7,P[k][j]) for i,j in V}
    return frozenset(frozenset(f[x] for x in e) for e in es)
def fmt(c):return '('+','.join(map(str,c))+')'
reps={}
links=[]
counts=Counter()
for i,row in enumerate(rows,1):
    es=archive(row)
    for t in steps:
        key=image(es,t)
        if key in reps:
            j=reps[key]
            break
    else:
        t=(1,0)
        j=i
        reps[image(es,t)]=i
    inv=inverse(t)
    assert image(archive(rows[j-1]),inv)==image(es,(1,0))
    counts[j]+=1
    links.append('('+fmt(row)+','+fmt(rows[j-1])+','+','.join(map(str,t+inv))+')')
assert len(links)==223 and len(reps)==39 and Counter(counts.values())=={6:36,3:1,2:2}
print('PASS. 223 forward and 223 inverse maps verified. Group sizes 36 x 6, 1 x 3, 2 x 2.')
print('Representative positions',*counts)
out="""/- Every Clue Matters | Michael S. Moniz | S.A.I.L. private
   Candidate maps from make_links.py. Verified independently by Reduction.lean. -/
import Transport
namespace ECM
abbrev Link := Code × Code × Nat × Nat × Nat × Nat
def reps : List Code := [
  """+',\n  '.join(fmt(rows[i-1]) for i in counts)+"""]
def links : List Link := [
  """+',\n  '.join(links)+"""]
theorem link_count : links.length = 223 := by rfl
#print axioms link_count
end ECM
"""
if len(sys.argv)==3 and sys.argv[1]=='--emit':
    with open(sys.argv[2],'xb') as f:f.write(out.encode())
else:
    assert len(sys.argv)==1 and (p/'Links.lean').read_bytes()==out.encode()
    print('PASS. Reconstructed Links.lean matches byte for byte.')
