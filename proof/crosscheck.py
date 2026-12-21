"""Independent row, witness and balance replay. Python 3.12 and NumPy."""
from itertools import permutations, product
from pathlib import Path
import numpy as np, hashlib, csv, re
from collections import Counter
if not __debug__: raise RuntimeError('Enable assertions')
root=Path(__file__).resolve().parent
src=(root/'cover33_sym.txt').read_bytes()
assert hashlib.sha256(src).hexdigest()=='b4b8f4f6c8438d807b464de3488ff8c438140284ae5ca95a827db44d63c49061'
rows=[tuple(map(int,l.split()[1:])) for l in src.decode().splitlines() if l.startswith('WITNESS ')]
assert len(rows)==223 and len(set(rows))==223
assert [rows[k-1] for k in (98,106,118)]==[(9,0,19,27,9),(9,27,19,0,9),(18,3,3,3,0)]
P=list(permutations(range(3)))
def make(n):
    triples={}
    for p,((a,b),val) in enumerate(zip([(1,2),(1,3),(1,4),(1,5),(2,4)],rows[n-1])):
        for i,j in product(range(7),range(3)):
            e=tuple(sorted((3*i+j,3*((i+a)%7)+P[val//6][j],3*((i+b)%7)+P[val%6][j])))
            triples[e]=(p,i,j)
    assert len(triples)==105
    return triples
A,B,D=map(make,(98,106,118))
def reduced(edges,p,j):
    r={e for e,(q,_,k) in edges.items() if (q,k)!=(p,j)}
    assert len(r)==98
    return r
a,b=reduced(A,1,2),reduced(B,3,0)
def mirror(edges):
    return {tuple(sorted(3*((-(v//3))%7)+2-v%3 for v in e)) for e in edges}
assert mirror(A)==set(B) and mirror(a)==b
strings=re.findall(r'\[([0-2](?:,[0-2]){20})\]',(root/'UniqueCore.lean').read_text(encoding='utf8'))
assert len(strings)==14
seen=set()
for s in strings:
    f=list(map(int,s.split(',')))
    for t in range(7):
        g=f[-3*t:]+f[:-3*t]
        hits=[e for e in A if len({g[x] for x in e})==1]
        assert len(hits)==1
        seen.add(hits[0])
assert seen==a
print('PASS. Input rows 98, 106, 118. Both mirror maps. All 98 one-exception witnesses.')
# Independent pass without fixing the names in column zero.
labels=np.array(list(product(P,repeat=7)),dtype=np.int8).reshape(-1,21).T.copy()
assert labels.shape==(21,279936)
print('Balanced labelings per instance',labels.shape[1])
for name,edges,k,n in [('118',D,3,210),('98',A,7,5796),('106',B,7,5796),('core 98',a,6,4536),('core 106',b,6,4536)]:
    count=np.zeros(labels.shape[1],dtype=np.int16)
    for i,j,t in edges:count+=((labels[i]==labels[j]) & (labels[i]==labels[t]))
    assert int(count.min())==k and int((count==k).sum())==n
    print(name,'minimum',k,'minimizers',n)
w=list(map(int,'012012120012012120201'))
assert {D[e] for e in D if len({w[x] for x in e})==1}=={(1,3,j) for j in range(3)}
print('PASS. Row 118 witness hits only pattern 2 at column 3, on all sheets.')
