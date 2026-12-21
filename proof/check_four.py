"""Direct rule enumeration and a separate scan of all 4,780,230 choices."""
from pathlib import Path
from itertools import permutations, combinations, product
from collections import Counter
from math import comb
import hashlib
import numpy as np
if not __debug__: raise RuntimeError('Enable assertions')
p=Path(__file__).resolve().parent
raw=(p/'cover33_sym.txt').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='b4b8f4f6c8438d807b464de3488ff8c438140284ae5ca95a827db44d63c49061'
rows=[tuple(map(int,l.split()[1:])) for l in raw.decode().splitlines() if l.startswith('WITNESS ')]
assert len(rows)==223 and rows[117]==(18,3,3,3,0)
P=list(permutations(range(3)))
def edges(row):
    for z,(a,b) in zip(row,[(1,2),(1,3),(1,4),(1,5),(2,4)],strict=True):
        for i,j in product(range(7),range(3)):
            yield 3*i+j,3*((i+a)%7)+P[z//6][j],3*((i+b)%7)+P[z%6][j]
def hits(row,W):
    return np.stack([(W[a]==W[b]) & (W[b]==W[c]) for a,b,c in edges(row)])
def sets(bad,n):
    return Counter(tuple(map(int,np.flatnonzero(bad[:,j]))) for j in np.flatnonzero(bad.sum(axis=0)==n))
def bundles(patterns):
    return {tuple(range(a,a+3)) for z in patterns for a in range(21*(z-1),21*z,3)}
W=np.array(list(product(P,repeat=7)),dtype=np.uint8).reshape(-1,21).T.copy()
assert W.shape==(21,279936)
bad=hits(rows[117],W)
assert bad.sum(axis=0).min()==3
three,four=sets(bad,3),sets(bad,4)
assert set(three)==bundles([1,2,4]) and Counter(three.values())=={6:7,12:14}
assert len(four)==84 and set(four.values())=={6}
seeds=[(0,23,33,81),(0,27,68,75),(0,68,70,84),(0,23,40,99)]
def translate(t,a,b):
    return tuple(sorted(21*(x//21)+3*((x//3+a)%7)+(x+b)%3 for x in t))
generated=[translate(t,a,b) for t in seeds for a,b in product(range(7),range(3))]
assert len(generated)==len(set(generated))==84 and set(generated)==set(four)
# Every rule with <=4 monochromatic clues is accounted for above.
# Test each four-subset for a contained triple and separately for an exact hit.
ext=set()
found=set()
total=0
for a,b,c,d in combinations(range(105),4):
    total+=1
    if (a,b,c) in three or (a,b,d) in three or (a,c,d) in three or (b,c,d) in three:
        ext.add((a,b,c,d))
    if (a,b,c,d) in four: found.add((a,b,c,d))
assert total==comb(105,4)
assert found==set(four) and not (ext & found)
assert len(ext)==2142 and len(ext | found)==2226
assert ext=={tuple(sorted(t+(i,))) for t in three for i in range(105) if i not in t}
print('PASS. Row 118, all 279936 labeled rules. Exactly 210 with three hits and 504 with four.')
print('PASS.',total,'four-subsets checked. 2142 extensions and 84 indispensable sets, disjoint, total 2226.')
print('PASS. Four seeds generate 84 distinct sets by 7 x 3 shifts. Six labeled rules per set.')
# With column zero fixed, each normalized rule has exactly six renamings.
V=W[:,:6**6].copy()
assert np.all(V[:3]==np.array([[0],[1],[2]]))
matching=[]
for i,row in enumerate(rows,1):
    triples=sets(hits(row,V),3)
    if triples.keys()==three.keys():
        matching.append(i)
        assert {t:6*n for t,n in triples.items()}==(three if i==118 else {t:6 for t in three})
    if i==2: assert set(triples)==bundles([2,3,4])
    if i==145: assert set(triples)==bundles([2,4,5])
assert matching==[118,126,133]
print('PASS. Exactly rows 118, 126 and 133 share those 21 positions. Rows 126 and 133 have six rules on each.')
print('PASS. Paper patterns 2/3/4 on row 2 and 2/4/5 on row 145.')
