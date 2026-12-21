"""Connect the literal Lean input to the WITNESS file and replay incidence in Python."""
from pathlib import Path
from itertools import combinations, permutations, product
from collections import defaultdict
from hashlib import sha256
import re
if not __debug__:raise RuntimeError('Enable assertions')
p=Path(__file__).resolve().parent
b=(p/'cover33_sym.txt').read_bytes()
assert sha256(b).hexdigest()=='b4b8f4f6c8438d807b464de3488ff8c438140284ae5ca95a827db44d63c49061'
rows=[tuple(map(int,t.split()[1:])) for t in b.decode().splitlines() if t.startswith('WITNESS ')]
def parsed(text):
    block=text.split('def listed : List Code := [',1)[1].split(']',1)[0]
    inside=re.findall(r'\((\d+,\d+,\d+,\d+,\d+)\)',block)
    assert re.sub(r'\s+','',block)==','.join('('+s+')' for s in inside)
    return [tuple(map(int,s.split(','))) for s in inside]
lean=(p/'Listed.lean').read_text(encoding='utf8')
assert parsed(lean)==rows and len(set(rows))==len(rows)==223
assert parsed(lean.replace('(0,8,20,26,11)','(0,8,20,26,10)',1))!=rows
print('PASS. All 223 WITNESS tuples identical in order. Changed tuple detected.')
vertices=set(product(range(7),range(3)))
missing={frozenset((x,y)) for x,y in combinations(vertices,2) if x[0]==y[0]}
assert len(missing)==21
allpairs={frozenset(pair) for pair in combinations(vertices,2)}
P=list(permutations(range(3)))
for idx,row in enumerate(rows,1):
    edges=set()
    for code,(a,b) in zip(row,[(1,2),(1,3),(1,4),(1,5),(2,4)],strict=True):
        assert 0<=code<36
        f,g=divmod(code,6)
        for i,j in vertices:
            edges.add(frozenset(((i,j),((i+a)%7,P[f][j]),((i+b)%7,P[g][j]))))
    assert len(edges)==105
    groups=defaultdict(list)
    for e in edges:groups[frozenset(v[0] for v in e)].append(e)
    assert len(groups)==35
    for base,tri in groups.items():
        assert len(base)==len(tri)==3 and set.union(*map(set,tri))==set(product(base,range(3)))
    present={frozenset(pair) for e in edges for pair in combinations(e,2)}
    assert allpairs-present==missing
    assert all(any(frozenset((x,z)) in present and frozenset((z,y)) in present
                   for z in vertices) for x,y in product(vertices,repeat=2))
print('PASS. Each of 223 rows has 105 distinct triples above 35 base triples.')
print('PASS. Each has exactly 21 missing pairs, all within columns, and a two-step connection for every ordered pair.')
