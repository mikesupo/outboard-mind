"""Validate all deletion witnesses against the input text, independently of Lean."""
from itertools import permutations
from pathlib import Path
import re,hashlib
if not __debug__:raise RuntimeError('Enable assertions')
p=Path(__file__).resolve().parent
data=(p/'cover33_sym.txt').read_bytes()
assert hashlib.sha256(data).hexdigest()=='b4b8f4f6c8438d807b464de3488ff8c438140284ae5ca95a827db44d63c49061'
rows=[tuple(map(int,x.split()[1:])) for x in data.decode().splitlines() if x.startswith('WITNESS ')]
table=(p/'Repairs.lean').read_text(encoding='utf8').split('def seedTable : List (Code × List Nat) := [\n')[1].split(']\n\ndef code98')[0]
seeds=[]
for l in table.splitlines():
    m=re.fullmatch(r'  \(\(([0-9,]+)\),\[([0-9,]+)\]\),?',l)
    assert m,l
    row=tuple(map(int,m[1].split(',')))
    z=tuple(map(int,m[2].split(',')))
    assert row==rows[len(seeds)] and len(z)==15 and all(0<=v<3**21 for v in z)
    seeds.append(z)
assert len(seeds)==len(rows)==223
P=list(permutations(range(3)))
tot=0
for n,(row,words) in enumerate(zip(rows,seeds),1):
    es=[]
    for code,(a,b) in zip(row,[(1,2),(1,3),(1,4),(1,5),(2,4)],strict=True):
        for i in range(7):
            for j in range(3):
                es.append((3*i+j,3*((i+a)%7)+P[code//6][j],3*((i+b)%7)+P[code%6][j]))
    assert len(set(map(frozenset,es)))==105
    tested=0
    for k in range(105):
        ptn,u=divmod(k,21)
        t,j=divmod(u,3)
        code=words[3*ptn+j]
        if (n,ptn,j) in ((98,1,2),(106,3,0)):
            assert code==0
            continue
        labels=[code//3**((v-3*t)%21)%3 for v in range(21)]
        const=[i for i,(a,b,c) in enumerate(es) if labels[a]==labels[b]==labels[c]]
        assert const==[k],(n,k,const)
        tested+=1
    assert tested==(98 if n in (98,106) else 105)
    tot+=tested
assert tot==23401
print('PASS. 223 source rows and 3345 seed positions in order.')
print('PASS. 23401 translated assignments each isolate exactly the intended clue.')
print('14 deletions are outside the two cores. The core theorems handle those cases.')
