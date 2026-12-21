"""Exercise the renaming theorem and a failure when duplicate clues are allowed."""
from itertools import permutations, product
from pathlib import Path
from random import Random
from collections import Counter
if not __debug__: raise RuntimeError('Enable assertions')
p=Path(__file__).resolve().parent
rows=[tuple(map(int,t.split()[1:])) for t in (p/'cover33_sym.txt').read_text(encoding='utf8').splitlines() if t.startswith('WITNESS ')]
V=list(product(range(7),range(3)))
P=list(permutations(range(3)))
patterns=[(1,2),(1,3),(1,4),(1,5),(2,4)]
def archive(row):
    return [((i,j),((i+a)%7,P[c//6][j]),((i+b)%7,P[c%6][j]))
            for c,(a,b) in zip(row,patterns,strict=True) for i,j in V]
def keys(es): return Counter(frozenset(e) for e in es)
def count(es,w): return sum(w[a]==w[b]==w[c] for a,b,c in es)
def balanced(w): return all(len({w[i,j] for j in range(3)})==3 for i in range(7))
def rename(es,f): return [(f[c],f[a],f[b]) for a,b,c in reversed(es)]
r=Random(190326)
assert len(rows)==223
for row in rows:
    s=archive(row)
    cols=r.sample(range(7),7)
    sheets=r.choices(P,k=7)
    f={(i,j):(cols[i],sheets[i][j]) for i,j in V}
    g={y:x for x,y in f.items()}
    t=rename(s,f)
    assert len(g)==21 and len(keys(s))==105 and keys(rename(t,g))==keys(s)
    for trial in range(16):
        labels=r.choices(P,k=7)
        w={(i,j):labels[i][j] if trial%2 else r.randrange(3) for i,j in V}
        pull={x:w[f[x]] for x in V}
        assert balanced(pull)==balanced(w) and count(s,pull)==count(t,w)
print('PASS. 223 archives, 3568 labelings, permuted columns, sheets, clues and positions.')
s=archive(rows[97])
t=archive(rows[105])
f={(i,j):((-i)%7,2-j) for i,j in V}
assert keys(rename(s,f))==keys(t) and keys(rename(t,f))==keys(s)
print('PASS. Mirror carries rows 98 and 106 both ways as unordered triples.')
# Duplicate the first clue. Incidence is unchanged but its solid contribution doubles.
u=s+[s[0]]
assert set(keys(s))==set(keys(u)) and keys(s)!=keys(u)
shift={i:j for i,j in s[0]}
w={(i,j):(j-shift.get(i,0))%3 for i,j in V}
assert balanced(w) and count(u,w)==count(s,w)+1
print('PASS. Duplicate preserves membership and balance but changes the count by one.')
