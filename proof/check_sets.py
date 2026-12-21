"""Recount each archive separately. Use zero-based clue positions in source order."""
from collections import Counter
from itertools import combinations, permutations, product
import hashlib, csv, math
from pathlib import Path
import numpy as np
if not __debug__: raise RuntimeError('Enable assertions')
p=Path(__file__).resolve().parent
raw=(p/'cover33_sym.txt').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='b4b8f4f6c8438d807b464de3488ff8c438140284ae5ca95a827db44d63c49061'
rows=[tuple(map(int,l.split()[1:])) for l in raw.decode().splitlines() if l.startswith('WITNESS ')]
previous=list(csv.DictReader((p/'balanced.csv').read_text().splitlines()))
assert len(rows)==len(previous)==223
P=list(permutations(range(3)))
# One rule per orbit. The first column has all three labels, so all
# six renamings are distinct and leave the entire deletion set fixed.
W=np.array([(P[0],)+w for w in product(P,repeat=6)],dtype=np.uint8).transpose(1,2,0).copy()
assert W.shape==(7,3,46656)
total=0
print('row,minimum,labeled_rules,distinct_sets,sets_with_6_rules,sets_with_12_rules,sets_with_other_counts')
for i,(row,prior) in enumerate(zip(rows,previous,strict=True),1):
    bad=[]
    for code,(a,b) in zip(row,[(1,2),(1,3),(1,4),(1,5),(2,4)],strict=True):
        left,right=divmod(code,6)
        for t,j in product(range(7),range(3)):
            x=W[t,j]
            bad.append((x==W[(t+a)%7,P[left][j]]) & (x==W[(t+b)%7,P[right][j]]))
    bad=np.array(bad,dtype=bool)
    counts=bad.sum(axis=0)
    k=int(counts.min())
    ways=Counter(tuple(map(int,np.flatnonzero(bad[:,j]))) for j in np.flatnonzero(counts==k))
    named={key:6*m for key,m in ways.items()}
    assert all(len(key)==k for key in named)
    assert (i,k,sum(named.values()))==tuple(int(prior[n]) for n in ['row','minimum','labeled_minimizers'])
    m=Counter(named.values())
    total+=len(named)
    print(i,k,sum(named.values()),len(named),m[6],m[12],len(named)-m[6]-m[12],sep=',')
    if i==118:
        expected={tuple(range(s,s+3)):6 if pattern==0 else 12
                  for pattern in (0,1,3) for t in range(7) for s in [21*pattern+3*t]}
        assert expected==named and len(named)==21 and m=={6:7,12:14}
        assert named[(30,31,32)]==12
        assert math.comb(105,3)==187460
        # Independently test every triple against the optimal-rule masks.
        # No other rule can possibly fit into a deletion budget of three.
        optimal=bad[:,counts==3]
        assert optimal.shape==(105,35)
        bits=[sum(1<<int(j) for j in np.flatnonzero(line)) for line in optimal]
        found={}
        for a,b,c in combinations(range(105),3):
            overlap=bits[a]&bits[b]&bits[c]
            if overlap: found[a,b,c]=6*overlap.bit_count()
        assert found==named
assert total==9639
