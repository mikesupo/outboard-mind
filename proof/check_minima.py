"""Independent direct enumeration on every literal row. Requires NumPy."""
from itertools import permutations, product
from collections import Counter
from pathlib import Path
from ast import literal_eval
import csv, hashlib, numpy as np
if not __debug__: raise RuntimeError('Enable assertions')
p=Path(__file__).resolve().parent
data=(p/'cover33_sym.txt').read_bytes()
assert hashlib.sha256(data).hexdigest()=='b4b8f4f6c8438d807b464de3488ff8c438140284ae5ca95a827db44d63c49061'
rows=[tuple(map(int,x.split()[1:])) for x in data.decode().splitlines() if x.startswith('WITNESS ')]
assert len(rows)==len(set(rows))==223
classes=list(csv.DictReader((p/'overlap.csv').read_text().splitlines()))
claims=literal_eval((p/'MinTests.lean').read_text().split('def claims : List Claim := ')[1].split('\n\ntheorem')[0])
assert len(claims)==len(classes)==39
P=list(permutations(range(3)))
# Relabeling by the inverse of the first column fixes it to 012.
# Every normalized rule therefore represents exactly six named rules.
W=np.array([(P[0],)+w for w in product(P,repeat=6)],dtype=np.uint8).reshape(-1,21).T.copy()
assert W.shape==(21,46656)
def clues(row):
    for c,(a,b) in zip(row,[(1,2),(1,3),(1,4),(1,5),(2,4)],strict=True):
        for i,j in product(range(7),range(3)):
            yield (3*i+j,3*((i+a)%7)+P[c//6][j],3*((i+b)%7)+P[c%6][j])
def hits(row,w):
    return [i for i,(a,b,c) in enumerate(clues(row)) if w[a]==w[b]==w[c]]
results={}
for i,row in enumerate(rows,1):
    score=np.zeros(W.shape[1],dtype=np.uint8)
    for a,b,c in clues(row):
        score+=(W[a]==W[b]) & (W[a]==W[c])
    k=int(score.min())
    results[i]=(k,6*int((score==k).sum()))
previous=list(csv.DictReader((p/'balanced.csv').read_text().splitlines()))
assert len(previous)==223
for i,r in enumerate(previous,1):
    assert int(r['row'])==i
    assert results[i]==(int(r['minimum']),int(r['labeled_minimizers']))
    w=tuple(map(int,r['labels_by_base_then_sheet']))
    assert len(w)==21 and all(w[t:t+3] in P for t in range(0,21,3))
    h=hits(rows[i-1],w)
    assert len(h)==results[i][0] and h==list(map(int,r['bad_indices_pattern_then_column_then_sheet_zero_based'].split()))
seen=[]
for (row,k,z),r in zip(claims,classes,strict=True):
    i=int(r['first_row'])
    assert row==rows[i-1] and k==results[i][0]
    assert len(z)==7 and all(0<=j<6 for j in z)
    assert len(hits(row,sum((P[j] for j in z),())))==k
    members=list(map(int,r['member_rows'].split()))
    assert i==members[0] and all(results[j]==results[i] for j in members)
    seen+=members
assert sorted(seen)==list(range(1,224))
assert Counter(k for _,k,_ in claims)=={3:20,4:6,5:5,6:6,7:2}
assert Counter(k for k,_ in results.values())=={3:117,4:36,5:30,6:36,7:4}
assert results[118]==(3,210)
assert hits(rows[117],tuple(map(int,'012012120012012120201')))==[30,31,32]
print('PASS. 223 rows x 46656 normalized rules. All 223 minima, multiplicities and witnesses agree with balanced.csv.')
print('PASS. All 39 claims and witnesses match. Member rows share the same minimum and multiplicity.')
print('Budget         3   4   5   6   7')
print('Rows         117  36  30  36   4')
print('Types         20   6   5   6   2')
print('PASS. Row 118 has 210 labeled optima. Printed witness hits exactly 30, 31, 32 (zero-based).')
