from pathlib import Path
from itertools import product
import numpy as np,hashlib,re,math
from pypdf import PdfReader
p=Path(__file__).resolve().parent
r=p/'proof'
d={a.name:a.read_bytes() for a in r.iterdir() if a.is_file()}
assert len(d)==65
assert (p/'proof.sha256').read_bytes()==''.join(hashlib.sha256(b).hexdigest()+'  '+n+'\n' for n,b in sorted(d.items())).encode()
# Recompute the small graph in the manuscript directly from the word restrictions.
x=np.array(list(product(range(3),repeat=7)),dtype=np.int8)
x=x[~((x==np.roll(x,-2,axis=1))&(x==np.roll(x,-4,axis=1))).any(axis=1)]
a=np.ones((len(x),len(x)),bool)
for i in range(7):
 for j,k in [(2,1),(1,3),(1,4),(1,5)]:
    a &= ~((x[:,i,None]==x[:,(i+j)%7,None])&(x[:,i,None]==x[None,:,(i+k)%7]))
n=int(a.sum(axis=0)@a.sum(axis=1))
assert [len(x),a.sum(),n]==[1134,45822,824460]
assert not any((a[j]&a[:,i]).any() for i,j in zip(*a.nonzero()))
print('PASS. 1134 legal words, 45822 arrows, 824460 two-step walks and zero closed three-step walks.')
s=(p/'SAIL_Every_Clue_Matters_v1_0.txt').read_text(encoding='utf8')
w=re.findall(r'^([1-5]) \| ([012]{7}) \| ([012]{7}) \| ([012]{7})$',s,re.M)
assert len(w)==5
def hits(A):
 out=[]
 for pattern,(u,v,jump) in enumerate([(2,1,1),(1,3,1),(1,4,1),(1,5,1),(2,4,0)],1):
    for i,j in product(range(7),range(3)):
        if A[i,j]==A[(i+u)%7,j]==A[(i+v)%7,(j+jump)%3]:
            out.append((pattern,i,j))
 return out
for k,*ws in w:
 for a,b in product(range(7),range(3)):
    assert hits({(i,j):ws[(j-b)%3][(i-a)%7] for i,j in product(range(7),range(3))})==[(int(k),a,b)]
Z=next(l for l in s.splitlines() if l.startswith('012       012')).split()
assert hits({(i,j):Z[i][j] for i,j in product(range(7),range(3))})==[(2,3,j) for j in range(3)]
print('PASS. Five printed witnesses, all 105 translations, balanced example at positions 30,31,32.')
assert math.comb(105,3)==187460 and math.comb(105,4)==4780230
assert 7*6+14*12==210 and 221*105+2*98==23401
refs=[a.strip() for line in s.splitlines() if line.startswith('Lean    ') for a in line[8:].split('/')]
names=re.findall(r"^'([^']+)'",d['checked.log'].decode(),re.M)
assert all(any(n==t or n.endswith('.'+t) for n in names) for t in refs),[t for t in refs if not any(n.endswith('.'+t) for n in names)]
print('PASS.',len(refs),'proof references checked against Lean dependency log.')
pdf=PdfReader(p/'SAIL_Every_Clue_Matters_v1_0.pdf')
assert len(pdf.pages)==8 and pdf.metadata.author=='Michael S. Moniz'
for i,page in enumerate(pdf.pages):
 t=page.extract_text()
 assert 'Michael S. Moniz' in t and 'LEAN' in t and '\ufffd' not in t and 'PREPRINT SUPPLEMENT' in t
 assert all(name in t for name in [l for l in s.splitlines() if l.startswith('Lean    ')][i][8:].split('   /   '))
print('PASS. Eight pages with author line, preprint status and theorem names.')
