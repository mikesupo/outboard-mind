"""Small exact checks for the rank-offset theorem. Stdlib, no network.
The search routines in solver.py are the two functions by Claude (review 01).
This file and the test designs were prepared by ChatGPT after the review."""
import csv, io, math, itertools, hashlib
from collections import Counter
from pathlib import Path
import sys
if sys.flags.isolated:
    sys.path.insert(0,str(Path(__file__).resolve().parent))
from solver import exact_xstar
ROOT=Path(__file__).resolve().parent
def check(k,m,s):
    d=k*(m-1)+1
    records=set(itertools.product(range(d),range(k)))
    C=[frozenset((b,(t+s[i])%k) for i,b in enumerate(reversed(bases)))
         for bases in itertools.combinations(range(d),m) for t in range(k)]
    assert len(C)==len(set(C))==k*math.comb(d,m)
    assert all(len(q)==m for q in C)
    assert Counter(v for q in C for v in q)=={r:math.comb(d-1,m-1) for r in records}
    got,nodes=exact_xstar(C,records,k)
    want=max(Counter(x%k for x in s).values())
    assert got==want,(k,m,s,want,got)
    return [k,m,' '.join(map(str,s)),len(records),len(C),want,got,nodes]
def main():
    buf=io.StringIO()
    f=csv.writer(buf,lineterminator='\n')
    f.writerow(['test','k','m','offsets','records','clues','predicted','exact','nodes'])
    n1=n2=0
    for k,m in [(2,2),(2,3),(2,4),(2,5),(3,2),(3,3),(3,4),(4,2),(4,3)]:
        for s in itertools.product(range(k),repeat=m):
            row=check(k,m,s)
            f.writerow(['all']+row)
            n1+=1
    print('All rank vectors across 9 pairs',n1,flush=True)
    for k,m in [(2,2),(2,3),(2,4),(2,5),(2,6),(3,2),(3,3),(3,4),(3,5),(4,2),(4,3),(4,4),(5,2),(5,3)]:
        for r in range((m+k-1)//k,m+1):
            s=[i//r for i in range(m)]
            row=check(k,m,s)
            assert row[-2]==r
            f.writerow(['blocks']+row)
            n2+=1
            print('blocks',k,m,r,'nodes',row[-1],flush=True)
    print('Block checks across 14 pairs',n2,'(may overlap first series)')
    dest=ROOT/'spectrum.csv'
    if dest.exists(): assert buf.getvalue().encode()==dest.read_bytes()
    else: dest.write_bytes(buf.getvalue().encode())
    print('PASS')
if __name__=='__main__': main()
