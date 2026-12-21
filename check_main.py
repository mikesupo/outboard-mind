"""Check the two numerical tables from the printed inputs. No source records are needed."""
from pathlib import Path
from itertools import combinations, product
from collections import Counter
import re
if not __debug__: raise RuntimeError("Enable assertions")
root=Path(__file__).resolve().parent
s=(root/'SAIL_Outboard_Mind_v1_0.txt').read_text(encoding='utf8')
assert "Proposition 1   /   Exact confirmed search cost".lower() in s.lower()
for n in (0,2,3,4,13):
    hist=Counter()
    for q in combinations(range(13),4):
        for t in range(4):
            tags=[((b if b<n else 0)+t+i)%4 for i,b in enumerate(reversed(q))]
            hist[max(Counter(tags).values())]+=1
    assert sum(hist.values())==2860
    assert ' | '.join([str(n)]+[format(hist[j],',') for j in range(1,5)]+[str(max(hist))]) in s
print('PASS. All five histograms, each over 2,860 clues.')
for label in ('Complete extracts','Only A trimmed','All bodies only'):
    row,=[line.split(' | ') for line in s.splitlines() if line.startswith(label+' | ')]
    ab,ac,bc,abc=map(int,row[1:5])
    best=min(ab*(a==b)+ac*(a==c)+bc*(b==c) for a,b,c in product(range(2),repeat=3))
    total=ab+ac+bc
    assert row[5:]==[f'{best} / {total}',f'{best+abc} / {total+abc}']
    print('PASS.',label,'all eight rules. Minimum pair ties',best,'of',total)
print('Checks use published aggregate inputs. Raw word extraction remains private.')
