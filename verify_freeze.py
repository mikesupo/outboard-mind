"""v0.14 release wrapper. Use python -I -X utf8 verify_freeze.py [LEAN_BIN]."""
from pathlib import Path
import re,hashlib,sys,subprocess
if not __debug__: raise RuntimeError('Enable assertions')
root=Path(__file__).resolve().parent
src=root/'proof'
expected="""CoreSearch.lean:53 ForceTable.lean:29 FourTable.lean:41 Listed.lean:263
MinTests.lean:89 Mirror.lean:25 Normalized.lean:88 Normalized.lean:89
Normalized.lean:90 Patterns.lean:36 Reduction.lean:57 Repairs.lean:254
Separate.lean:109 Sheet33.lean:62 Structure.lean:36 Structure.lean:39
Structure.lean:40 Structure.lean:60 UniqueCore.lean:27 UniqueCore.lean:45
WinnerTest.lean:20""".split()
def check_sites(files):
    # A literal source audit for these frozen files. The only non-tactic
    # occurrence is in the introductory block comment of Sheet33.lean.
    seen=[]
    for name,s in sorted(files.items()):
        for n,line in enumerate(s.splitlines(),1):
            if name=='Sheet33.lean' and n==5 and line=='This is a finite computation with native_decide. Inspect #print axioms.':
                continue
            seen.extend([str(name)+':'+str(n)]*len(re.findall(r'\bnative_decide\b',line)))
    if seen!=expected:raise ValueError('native_decide site mismatch: '+repr(seen))
def main():
    files={f.name:f.read_text(encoding='utf8') for f in src.glob('*.lean')}
    assert len(files)==35
    check_sites(files)
    print('PASS. 21 native_decide sites, with exact source names and line numbers.',flush=True)
    bad=files.copy()
    s=bad['FourSound.lean']
    i=s.index('  have eq : goodSets.map')
    j=s.index('private theorem nd118',i)
    bad['FourSound.lean']=s[:i]+'  native_decide\n\n'+s[j:]
    try:check_sites(bad)
    except ValueError:print('PASS. Additional compiled step in sum210 rejected by site check.',flush=True)
    else:raise AssertionError('Extra step accepted')
    for line in (root/'proof.sha256').read_text().splitlines():
        digest,n=line.split('  ',1)
        assert hashlib.sha256((src/n).read_bytes()).hexdigest()==digest,n
    print('PASS. All 65 retained files match the frozen digest table.',flush=True)
    if len(sys.argv)==2:
        subprocess.run([sys.executable,'-I','-X','utf8',str(src/'rebuild.py'),sys.argv[1],'--controls'],check=True)
if __name__=='__main__':main()
