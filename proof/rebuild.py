"""Every Clue Matters v0.14. Fresh build and exact log comparison.
Python 3.12, Lean 4.19.0 with Std. No external libraries or downloads."""
import os,sys,subprocess,tempfile,hashlib
from pathlib import Path
if not __debug__: raise RuntimeError('Enable assertions')
src=Path(__file__).resolve().parent
names=['OutboardSpectrum','AllCovers','Sheet33','Retrieval','Archives','CoreSearch','UniqueCore','Structure','Normalized','Budgets','Mirror','InputOrder','Listed','Intrinsic','Transport','NamedMirror','Links','Reduction','Separate','ForceTable', 'ForceSound', 'Repairs', 'Critical', 'Split','MinTests','MinSound','WinnerTest','Winners','Distribution','FixedDeletion','Patterns','OptimalSets','FourTable','FourSound','FourCases']
def pinned(banner):
    fields=banner.split(', ')
    return fields[0]=='Lean (version 4.19.0' and 'commit 6caaee842e94' in fields
def compare(actual,expected):
    if not actual or not expected or not all(pinned(x[0]) for x in [actual,expected]):
        raise ValueError('Missing or wrong Lean version or commit')
    for index,(a,b) in enumerate(zip(actual[1:],expected[1:]),2):
        if a!=b:raise ValueError(f'Line {index} differs. Expected {b!r}, received {a!r}')
    if len(actual)!=len(expected):raise ValueError('Number of lines differs')
def main():
    lean=sys.argv[1]
    ref=(src/'checked.log').read_text(encoding='utf8').splitlines()
    log=[]
    def emit(s):
        print(s,flush=True)
        log.extend(s.splitlines())
    with tempfile.TemporaryDirectory() as d:
        env=dict(os.environ,LEAN_PATH=d)
        def run(*args):
            result=subprocess.run([lean,*args],cwd=d,env=env,capture_output=True,encoding='utf8')
            if result.returncode or result.stderr: raise RuntimeError(result.stdout+result.stderr)
            return result.stdout.strip()
        ver=run('--version')
        assert pinned(ver),ver
        emit(ver)
        for name in names:
            n=name+'.lean'
            data=(src/n).read_bytes()
            (Path(d)/n).write_bytes(data)
            receipt=n+' '+hashlib.sha256(data).hexdigest()
            if receipt not in ref:raise ValueError('Source hash mismatch for '+n)
            emit(receipt)
            axlog=run('-o',name+'.olean',n)
            assert axlog and all(x not in axlog for x in ('sorryAx','error:','warning:')),axlog
            for line in axlog.splitlines():
                if line.endswith('does not depend on any axioms'):continue
                assert 'depends on axioms: [' in line and line.endswith(']'),line
                ax=set(line.split('[')[1][:-1].split(', '))
                assert ax <= {'propext','Classical.choice','Quot.sound','Lean.ofReduceBool'},line
                if name in ('OutboardSpectrum','AllCovers','Retrieval') or line.split("'")[1] in ('ECM.deletion_cost','ECM.threshold','ECM.sound','ECM.exhaustive','ECM.succeeds_perm','ECM.perm106','ECM.permCore106','ECM.shape','ECM.one_column','ECM.pull','ECM.named_rows','ECM.solid_count_iso','ECM.budget_iso','ECM.has_rev','ECM.link_count','ECM.moves_sound','ECM.inverse_sound','ECM.link_sound','ECM.fast_correct','ECM.signature_invariant','ECM.blocked_sound','ECM.locked_sound','ECM.deletion_floor','ECM.tally','ECM.needed_sub','ECM.load_ok','ECM.lookup_ok','ECM.guard_sound','ECM.passes_sound','ECM.mem_candidates','ECM.winner_iff','ECM.same_flags','ECM.balanced_tally','ECM.printed_hits','ECM.fixed_iff','ECM.optimal_iff','ECM.mask_ext','ECM.mask_nodup','ECM.total_triples','ECM.good_shape','ECM.list_facts','ECM.masks_count','ECM.mem_masks','ECM.readback','ECM.included','ECM.four_rule_iff'):
                    assert 'Lean.ofReduceBool' not in ax,line
            emit(axlog)
        final='PASS. Both main imports and the supplement compiled without warnings.'
        compare(log+[final],ref)
        emit(final)
        if '--controls' in sys.argv:
            subprocess.run([sys.executable,'-I','-X','utf8',str(src/'controls.py'),lean,d],check=True)
            subprocess.run([sys.executable,'-I','-X','utf8',str(src/'controls_new.py'),lean,d],check=True)
            subprocess.run([sys.executable,'-I','-X','utf8',str(src/'controls_four.py'),lean,d],check=True)
if __name__=='__main__':main()
