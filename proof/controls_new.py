"""Fresh tests for row order, geometric structure and dependency-log comparison."""
from pathlib import Path
import sys,tempfile,subprocess,os,importlib.util
if not __debug__:raise RuntimeError('Enable assertions')
src=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('rb',src/'rebuild.py')
rb=importlib.util.module_from_spec(spec)
spec.loader.exec_module(rb)
ref=(src/'checked.log').read_text(encoding='utf8').splitlines()
rb.compare(['Lean (version 4.19.0, alternate platform, commit 6caaee842e94, Release)']+ref[1:],ref)
wrong=[ref[0].replace('6caaee842e94','000000000000')]+ref[1:]
for a in (wrong,ref[:-1],ref+['extra'],ref[:2]+['bad report']+ref[3:],ref[:1]+['bad digest']+ref[2:]):
    try:rb.compare(a,ref)
    except ValueError:pass
    else:raise AssertionError('bad reference accepted')
print('PASS. Platform may differ. Wrong commit rejected. Missing, extra and changed reports and a changed digest rejected.')
tests=[
('canonical seven digits', 'canonical [0,0,4,1,5,1,5] = true', True),
('witness alias six', 'passes ((0,8,20,26,11),5,[0,0,4,1,5,1,6]) = true', False),
('short witness', 'canonical [0,0,4,1,5,1] = true', False),
('long witness', 'canonical [0,0,4,1,5,1,5,0] = true', False),
('wrong denominator', 'ways 105 3 = 187459', False),
('all 21 sets', 'goodSets.length = 21', True),
('omitted pattern admitted', 'bundle 2 3 ∈ goodSets', False),
('fifth pattern admitted', 'bundle 4 0 ∈ goodSets', False),
('mixed columns', '[edge row118 (1,3,0),edge row118 (1,3,1),edge row118 (1,4,2)] ∈ goodSets', False),
('printed three', 'hits118 w118 = bundle 1 3', True),
('wrong multiplicity pattern 1', '(atSet winners (bundle 0 0)).length = 12', False),
('wrong multiplicity printed set', '(atSet winners (bundle 1 3)).length = 6', False),
('all row-to-type flags agree','links.all (fun l => ordinary l.1 == ordinary l.2.1) = true',True),
('bad classification link','ordinary code98 = ordinary (0,8,20,26,11)',False),
('balanced count agrees','loadSum (cached full) w118 = count full w118',True),
('four as lower bound on row 118','guardMin full 4 = true',False),
('cost too low for row 98','rowMin code98 = 6',False),
('cost too high for row 106','rowMin code106 = 8',False),
('incorrect row histogram','histogram (listed.map rowMin) = [116,37,30,36,4]',False),
('incorrect type histogram','histogram (reps.map repMin) = [20,6,5,5,3]',False),
('incorrect optimum count','winners.length = 209',False),
('wrong sheet for printed example','solid w118 (edge row118 (2,3,0)) = true',False),
('wrong upper witness','passes ((0,8,20,26,11),5,[0,0,0,0,0,0,0]) = true',False),
('out-of-range alias','auditRow (0,19,19,25,38) = true',False),
('original code','auditRow (0,19,19,25,32) = true',True),
('valid alternate cover','auditRow (0,8,20,26,4) = true',True),
('identity link','verifyLink ((0,8,20,26,11),(0,8,20,26,11),1,0,1,0) = true',True),
('wrong inverse','verifyLink ((0,8,20,26,11),(0,8,20,26,11),1,0,2,0) = true',False),
('wrong target','verifyLink ((0,8,20,26,11),(0,18,3,28,18),1,0,1,0) = true',False),
('missing image','moves exceptional ((archive row106).drop 1) mirror = true',False),
('mirror forward','moves exceptional (archive row106) mirror = true',True),
('mirror backward','moves (archive row106) exceptional mirror = true',True),
('two different representatives collide','fastValue (fromCode (0,8,20,26,11)) = fastValue (fromCode (0,18,3,28,18))',False),
('mirror invariant','fastValue exceptional = fastValue (archive row106)',True),
('empty archive incorrectly forced','locked [] = true',False),
('single clue incorrectly forced','locked (exceptional.take 1) = true',False),
('empty schedule rejects','blocked [] 0 0 0 = true',False),
('empty masks falsely clash','clash [7] 0 = true',False),
('subset mask clash','clash [7] 15 = true',True),
('wrong seed for row one','repairs (0,8,20,26,11) [] = true',False),
('wrong core size','(needed code106).length = 99',False),
('mistaken representative split','(reps.filter ordinary).length = 37',False),
('exception misclassified','ordinary code98 = true',False),
('positive','(archive row106).reverse.Perm other',True),
('one entry removed','other.Perm ((archive row106).drop 1)',False),
('one repeated entry added','otherCore.Perm (inputCore ++ inputCore.take 1)',False),
('constant sheet choices','auditRow (0,0,0,0,0) = true',False),
('missing a column pair','together full (0,0) (1,1) = false',False),
('same column treated as adjacent','together full (0,0) (0,1) = true',False)]
with tempfile.TemporaryDirectory() as d:
 for title,target,good in tests:
    path=Path(d)/'Probe.lean'
    path.write_bytes(('import OptimalSets\nimport Winners\nimport Distribution\nimport InputOrder\nimport Split\nimport NamedMirror\nopen ECM\nexample : '+target+' := by native_decide\n').encode())
    r=subprocess.run([sys.argv[1],path.name],cwd=d,env=dict(os.environ,LEAN_PATH=str(Path(sys.argv[2]).resolve())),capture_output=True,encoding='utf8')
    msg=r.stdout+r.stderr
    if good:assert r.returncode==0 and not msg,msg
    else:assert r.returncode!=0 and ('evaluated to false' in msg or 'is false' in msg),msg
    print('PASS' if good else 'REJECTED',title)
