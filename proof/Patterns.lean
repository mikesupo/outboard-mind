/- Every Clue Matters | Michael S. Moniz | S.A.I.L. private
   Row 118. Patterns here are numbered from zero, as in Archives.lean.
   A bundle consists of the three sheets at one pattern and start. -/
import FixedDeletion
namespace ECM
open Sheet33
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

def bundle (p : Pattern) (i : B) : List E :=
  colors.map (fun j => edge row118 (p,i,j))
def goodPatterns : List Pattern := [0,1,3]
def goodSets := goodPatterns.flatMap (fun p => bases.map (bundle p))
def hits118 (w : Paint) := full.filter (solid w)
def atSet (ws : List Paint) (t : List E) := ws.filter (fun w => hits118 w == t)
def waysAt (p : Pattern) : Nat := if p == 0 then 6 else 12

theorem good_shape (t : List E) :
    t ∈ goodSets ↔ ∃ p ∈ goodPatterns, ∃ i : B, bundle p i = t := by
  have mem : ∀ i : B, i ∈ bases := by decide
  simp only [goodSets,List.mem_flatMap,List.mem_map,mem,true_and]

theorem list_facts :
    goodSets.length = 21 ∧ goodSets.Nodup ∧
    (∀ p : Pattern, ∀ i : B, (bundle p i ∈ goodSets ↔ p ∈ goodPatterns)) ∧
    (∀ i : B, ∀ p : Pattern, full.filter (bundle p i).contains = bundle p i) ∧
    (goodSets.filter (fun t => (bases.map (bundle 0)).contains t)).length = 7 ∧
    (goodSets.filter (fun t => !(bases.map (bundle 0)).contains t)).length = 14 := by
  refine ⟨rfl,?_,?_,?_,rfl,rfl⟩ <;> decide +kernel

def testSets (ws : List Paint) : Bool :=
  ws.all (fun w => goodSets.contains (hits118 w)) &&
  goodPatterns.all (fun p => bases.all (fun i =>
    (atSet ws (bundle p i)).length == waysAt p))

theorem checked_sets : testSets winners = true := by native_decide

theorem hits_good (w : Paint) (hw : w ∈ winners) : hits118 w ∈ goodSets := by
  have h := (Bool.and_eq_true_iff.mp checked_sets).1
  exact List.contains_iff_mem.mp (List.all_eq_true.mp h w hw)

theorem rules_per_bundle (p : Pattern) (hp : p ∈ goodPatterns) (i : B) :
    (atSet winners (bundle p i)).length = waysAt p := by
  have h := (Bool.and_eq_true_iff.mp checked_sets).2
  have mem : ∀ j : B, j ∈ bases := by decide
  have hi := List.all_eq_true.mp (List.all_eq_true.mp h p hp) i (mem i)
  exact eq_of_beq hi

theorem sets_exact (t : List E) :
    t ∈ goodSets ↔ ∃ w ∈ winners, hits118 w = t := by
  constructor
  · intro ht
    obtain ⟨p,hp,i,rfl⟩ := (good_shape t).mp ht
    have pos : 0 < (atSet winners (bundle p i)).length := by
      rw [rules_per_bundle p hp i]
      unfold waysAt
      split <;> decide
    obtain ⟨w,hw⟩ := List.length_pos_iff_exists_mem.mp pos
    exact ⟨w,(List.mem_filter.mp hw).1,eq_of_beq (List.mem_filter.mp hw).2⟩
  · rintro ⟨w,hw,rfl⟩
    exact hits_good w hw

#print axioms good_shape
#print axioms list_facts
#print axioms checked_sets
#print axioms hits_good
#print axioms rules_per_bundle
#print axioms sets_exact
end ECM
