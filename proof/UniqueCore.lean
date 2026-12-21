/- Unique forcing core inside row 98. No global minimality claim.
   Each word is a proposed witness. Lean recomputes all the tests. -/
import CoreSearch
namespace ECM
open Sheet33
def seeds : List (List C) := [
  [0,0,1,0,0,1,0,0,0,1,2,2,1,1,1,1,0,2,2,2,2],
  [0,0,0,2,1,0,2,2,0,2,1,1,1,1,1,0,1,0,2,2,2],
  [2,2,0,1,0,0,0,2,0,0,0,1,2,2,2,1,1,1,2,1,1],
  [0,2,0,0,0,0,1,1,0,0,2,2,1,1,1,1,2,2,1,2,2],
  [0,0,0,2,0,2,1,2,1,0,0,0,1,2,1,1,2,1,1,2,1],
  [0,0,1,0,0,0,1,1,1,2,2,2,0,0,1,1,2,2,1,0,2],
  [0,0,0,2,2,0,1,1,1,2,2,1,2,1,0,2,1,2,0,1,0],
  [2,2,0,0,2,0,2,2,2,2,1,1,1,0,0,0,0,1,1,1,1],
  [0,0,0,2,0,0,1,2,1,0,1,1,2,2,1,1,0,0,2,2,2],
  [1,0,0,0,0,0,1,2,1,2,2,1,2,2,2,2,0,0,0,1,1],
  [2,0,0,2,0,0,1,0,1,1,1,1,2,2,1,0,0,0,2,2,2],
  [0,0,1,1,1,1,0,0,1,1,0,2,0,0,0,2,2,2,1,2,2],
  [0,0,0,0,1,1,1,2,0,1,1,0,2,2,0,0,2,1,2,2,2],
  [2,2,0,2,2,2,1,0,0,1,1,1,0,2,0,2,1,1,0,0,1]]
def witness (z : List C) (t : B) : Paint :=
  fun a => z[3 * (a.1 - t).val + a.2.val]?.getD 0
def witnesses := seeds.flatMap fun z => bases.map (witness z)
def isolates (w : Paint) (e : E) :=
  exceptional.all (fun a => solid w a == (a == e))
theorem isolation_test : core.all (fun e => witnesses.any (fun w => isolates w e)) = true :=
  by native_decide
theorem isolation (e : E) (he : e ∈ core) :
    ∃ w : Paint, ∀ a ∈ exceptional, solid w a = true ↔ a = e := by
  obtain ⟨w,_,hw⟩ := List.any_eq_true.mp (List.all_eq_true.mp isolation_test e he)
  refine ⟨w,?_⟩
  intro a ha
  have h : solid w a = (a == e) := eq_of_beq (List.all_eq_true.mp hw a ha)
  rw [h, beq_iff_eq]

theorem core_sub : core ⊆ exceptional := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  exact List.mem_map.mpr ⟨i,(List.mem_filter.mp hi).1,rfl⟩

def keys (es : List E) :=
  es.map fun e => (records e).mergeSort (fun a b => 3*a.1+a.2 ≤ 3*b.1+b.2)
theorem core_size :
    exceptional.length = 105 ∧ core.length = 98 ∧
    (keys exceptional).Nodup ∧ (keys core).Nodup := by native_decide

theorem missing {s : List E} (hs : s ⊆ exceptional) (e : E)
    (he : e ∈ core) (hm : e ∉ s) : Can s 2 := by
  obtain ⟨w,hw⟩ := isolation e he
  apply (search_iff s (fun a h => ok98 a (hs h)) 2).mpr
  refine ⟨w,?_⟩
  intro a ha
  apply (small _ _).mpr
  cases h : solid w a with
  | false => rfl
  | true => exact False.elim (hm (((hw a (hs ha)).mp h) ▸ ha))

theorem core_iff (s : List E) (hs : s ⊆ exceptional) :
    (∀ X, Can s X ↔ 3 ≤ X) ↔ core ⊆ s := by
  constructor
  · intro h e he
    apply Classical.byContradiction
    intro hn
    have := (h 2).mp (missing hs e he hn)
    omega
  · intro h
    apply cost3 s (fun e he => ok98 _ (hs he))
    intro w
    obtain ⟨e,he,hw⟩ := forced_of_checked core core_checked w
    exact ⟨e,h he,hw⟩

def Minimal (s : List E) :=
  (∀ X, Can s X ↔ 3 ≤ X) ∧
  ∀ t : List E, t ⊆ s → (∀ X, Can t X ↔ 3 ≤ X) → s ⊆ t
theorem unique_core (s : List E) (hs : s ⊆ exceptional) :
    Minimal s ↔ (s ⊆ core ∧ core ⊆ s) := by
  constructor
  · rintro ⟨h,minimal⟩
    have inside := (core_iff s hs).mp h
    exact ⟨minimal core inside core_cost,inside⟩
  · rintro ⟨left,right⟩
    refine ⟨(core_iff s hs).mpr right,?_⟩
    intro t ts ht a ha
    exact (core_iff t (fun _ h => hs (ts h))).mp ht (left ha)

#print axioms core_size
#print axioms core_iff
#print axioms unique_core
end ECM
