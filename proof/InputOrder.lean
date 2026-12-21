/- Every Clue Matters | S.A.I.L. | private v0.8
   Michael S. Moniz. O1 suggested by Claude. Lean implementation by ChatGPT.
   Only the order of the outer list varies. Repeated entries count. -/
import Mirror
namespace ECM
open Outboard
theorem succeeds_perm {s t : List E} (p : s.Perm t) (n : Nat) :
    succeeds s n ↔ succeeds t n := by
  have move {a b : List E} (q : a.Perm b) : succeeds a n → succeeds b n := by
    rintro ⟨del,w,hcost,hbal,hw,tests⟩
    have same := (q.filter del).length_eq
    refine ⟨del,w,same ▸ hcost,hbal,hw,?_⟩
    intro xs hx
    exact tests xs (((q.filter (fun e => !(del e))).map records).mem_iff.mpr hx)
  exact ⟨move p,move p.symm⟩

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
theorem perm106 : other.Perm (archive row106) := by decide +kernel
theorem permCore106 : otherCore.Perm inputCore := by decide +kernel

theorem core106_input_iff (s : List E) (hs : s ⊆ archive row106) :
    (∀ X, Can s X ↔ 3 ≤ X) ↔ inputCore ⊆ s := by
  rw [core106_iff s (fun a ha => (correspondence a).1.mpr (hs ha))]
  exact ⟨fun h a ha => h ((correspondence a).2.mpr ha),
         fun h a ha => h ((correspondence a).2.mp ha)⟩

theorem balanced106_input (n : Nat) : succeeds (archive row106) n ↔ 7 ≤ n :=
  (succeeds_perm perm106 n).symm.trans (balanced106 n)
theorem balancedCore106_input (n : Nat) : succeeds inputCore n ↔ 6 ≤ n :=
  (succeeds_perm permCore106 n).symm.trans (balancedCore106 n)

#print axioms succeeds_perm
#print axioms perm106
#print axioms permCore106
#print axioms core106_input_iff
#print axioms balanced106_input
#print axioms balancedCore106_input
end ECM
