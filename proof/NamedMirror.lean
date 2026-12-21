/- Every Clue Matters | Michael S. Moniz | S.A.I.L. private
   Review 03, O1. A concrete use of Transport on the actual input lists. -/
import Transport
namespace ECM
open Sheet33

theorem has_rev (e : E) (x : V) (h : has e x = true) :
    has (rev e) (mirror x) = true := by
  rcases e with ⟨a,b,c⟩
  simp only [has,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with (rfl|rfl)|rfl <;> simp only [rev] <;> split <;> simp [has]

theorem forward98 : Carries exceptional (archive row106) mirror := by
  intro e he
  exact ⟨rev e,(correspondence _).1.mp (List.mem_map.mpr ⟨e,he,rfl⟩),has_rev e⟩

theorem backward106 : Carries (archive row106) exceptional mirror := by
  intro d hd
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ((correspondence d).1.mpr hd)
  refine ⟨e,he,?_⟩
  intro x hx
  simpa only [inv e he] using has_rev (rev e) x hx

private theorem member_named {r : Row} {i : Nat} (h : listed[i]?.map asRow = some r) :
    ∃ a ∈ listed, asRow a = r := by
  cases h' : listed[i]? with
  | none => simp [h'] at h
  | some a =>
    refine ⟨a,List.mem_of_getElem? h',?_⟩
    rw [h'] at h
    exact Option.some.inj h

theorem mirror_budgets (n : Nat) : succeeds exceptional n ↔ succeeds (archive row106) n := by
  obtain ⟨a,ha,ra⟩ := member_named named_rows.1
  obtain ⟨b,hb,rb⟩ := member_named named_rows.2.1
  have transfer := listed_budget_iso ha hb mirror mirror twice twice
  rw [ra,rb] at transfer
  exact transfer forward98 backward106 n

theorem via_transport106 (n : Nat) : succeeds (archive row106) n ↔ 7 ≤ n :=
  (mirror_budgets n).symm.trans (balanced98 n)

#print axioms has_rev
#print axioms forward98
#print axioms backward106
#print axioms mirror_budgets
#print axioms via_transport106
end ECM
