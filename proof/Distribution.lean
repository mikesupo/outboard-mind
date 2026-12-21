/- Every Clue Matters | Michael S. Moniz | S.A.I.L. private
   Express the counts on named lists. Transfer only along checked links. -/
import Split
import MinSound
namespace ECM
open Sheet33
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem same_flags : links.all (fun l => ordinary l.1 == ordinary l.2.1) = true := by rfl

theorem critical_matches (a : Code) (ha : a ∈ listed) :
    ∃ b ∈ reps, Isomorphic (fromCode a) (fromCode b) ∧
      (Critical (fromCode a) ↔ Critical (fromCode b)) := by
  have h := ha
  rw [←checked_links.2.2.2.1] at h
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
  obtain ⟨hb,iso⟩ := link_sound l (List.all_eq_true.mp checked_links.2.2.2.2 l hl)
  have eq : ordinary l.1 = ordinary l.2.1 := eq_of_beq (List.all_eq_true.mp same_flags l hl)
  refine ⟨_,hb,iso,?_⟩
  rw [critical_iff _ ha,critical_iff _ (representatives.2.2.1 hb),eq]

def repMin (a : Code) : Nat :=
  ((claims.find? (fun c => c.1 == a)).map (fun c => c.2.1)).getD 0

theorem rep_threshold (a : Code) (ha : a ∈ reps) (n : Nat) :
    succeeds (fromCode a) n ↔ repMin a ≤ n := by
  have h := ha
  rw [←checked_minima.1] at h
  obtain ⟨r,hr,e⟩ := List.mem_map.mp h
  unfold repMin
  cases eq : claims.find? (fun c => c.1 == a) with
  | none => exact False.elim ((List.find?_eq_none.mp eq) r hr (beq_iff_eq.mpr e))
  | some c =>
    have hc := List.mem_of_find?_eq_some eq
    have hit := List.find?_some eq
    have ea : c.1 = a := eq_of_beq hit
    have z := passes_sound c (by rw [ea]; exact (all_shapes a (representatives.2.2.1 ha)).1)
      (List.all_eq_true.mp checked_minima.2 c hc) n
    rw [ea] at z
    exact z

def rowMin (a : Code) : Nat :=
  ((links.find? (fun l => l.1 == a)).map (fun l => repMin l.2.1)).getD 0

theorem row_threshold (a : Code) (ha : a ∈ listed) (n : Nat) :
    succeeds (fromCode a) n ↔ rowMin a ≤ n := by
  have h := ha
  rw [←checked_links.2.2.2.1] at h
  obtain ⟨r,hr,e⟩ := List.mem_map.mp h
  unfold rowMin
  cases eq : links.find? (fun l => l.1 == a) with
  | none => exact False.elim ((List.find?_eq_none.mp eq) r hr (beq_iff_eq.mpr e))
  | some l =>
    have hl := List.mem_of_find?_eq_some eq
    have hit := List.find?_some eq
    have ea : l.1 = a := eq_of_beq hit
    obtain ⟨hb,f,g,gf,fg,fw,bw⟩ := link_sound l (List.all_eq_true.mp checked_links.2.2.2.2 l hl)
    clear e
    subst a
    exact (listed_budget_iso ha (representatives.2.2.1 hb) f g gf fg fw bw n).trans
      (rep_threshold _ hb n)

def histogram (ks : List Nat) :=
  [3,4,5,6,7].map fun k => (ks.filter (· == k)).length

theorem balanced_tally :
    histogram (reps.map repMin) = [20,6,5,6,2] ∧
    histogram (listed.map rowMin) = [117,36,30,36,4] ∧
    (listed.map rowMin).all (fun k => decide (3 ≤ k ∧ k ≤ 7)) = true :=
  ⟨rfl,rfl,rfl⟩

theorem distribution :
    (∀ a ∈ reps, ∀ n, succeeds (fromCode a) n ↔ repMin a ≤ n) ∧
    (∀ a ∈ listed, ∀ n, succeeds (fromCode a) n ↔ rowMin a ≤ n) ∧
    histogram (reps.map repMin) = [20,6,5,6,2] ∧
    histogram (listed.map rowMin) = [117,36,30,36,4] ∧
    (∀ a ∈ listed, 3 ≤ rowMin a ∧ rowMin a ≤ 7) := by
  refine ⟨rep_threshold,row_threshold,balanced_tally.1,balanced_tally.2.1,?_⟩
  intro a ha
  exact of_decide_eq_true (List.all_eq_true.mp balanced_tally.2.2 _ (List.mem_map.mpr ⟨a,ha,rfl⟩))

-- Same archive, same target of two inspections, different rule constraints.
theorem one_vs_balanced (a : Code) (ha : a ∈ listed) :
    ¬ Can (fromCode a) 2 ∧
    (∃ e ∈ fromCode a, Can (withoutEdge (fromCode a) e) 2) ∧
    ¬ succeeds (fromCode a) 2 ∧ succeeds (fromCode a) 7 := by
  have bounds := distribution.2.2.2.2 a ha
  refine ⟨fun h => (by decide : ¬ 3 ≤ 2) ((all_cost_three a ha 2).mp h),?_,
    fun h => ?_,(row_threshold a ha 7).mpr bounds.2⟩
  · have size := (required_count a ha).2
    have pos : 0 < (needed a).length := by rw [size]; split <;> decide
    have he := List.getElem_mem pos
    exact ⟨_,needed_sub a he,(essential_iff a ha _ (needed_sub a he)).mpr he⟩
  · have low := (row_threshold a ha 2).mp h
    omega

#print axioms one_vs_balanced
#print axioms same_flags
#print axioms critical_matches
#print axioms rep_threshold
#print axioms row_threshold
#print axioms balanced_tally
#print axioms distribution
end ECM
