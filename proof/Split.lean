/- Every Clue Matters | Michael S. Moniz | S.A.I.L. private
   Counts are for the literal input list and its proven representative system. -/
import Critical
import NamedMirror
namespace ECM
open Sheet33
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def Critical (s : List E) : Prop :=
  (∀ X, Can s X ↔ 3 ≤ X) ∧ ∀ e ∈ s, ∀ X, Can (withoutEdge s e) X ↔ 2 ≤ X

theorem essential_iff (a : Code) (ha : a ∈ listed) (e : E) (he : e ∈ fromCode a) :
    Can (withoutEdge (fromCode a) e) 2 ↔ e ∈ needed a := by
  rw [deletion_cost_exact a ha e he]
  split <;> simp_all only [Nat.le_refl, Nat.not_succ_le_self]

theorem required_count (a : Code) (ha : a ∈ listed) :
    (needed a).Nodup ∧ (needed a).length = (if ordinary a then 105 else 98) := by
  have nodup : (fromCode a).Nodup := by
    have nd : ((fromCode a).map key).Nodup := (all_shapes a ha).2.1.2.1
    exact (List.pairwise_map.mp nd).imp (fun h eq => h (congrArg key eq))
  unfold needed
  split
  · subst a
    have nd : (core.map key).Nodup := core_size.2.2.2
    exact ⟨(List.pairwise_map.mp nd).imp (fun h eq => h (congrArg key eq)),core_size.2.1⟩
  · rename_i n
    split
    · subst a
      have sub : inputCore.Sublist (fromCode code106) := List.Sublist.map _ List.filter_sublist
      exact ⟨nodup.sublist sub,permCore106.length_eq.symm.trans check106.2.2.2.1⟩
    · rename_i m
      have h : ordinary a = true := by simp [ordinary,n,m]
      rw [if_pos h]
      exact ⟨nodup,(all_shapes a ha).2.1.1⟩

private theorem size_le {α : Type} [DecidableEq α] (a b : List α)
    (nd : a.Nodup) (sub : a ⊆ b) : a.length ≤ b.length := by
  induction a generalizing b with
  | nil => simp
  | cons x xs ih =>
    have hx := sub (List.mem_cons_self ..)
    obtain ⟨nx,ndx⟩ := List.nodup_cons.mp nd
    have s : xs ⊆ b.erase x := by
      intro y hy
      have ne : y ≠ x := by rintro rfl; exact nx hy
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem x hy))
    have step := ih _ ndx s
    have len := (List.perm_cons_erase hx).length_eq
    simp only [List.length_cons] at len ⊢
    omega

theorem critical_iff (a : Code) (ha : a ∈ listed) :
    Critical (fromCode a) ↔ ordinary a = true := by
  constructor
  · intro hc
    have sub : fromCode a ⊆ needed a := by
      intro e he
      exact (essential_iff a ha e he).mp ((hc.2 e he 2).mpr (by decide))
    by_cases h : ordinary a = true
    · exact h
    · have n := (required_count a ha).2
      rw [if_neg h] at n
      have k := (all_shapes a ha).2.1.1
      have nd : ((fromCode a).map key).Nodup := (all_shapes a ha).2.1.2.1
      have nd' : (fromCode a).Nodup :=
        (List.pairwise_map.mp nd).imp (fun ne eq => ne (congrArg key eq))
      have le := size_le _ _ nd' sub
      change (fromCode a).length = 105 at k
      omega
  · intro h
    simp only [ordinary,Bool.and_eq_true,bne_iff_ne] at h
    refine ⟨all_cost_three a ha,?_⟩
    intro e he X
    rw [deletion_cost_exact a ha e he X]
    have hn : e ∈ needed a := by simpa [needed,h.1,h.2] using he
    rw [if_pos hn]

theorem tally :
    (reps.filter ordinary).length = 38 ∧ reps.filter (fun a => !ordinary a) = [code98] ∧
    (listed.filter ordinary).length = 221 ∧
    listed.filter (fun a => !ordinary a) = [code98,code106] ∧
    listed[97]? = some code98 ∧ listed[105]? = some code106 := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem split_38_1 :
    reps.length = 39 ∧ reps.Nodup ∧ reps ⊆ listed ∧
    (∀ a ∈ listed, ∃ b ∈ reps, Isomorphic (fromCode a) (fromCode b)) ∧
    (∀ a ∈ reps, ∀ b ∈ reps, Isomorphic (fromCode a) (fromCode b) → a = b) ∧
    (reps.filter ordinary).length = 38 ∧ reps.filter (fun a => !ordinary a) = [code98] ∧
    (listed.filter ordinary).length = 221 ∧
    listed.filter (fun a => !ordinary a) = [code98,code106] ∧
    Isomorphic (fromCode code98) (fromCode code106) ∧
    ∀ a ∈ listed,
      (Critical (fromCode a) ↔ ordinary a = true) ∧
      (needed a).Nodup ∧ (needed a).length = (if ordinary a then 105 else 98) ∧
      (∀ e ∈ fromCode a, ∀ X, Can (withoutEdge (fromCode a) e) X ↔
        (if e ∈ needed a then 2 else 3) ≤ X) ∧
      (∀ s : List E, s ⊆ fromCode a → ((∀ X, Can s X ↔ 3 ≤ X) ↔ needed a ⊆ s)) := by
  obtain ⟨sz,nd,sub,covers,sep⟩ := exactly_39
  obtain ⟨r,n,l,k,_⟩ := tally
  refine ⟨sz,nd,sub,covers,sep,r,n,l,k,?_,?_⟩
  · exact ⟨mirror,mirror,twice,twice,forward98,backward106⟩
  · intro a ha
    exact ⟨critical_iff a ha,(required_count a ha).1,(required_count a ha).2,
      deletion_cost_exact a ha,subfamily_iff a ha⟩

#print axioms essential_iff
#print axioms required_count
#print axioms critical_iff
#print axioms tally
#print axioms split_38_1
end ECM
