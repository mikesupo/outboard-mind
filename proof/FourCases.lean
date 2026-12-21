/- Every Clue Matters | Michael S. Moniz | S.A.I.L. private
   Exhaustion for a prescribed deletion. All costs are measured after
   allowing a fresh balanced rule for the retained archive. -/
import FourSound
namespace ECM
open Sheet33
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

private theorem low (w : Paint) (hb : balanced w) : 3 ≤ count full w :=
  (balanced118 _).mp ((threshold full ok118 _).mpr ⟨w,hb,Nat.le_refl _⟩)

theorem four_iff (d : E → Bool) (n : (full.filter d).length = 4) :
    (∃ w, worksWith full d w) ↔ full.filter d ∈ successful4 := by
  rw [successful4,List.mem_append,extended_iff,new_exact]
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨hb,sub⟩ := (fixed_iff _ ok118 _ _).mp hw
    have lo := low w hb
    have le : count full w ≤ 4 := n ▸ sub.length_le
    by_cases h : count full w = 3
    · exact Or.inl ⟨List.filter_sublist,n,hits118 w,hits_good w ((winner_iff w).mpr ⟨hb,h⟩),sub.subset⟩
    · have eq : count full w = 4 := by omega
      exact Or.inr ⟨w,(four_rule_iff _).mpr ⟨hb,eq⟩,sub.eq_of_length_le (by change _ ≤ count full w; rw [n,eq]; decide)⟩
  · rintro (⟨_,_,s,hs,inc⟩ | ⟨w,hw,eq⟩)
    · obtain ⟨w,hw,rfl⟩ := (sets_exact _).mp hs
      exact ⟨w,(fixed_iff _ ok118 _ _).mpr ⟨((winner_iff _).mp hw).1,
        included List.filter_sublist List.filter_sublist inc⟩⟩
    · refine ⟨w,(fixed_iff _ ok118 _ _).mpr ⟨((four_rule_iff _).mp hw).1,?_⟩⟩
      exact eq ▸ (List.Sublist.refl (hits118 w))

theorem no_triple (t : List E) (h : t ∈ newSets4) : ¬ HasTriple t := by
  intro bad
  have nd := List.pairwise_append.mp four_table.2.2.2.1
  obtain ⟨sub,n⟩ := four_valid t (List.mem_append.mpr (.inr h))
  exact nd.2.2 t ((extended_iff t).mpr ⟨sub,n,bad⟩) t h rfl

theorem new_rules (t : List E) (h : t ∈ newSets4) :
    (atSet rules4 t).Nodup ∧ (atSet rules4 t).length = 6 ∧
    ∀ w, w ∈ atSet rules4 t ↔ worksWith full t.contains w := by
  have nd : rules4.Nodup := all_labeled.2.1.sublist List.filter_sublist
  obtain ⟨sub,n⟩ := four_valid t (List.mem_append.mpr (.inr h))
  have back := readback (by decide +kernel : full.Nodup) sub
  refine ⟨nd.sublist List.filter_sublist,six_each t h,?_⟩
  intro w
  rw [fixed_iff _ ok118,back]
  simp only [atSet,List.mem_filter,four_rule_iff,beq_iff_eq,hits118]
  constructor
  · rintro ⟨⟨hb,_⟩,eq⟩
    rw [eq]
    exact ⟨hb,List.Sublist.refl _⟩
  · rintro ⟨hb,inc⟩
    have lo := low w hb
    have le : count full w ≤ 4 := n ▸ inc.length_le
    have ne : count full w ≠ 3 := fun eq => no_triple t h
      ⟨hits118 w,hits_good w ((winner_iff _).mpr ⟨hb,eq⟩),inc.subset⟩
    have eq : count full w = 4 := by omega
    exact ⟨⟨hb,eq⟩,inc.eq_of_length_le (by change _ ≤ count full w; rw [n,eq]; decide)⟩

theorem indispensable (t : List E) (ht : t ∈ newSets4) (d : E → Bool)
    (sub : full.filter d ⊆ t) (h : ∃ w, worksWith full d w) : full.filter d = t := by
  obtain ⟨ins,n⟩ := four_valid t (List.mem_append.mpr (.inr ht))
  have inc := included List.filter_sublist ins sub
  apply inc.eq_of_length_le
  obtain ⟨w,hw⟩ := h
  obtain ⟨hb,hs⟩ := (fixed_iff _ ok118 _ _).mp hw
  have lo := low w hb
  have le : count full w ≤ (full.filter d).length := hs.length_le
  have ne : count full w ≠ 3 := fun eq => no_triple t ht
    ⟨hits118 w,hits_good w ((winner_iff _).mpr ⟨hb,eq⟩),(hs.trans inc).subset⟩
  omega

theorem four_classification :
    extensions4.length = 2142 ∧ newSets4.length = 84 ∧
    successful4.length = 2226 ∧ successful4.Nodup ∧
    rules4.length = 504 ∧ rules4.Nodup ∧
    (∀ t, t ∈ successful4 ↔ t ∈ masks full 4 ∧ ∃ w, worksWith full t.contains w) ∧
    (∀ t ∈ successful4, t ∈ newSets4 ↔ ¬ HasTriple t) := by
  obtain ⟨a,b,c,nd,_,r,_⟩ := four_table
  refine ⟨a,b,c,nd,r,all_labeled.2.1.sublist List.filter_sublist,?_,?_⟩
  · intro t
    have valid : t ∈ successful4 → t ∈ masks full 4 :=
      fun h => (mem_masks _ _ _).mpr (four_valid _ h)
    have rule : t ∈ masks full 4 → ((∃ w, worksWith full t.contains w) ↔ t ∈ successful4) := by
      intro ht
      obtain ⟨sub,n⟩ := (mem_masks _ _ _).mp ht
      have back := readback (by decide +kernel : full.Nodup) sub
      exact (four_iff _ ((congrArg List.length back).trans n : (full.filter t.contains).length = 4)).trans (by rw [back])
    exact ⟨fun h => ⟨valid h,(rule (valid h)).mpr h⟩,fun h => (rule h.1).mp h.2⟩
  · intro t ht
    refine ⟨no_triple t,fun hn => ?_⟩
    exact (List.mem_append.mp ht).resolve_left (fun h => hn ((extended_iff t).mp h).2.2)

#print axioms four_iff
#print axioms no_triple
#print axioms new_rules
#print axioms indispensable
#print axioms four_classification
end ECM
