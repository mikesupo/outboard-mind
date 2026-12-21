/- Every Clue Matters | Michael S. Moniz | S.A.I.L. private
   Extend a successful triple, or use four indispensable clues. -/
import FourTable
namespace ECM
open Sheet33
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

theorem sum210 : (goodSets.map (fun t => (atSet winners t).length)).sum = 210 := by
  have eq : goodSets.map (fun t => (atSet winners t).length) =
      goodSets.map (fun t => if (bases.map (bundle 0)).contains t then 6 else 12) := by
    apply List.map_congr_left
    intro t ht
    obtain ⟨p,hp,i,rfl⟩ := (good_shape _).mp ht
    rw [rules_per_bundle p hp i]
    have test : ∀ a : Pattern, ∀ b : B, waysAt a =
        (if (bases.map (bundle 0)).contains (bundle a b) then 6 else 12) := by decide +kernel
    exact test _ _
  rw [eq]
  rfl

private theorem nd118 : full.Nodup := by decide +kernel

theorem included {s t : List E} (hs : s.Sublist full) (ht : t.Sublist full)
    (sub : s ⊆ t) : s.Sublist t := by
  have q := hs.filter t.contains
  rw [readback nd118 ht, List.filter_eq_self.mpr (fun x hx => List.contains_iff_mem.mpr (sub hx))] at q
  exact q

def HasTriple (t : List E) := ∃ s ∈ goodSets, s ⊆ t

theorem four_valid (t : List E) (h : t ∈ successful4) : t.Sublist full ∧ t.length = 4 := by
  have size := List.all_eq_true.mp four_table.2.2.2.2.1 t h
  refine ⟨?_,eq_of_beq size⟩
  rcases List.mem_append.mp h with h | h
  · obtain ⟨s,_,he⟩ := List.mem_flatMap.mp h
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp he
    exact List.filter_sublist
  · obtain ⟨s,_,hi⟩ := List.mem_flatMap.mp h
    obtain ⟨i,_,hj⟩ := List.mem_flatMap.mp hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hj
    exact List.filter_sublist

theorem extended_iff (t : List E) :
    t ∈ extensions4 ↔ t.Sublist full ∧ t.length = 4 ∧ HasTriple t := by
  constructor
  · intro h
    obtain ⟨sub,n⟩ := four_valid _ (List.mem_append.mpr (.inl h))
    obtain ⟨s,hs,he⟩ := List.mem_flatMap.mp h
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp he
    have ins := ((mem_masks _ _ _).mp ((twenty_one.2.2.2.2.1 _).mp hs).1).1
    refine ⟨sub,n,s,hs,?_⟩
    intro x hx
    exact List.mem_filter.mpr ⟨ins.subset hx, by simp [hx]⟩
  · rintro ⟨ht,n,s,hs,sub⟩
    obtain ⟨ins,k⟩ := (mem_masks _ _ _).mp ((twenty_one.2.2.2.2.1 _).mp hs).1
    have outside : ∃ e ∈ t, e ∉ s := by
      apply Classical.byContradiction
      intro no
      have inc : t ⊆ s := fun {e} he => Classical.byContradiction (fun neg => no ⟨e,he,neg⟩)
      have le := (included ht ins inc).length_le
      omega
    obtain ⟨e,he,ne⟩ := outside
    have extra : e ∈ full.filter (fun x => !s.contains x) :=
      List.mem_filter.mpr ⟨ht.subset he,by simp [ne]⟩
    have hg : grow s e ∈ extensions4 :=
      List.mem_flatMap.mpr ⟨s,hs,List.mem_map.mpr ⟨e,extra,rfl⟩⟩
    have size := (four_valid _ (List.mem_append.mpr (.inl hg))).2
    have inc : grow s e ⊆ t := by
      intro x hx
      have h := (List.mem_filter.mp hx).2
      simp only [Bool.or_eq_true,List.contains_iff_mem,beq_iff_eq] at h
      rcases h with h|rfl
      · exact sub h
      · exact he
    have eq := (included (show (grow s e).Sublist full from List.filter_sublist) ht inc).eq_of_length_le
      (by rw [size,n]; decide)
    exact eq ▸ hg

theorem four_rule_iff (w : Paint) :
    w ∈ rules4 ↔ balanced w ∧ count full w = 4 := by
  simp only [rules4,List.mem_filter,mem_candidates,beq_iff_eq]
  exact ⟨fun h => ⟨h.1,(load_ok full w h.1).symm.trans h.2⟩,
    fun h => ⟨h.1,(load_ok full w h.1).trans h.2⟩⟩

theorem six_each (t : List E) (ht : t ∈ newSets4) : (atSet rules4 t).length = 6 := by
  have h := (Bool.and_eq_true_iff.mp four_table.2.2.2.2.2.2).2
  have n := List.all_eq_true.mp h t ht
  exact eq_of_beq n

theorem new_exact (t : List E) :
    t ∈ newSets4 ↔ ∃ w ∈ rules4, hits118 w = t := by
  constructor
  · intro ht
    have n : 0 < (atSet rules4 t).length := by rw [six_each t ht]; decide
    obtain ⟨w,hw⟩ := List.length_pos_iff_exists_mem.mp n
    exact ⟨w,(List.mem_filter.mp hw).1,eq_of_beq (List.mem_filter.mp hw).2⟩
  · rintro ⟨w,hw,rfl⟩
    have h := (Bool.and_eq_true_iff.mp four_table.2.2.2.2.2.2).1
    exact List.contains_iff_mem.mp (List.all_eq_true.mp h w hw)

#print axioms sum210
#print axioms included
#print axioms four_valid
#print axioms extended_iff
#print axioms four_rule_iff
#print axioms six_each
#print axioms new_exact
end ECM
