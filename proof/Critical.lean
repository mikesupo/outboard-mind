/- Every Clue Matters | Michael S. Moniz | S.A.I.L. private
   The exact cost for the original retrieval predicate, with fresh
   labelings allowed after a deletion. No balance restriction here. -/
import ForceSound
import Repairs
import InputOrder
import Separate
namespace ECM
open Sheet33

private theorem pair_after {s : List E} (cols : columns s) {e : E} (he : e ∈ s)
    (w : Paint) : ∃ d ∈ withoutEdge s e, 2 ≤ price w d := by
  let j : B → C := fun i => if has e (i,0) then 1 else 0
  have away (i : B) : has e (i,j i) ≠ true := by
    intro h
    by_cases z : has e (i,0) = true
    · have one : has e (i,1) = true := by simpa [j,z] using h
      have adj : together s (i,0) (i,1) = true :=
        List.any_eq_true.mpr ⟨e,he,Bool.and_eq_true_iff.mpr ⟨z,one⟩⟩
      exact (cols i 0 i 1 (by simp)).mp adj rfl
    · simp [j,z] at h
  have hit {i k : B} (ne : i ≠ k) (eq : w (i,j i) = w (k,j k)) :
      ∃ d ∈ withoutEdge s e, 2 ≤ price w d := by
    have diff : (i,j i) ≠ (k,j k) := fun h => ne (congrArg Prod.fst h)
    apply pair_bound _ w _ _ diff _ eq
    obtain ⟨d,hd,h⟩ := List.any_eq_true.mp ((cols i (j i) k (j k) diff).mpr ne)
    have dn : d ≠ e := by rintro rfl; exact away i (Bool.and_eq_true_iff.mp h).1
    exact List.any_eq_true.mpr ⟨d,List.mem_filter.mpr ⟨hd,by simp [dn]⟩,h⟩
  have pigeon : ∀ a b c d : C, a=b ∨ a=c ∨ a=d ∨ b=c ∨ b=d ∨ c=d := by decide
  rcases pigeon (w (0,j 0)) (w (1,j 1)) (w (2,j 2)) (w (3,j 3)) with h|h|h|h|h|h
  all_goals exact hit (by decide) h

theorem deletion_floor {s : List E} (ok : Valid s) (cols : columns s)
    {e : E} (he : e ∈ s) {X : Nat} (h : Can (withoutEdge s e) X) : 2 ≤ X := by
  have sub : withoutEdge s e ⊆ s := fun _ ha => (List.mem_filter.mp ha).1
  obtain ⟨w,hw⟩ := (search_iff _ (fun d hd => ok d (sub hd)) _).mp h
  obtain ⟨d,hd,low⟩ := pair_after cols he w
  exact Nat.le_trans low (hw d hd)

theorem needed_sub (a : Code) : needed a ⊆ fromCode a := by
  unfold needed
  split
  · subst a
    change core ⊆ exceptional
    exact core_sub
  · split
    · subst a
      exact (List.Sublist.map _ List.filter_sublist : inputCore.Sublist (fromCode code106)).subset
    · exact List.Subset.refl _

theorem repair_exists (a : Code) (ha : a ∈ listed) (e : E) (he : e ∈ needed a) :
    ∃ w : Paint, ∀ d ∈ withoutEdge (fromCode a) e, price w d ≤ 2 := by
  have mem := needed_sub a he
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
  rw [←all_repairs.1] at ha
  obtain ⟨⟨b,z⟩,hz,hb⟩ := List.mem_map.mp ha
  change b = a at hb
  subst b
  have ok : repairs a z = true := List.all_eq_true.mp all_repairs.2 (a,z) hz
  have h := List.all_eq_true.mp ok x hx
  have inc := List.contains_iff_mem.mpr he
  simp only [inc,Bool.or_true,Bool.not_true,Bool.false_or] at h
  refine ⟨proposed z x,fun d hd => (small _ _).mpr ?_⟩
  have neg : (!solid (proposed z x) d) = true := List.all_eq_true.mp h d hd
  simpa using neg

theorem subfamily_iff (a : Code) (ha : a ∈ listed) (s : List E) (hs : s ⊆ fromCode a) :
    (∀ X, Can s X ↔ 3 ≤ X) ↔ needed a ⊆ s := by
  constructor
  · intro h e he
    apply Classical.byContradiction
    intro missing
    obtain ⟨w,hw⟩ := repair_exists a ha e he
    have ok : Valid s := fun d hd => (all_shapes a ha).1 d (hs hd)
    have good : Can s 2 := by
      apply (search_iff _ ok _).mpr
      refine ⟨w,fun d hd => hw d (List.mem_filter.mpr ⟨hs hd,?_⟩)⟩
      have ne : d ≠ e := by rintro rfl; exact missing hd
      simp [ne]
    exact (by decide : ¬ 3 ≤ 2) ((h 2).mp good)
  · unfold needed
    split
    · subst a
      exact (core_iff s hs).mpr
    · split
      · subst a
        exact (core106_input_iff s hs).mpr
      · intro inside
        apply cost3 s (fun d hd => (all_shapes a ha).1 d (hs hd))
        intro w
        obtain ⟨d,hd,solid'⟩ := listed_forced a ha w
        exact ⟨d,inside hd,solid'⟩

theorem unique_minimal (a : Code) (ha : a ∈ listed) (s : List E) (hs : s ⊆ fromCode a) :
    Minimal s ↔ (s ⊆ needed a ∧ needed a ⊆ s) := by
  constructor
  · rintro ⟨h,minimal⟩
    have sub := (subfamily_iff a ha s hs).mp h
    exact ⟨minimal _ sub ((subfamily_iff a ha _ (needed_sub a)).mpr (List.Subset.refl _)),sub⟩
  · rintro ⟨left,right⟩
    refine ⟨(subfamily_iff a ha s hs).mpr right,?_⟩
    intro t ht h x hx
    exact (subfamily_iff a ha t (fun _ hy => hs (ht hy))).mp h (left hx)

theorem deletion_cost_exact (a : Code) (ha : a ∈ listed) (e : E) (he : e ∈ fromCode a)
    (X : Nat) : Can (withoutEdge (fromCode a) e) X ↔ (if e ∈ needed a then 2 else 3) ≤ X := by
  have shape := all_shapes a ha
  have sub : withoutEdge (fromCode a) e ⊆ fromCode a := fun _ hd => (List.mem_filter.mp hd).1
  split
  · rename_i yes
    refine ⟨deletion_floor shape.1 shape.2.2.1 he,?_⟩
    intro h
    obtain ⟨w,hw⟩ := repair_exists a ha e yes
    have ok : Valid (withoutEdge (fromCode a) e) := fun d hd => shape.1 d (sub hd)
    exact (search_iff _ ok _).mpr ⟨w,fun d hd => Nat.le_trans (hw d hd) h⟩
  · rename_i no
    apply (subfamily_iff a ha _ sub).mpr _ X
    intro d hd
    have ne : d ≠ e := by rintro rfl; exact no hd
    exact List.mem_filter.mpr ⟨needed_sub a hd,by simp [ne]⟩

#print axioms deletion_floor
#print axioms needed_sub
#print axioms repair_exists
#print axioms subfamily_iff
#print axioms unique_minimal
#print axioms deletion_cost_exact
end ECM
