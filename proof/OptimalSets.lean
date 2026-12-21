/- Every Clue Matters | Michael S. Moniz | S.A.I.L. private
   Exact classification of successful three-clue deletions, row 118. -/
import Patterns
namespace ECM
open Sheet33
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

theorem readback {α : Type} [BEq α] [LawfulBEq α] {xs t : List α}
    (nd : xs.Nodup) (hs : t.Sublist xs) : xs.filter t.contains = t := by
  induction hs with
  | slnil => rfl
  | @cons a b x h ih =>
    obtain ⟨nx,nb⟩ := List.nodup_cons.mp nd
    have miss : x ∉ a := fun hx => nx (h.subset hx)
    rw [List.filter_cons_of_neg (by simpa using miss)]
    exact ih nb
  | @cons₂ a b x h ih =>
    obtain ⟨nx,nb⟩ := List.nodup_cons.mp nd
    rw [List.filter_cons_of_pos (by simp)]
    apply congrArg (x :: ·)
    refine Eq.trans ?_ (ih nb)
    apply List.filter_congr
    intro e he
    have ne : e ≠ x := by rintro rfl; exact nx he
    simp [ne]

theorem fixed_winners (d : E → Bool) (n : (full.filter d).length = 3) (w : Paint) :
    worksWith full d w ↔ w ∈ atSet winners (full.filter d) := by
  have lower3 : ∀ u, balanced u → 3 ≤ count full u := by
    intro u hu
    exact (balanced118 _).mp ((threshold full ok118 _).mpr ⟨u,hu,Nat.le_refl _⟩)
  rw [optimal_iff full ok118 3 lower3 d n]
  simp only [atSet,List.mem_filter,winner_iff,beq_iff_eq,hits118]
  exact ⟨fun h => ⟨⟨h.1,(congrArg List.length h.2).trans n⟩,h.2⟩,
    fun h => ⟨h.1.1,h.2⟩⟩

theorem successful_iff (d : E → Bool) (n : (full.filter d).length = 3) :
    (∃ w, worksWith full d w) ↔ full.filter d ∈ goodSets := by
  rw [sets_exact]
  simp only [fixed_winners d n,atSet,List.mem_filter,beq_iff_eq]

theorem bundle_iff (p : Pattern) (i : B) :
    (∃ w, worksWith full (bundle p i).contains w) ↔ p ∈ goodPatterns := by
  have eq := list_facts.2.2.2.1 i p
  have n : (full.filter (bundle p i).contains).length = 3 := by rw [eq]; rfl
  rw [successful_iff _ n,eq]
  exact list_facts.2.2.1 p i

theorem fixed_rules (p : Pattern) (hp : p ∈ goodPatterns) (i : B) :
    let ws := atSet winners (bundle p i)
    ws.Nodup ∧ ws.length = (if p == 0 then 6 else 12) ∧
    ∀ w, w ∈ ws ↔ worksWith full (bundle p i).contains w := by
  have eq := list_facts.2.2.2.1 i p
  have n : (full.filter (bundle p i).contains).length = 3 := by rw [eq]; rfl
  refine ⟨labeled_optima.2.1.sublist List.filter_sublist,rules_per_bundle p hp i,?_⟩
  intro w
  rw [fixed_winners _ n,eq]

theorem twenty_one :
    (masks full 3).length = 187460 ∧ (masks full 3).Nodup ∧
    goodSets.length = 21 ∧ goodSets.Nodup ∧
    (∀ t, t ∈ goodSets ↔ t ∈ masks full 3 ∧ ∃ w, worksWith full t.contains w) ∧
    (∀ d : E → Bool, (full.filter d).length = 3 →
      ((∃ w, worksWith full d w) ↔
        ∃ p ∈ goodPatterns, ∃ i : B, bundle p i = full.filter d)) := by
  refine ⟨total_triples.1,total_triples.2.1,list_facts.1,list_facts.2.1,?_,?_⟩
  · intro t
    constructor
    · intro h
      obtain ⟨p,hp,i,rfl⟩ := (good_shape _).mp h
      have sub : (bundle p i).Sublist full := by
        rw [←list_facts.2.2.2.1 i p]
        exact List.filter_sublist
      exact ⟨(mem_masks _ _ _).mpr ⟨sub,rfl⟩,(bundle_iff p i).mpr hp⟩
    · rintro ⟨ht,hw⟩
      obtain ⟨sub,n⟩ := (mem_masks _ _ _).mp ht
      have eq := readback (by decide +kernel : full.Nodup) sub
      rw [←eq]
      exact (successful_iff _ (by rw [eq]; exact n)).mp hw
  · intro d n
    exact (successful_iff d n).trans (good_shape _)

#print axioms readback
#print axioms fixed_winners
#print axioms successful_iff
#print axioms bundle_iff
#print axioms fixed_rules
#print axioms twenty_one
end ECM
