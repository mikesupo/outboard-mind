/-
The Outboard Mind | independent review candidate, 19 December 2026
Michael S. Moniz, S.A.I.L. | Lean implementation by ChatGPT
Companion to the unchanged main v0.5 source. Lean 4.19.0 and Std.
-/
import OutboardSpectrum

namespace Outboard

-- Threshold form of Proposition 1. X is an arbitrary budget, including 0.
def AdaptiveRule (qs : List (List Record)) (k X : Nat) (f : Record → Nat) : Prop :=
  (∀ a, f a < k) ∧ ∀ xs ∈ qs, ∀ j < k,
    ∃ s : Search, s.depth ≤ X ∧ ∀ a ∈ xs.filter (fun a => f a == j), s.wins a

theorem prescribed_threshold (qs : List (List Record)) (k X : Nat) (f : Record → Nat)
    (nd : ∀ xs ∈ qs, xs.Nodup) :
    AdaptiveRule qs k X f ↔
      (∀ a, f a < k) ∧ ∀ xs ∈ qs, ∀ j < k, load xs f j ≤ X := by
  unfold AdaptiveRule
  constructor
  · rintro ⟨hv,h⟩
    exact ⟨hv, fun xs hx j hj =>
      (bucket_iff xs (nd xs hx) f j X).mp ((adaptive_iff _ _).mp (h xs hx j hj))⟩
  · rintro ⟨hv,h⟩
    exact ⟨hv, fun xs hx j hj =>
      (adaptive_iff _ _).mpr ((bucket_iff xs (nd xs hx) f j X).mpr (h xs hx j hj))⟩

theorem optimum_threshold (qs : List (List Record)) (k X : Nat)
    (nd : ∀ xs ∈ qs, xs.Nodup) :
    (∃ f, AdaptiveRule qs k X f) ↔ Handoff qs k X := by
  rw [handoff_iff qs k X nd]
  exact exists_congr (fun f => prescribed_threshold qs k X f nd)

-- A base subset is represented in increasing order without repetition.
-- Each lift is stored in the same order. The copy choices may depend
-- arbitrarily on the whole subset and the lift index. No offsets assumed.
-- We treat the outer list extensionally, so reordering or repeating
-- an identical clue does not alter the search instance.
def CompleteCover (k d m : Nat) (qs : List (List Record)) : Prop :=
  ∃ L : List Nat → Nat → List Record,
    (∀ xs, xs ∈ qs ↔ ∃ b, (b.Sublist (List.range d) ∧ b.length = m) ∧
         ∃ t, t < k ∧ L b t = xs) ∧
    (∀ b, b.Sublist (List.range d) → b.length = m → ∀ t < k,
       (L b t).map Prod.fst = b ∧ (L b t).Nodup ∧
       ∀ a ∈ L b t, a.2 < k) ∧
    (∀ b, b.Sublist (List.range d) → b.length = m →
       ∀ a ∈ b, ∀ u < k, ∃ t, (t < k ∧ (a,u) ∈ L b t) ∧
          ∀ v, (v < k ∧ (a,u) ∈ L b v) → v = t) ∧
    (∀ b c, b.Sublist (List.range d) → c.Sublist (List.range d) →
       b.length = m → c.length = m → ∀ t < k, ∀ u < k,
         (∀ a, a ∈ L b t ↔ a ∈ L c u) → b = c ∧ t = u)

private theorem layer_valid (k : Nat) (hk : 0 < k) (o : Nat → Nat)
    (t : Nat) (b : List Nat) : ∀ a ∈ layer k o t b, a.2 < k := by
  induction b with
  | nil => simp [layer]
  | cons b bs ih =>
    intro a ha
    rcases List.mem_cons.mp ha with h | h
    · subst a
      exact Nat.mod_lt _ hk
    · exact ih a h

theorem offsets_are_covers (k d m : Nat) (o : Nat → Nat) (hk : 0 < k) (hm : 0 < m) :
    CompleteCover k d m (systemCues k d m o) := by
  refine ⟨fun b t => layer k o t b, mem_system k d m o, ?_, ?_, ?_⟩
  · intro b hb _ t _
    exact ⟨projection k o t b, layerNodup k o t b (hb.nodup List.nodup_range),
      layer_valid k hk o t b⟩
  · intro b hb _ a ha u hu
    exact occurrence k o b (hb.nodup List.nodup_range) a u ha hu
  · intro b c hb hc hlen _ t ht u hu h
    exact distinct_set k d o t u ht hu b c hb hc (hlen.symm ▸ hm) h

-- Universal necessity uses only a nonempty family of uniform clues.
theorem uniform_bounds (qs : List (List Record)) (k m r : Nat)
    (hk : 0 < k) (ne : ∃ xs, xs ∈ qs)
    (uniform : ∀ xs ∈ qs, xs.Nodup ∧ xs.length = m)
    (opt : ∀ X, Handoff qs k X ↔ r ≤ X) : m ≤ k*r ∧ r ≤ m := by
  have nd := fun xs hx => (uniform xs hx).1
  constructor
  · obtain ⟨xs,hx⟩ := ne
    obtain ⟨f,hf,h⟩ := (handoff_iff qs k r nd).mp ((opt r).mpr (Nat.le_refl r))
    have cap := capacity xs f k r (fun a _ => hf a) (h xs hx)
    exact (uniform xs hx).2 ▸ cap
  · apply (opt m).mp
    apply (handoff_iff qs k m nd).mpr
    refine ⟨fun _ => 0, fun _ => hk, ?_⟩
    intro xs hx j _
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (uniform xs hx).2)

theorem ceiling_threshold (k m r : Nat) (hk : 0 < k) :
    (m + k - 1) / k ≤ r ↔ m ≤ k*r := by
  rw [Nat.div_le_iff_le_mul hk, Nat.mul_comm r k]
  omega

-- Theorem 2 in the paper, with the ceiling written by integer division.
theorem all_cover_spectrum (k m r : Nat) (hk : 2 ≤ k) (hm : 2 ≤ m) :
    (∃ qs, CompleteCover k (baseSize k m) m qs ∧
      ∀ X, Handoff qs k X ↔ r ≤ X) ↔
    ((m+k-1)/k ≤ r ∧ r ≤ m) := by
  have kp : 0 < k := by omega
  have mp : 0 < m := by omega
  rw [ceiling_threshold k m r kp]
  constructor
  · rintro ⟨qs, ⟨L,mem,valid,_,_⟩, opt⟩
    refine uniform_bounds qs k m r kp ?_ ?_ opt
    · exact ⟨L (List.range m) 0, (mem _).mpr
        ⟨List.range m, ⟨List.range_sublist.mpr (baseLarge k m kp),List.length_range⟩,
        0,kp,rfl⟩⟩
    · intro xs hx
      obtain ⟨b,⟨hb,hl⟩,t,ht,rfl⟩ := (mem xs).mp hx
      obtain ⟨proj,nd,_⟩ := valid b hb hl t ht
      exact ⟨nd, by simpa using (congrArg List.length proj).trans hl⟩
  · intro h
    obtain ⟨o,ho⟩ := (spectrum k m r kp mp).mpr h
    exact ⟨_, offsets_are_covers _ _ _ o kp mp, ho⟩

-- Theorem 3 using the same ceiling expression.
theorem fixed_spectrum_ceiling (k d m r : Nat) (hk : 2 ≤ k) (hm : 2 ≤ m)
    (hd : m ≤ d) :
    (∃ f : Record → Nat, Balanced k f ∧
      ∀ X, UsingRule (systemCues k d m id) k X f ↔ r ≤ X) ↔
    ((m+k-1)/k ≤ r ∧ r ≤ m) := by
  have kp : 0 < k := by omega
  rw [ceiling_threshold k m r kp]
  exact fixed_spectrum k d m r kp (by omega) hd

-- The same classification stated directly in terms of adaptive yes/no searches.
theorem adaptive_cover_spectrum (k m r : Nat) (hk : 2 ≤ k) (hm : 2 ≤ m) :
    (∃ qs, CompleteCover k (baseSize k m) m qs ∧
      ∀ X, (∃ f, AdaptiveRule qs k X f) ↔ r ≤ X) ↔
    ((m+k-1)/k ≤ r ∧ r ≤ m) := by
  rw [← all_cover_spectrum k m r hk hm]
  apply exists_congr
  intro qs
  have nd : CompleteCover k (baseSize k m) m qs → ∀ xs ∈ qs, xs.Nodup := by
    rintro ⟨L,mem,valid,_,_⟩ xs hx
    obtain ⟨b,⟨hb,hl⟩,t,ht,rfl⟩ := (mem xs).mp hx
    exact (valid b hb hl t ht).2.1
  constructor
  · rintro ⟨h,exactCost⟩
    exact ⟨h,fun X => (optimum_threshold qs k X (nd h)).symm.trans (exactCost X)⟩
  · rintro ⟨h,exactCost⟩
    exact ⟨h,fun X => (optimum_threshold qs k X (nd h)).trans (exactCost X)⟩

-- The optimum of the fixed staggered archive, independent of the prescribed rule.
theorem fixed_optimum (k d m X : Nat) (hk : 2 ≤ k) (hd : m ≤ d) :
    Handoff (systemCues k d m id) k X ↔ (m+k-1)/k ≤ X := by
  have kp : 0 < k := by omega
  rw [ceiling_threshold k m X kp]
  constructor
  · intro h
    exact anyLower k d m X id kp hd ((bridge k d m X id).mp h)
  · intro h
    exact ⟨_, (copy_cost k d m X kp hd).mpr h⟩

#print axioms adaptive_cover_spectrum
#print axioms fixed_optimum
#print axioms prescribed_threshold
#print axioms optimum_threshold
#print axioms offsets_are_covers
#print axioms uniform_bounds
#print axioms ceiling_threshold
#print axioms all_cover_spectrum
#print axioms fixed_spectrum_ceiling
end Outboard
