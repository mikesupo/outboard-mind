/- Proof that the table lookup computes the original monochromatic count.
   All input labels are balanced within columns. No search heuristic is assumed. -/
import MinTests
namespace ECM
open Sheet33

private theorem tab_ok {α : Type} (f : C → α) (i : C) : atC (tab f) i = f i := by
  match i with | 0 | 1 | 2 => rfl

theorem lookup_ok (s : List E) (u : Word) : lookup (cached s) u = score s u := by
  simp only [lookup,cached,tab_ok]
  apply congrArg (score s)
  funext i
  match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl

private theorem meet_iff (w : Paint) (hw : balanced w) (j : C) (x : V) :
    meets (sheet w j) x = (w x == j) := by
  have p : ∀ a b c j : C, a ≠ b → a ≠ c → b ≠ c →
      let t : C := if a == j then 0 else if b == j then 1 else 2
      (t == 0) = (a == j) ∧ (t == 1) = (b == j) ∧ (t == 2) = (c == j) := by decide
  rcases x with ⟨i,k⟩
  have h := p (w (i,0)) (w (i,1)) (w (i,2)) j (hw i).1 (hw i).2.1 (hw i).2.2
  match k with
  | 0 => exact h.1
  | 1 => exact h.2.1
  | 2 => exact h.2.2

private theorem contribution (w : Paint) (hw : balanced w) (e : E) :
    (if insideWord (sheet w 0) e then 1 else 0) +
    (if insideWord (sheet w 1) e then 1 else 0) +
    (if insideWord (sheet w 2) e then 1 else 0) =
    (if solid w e then 1 else 0 : Nat) := by
  have rule : ∀ a b c : C,
      (if a == 0 && b == 0 && c == 0 then 1 else 0) +
      (if a == 1 && b == 1 && c == 1 then 1 else 0) +
      (if a == 2 && b == 2 && c == 2 then 1 else 0) =
      (if mono a b c then 1 else 0 : Nat) := by decide
  simp only [insideWord,meet_iff w hw]
  exact rule _ _ _

private theorem add_head (p : E → Bool) (e : E) (s : List E) :
    ((e::s).filter p).length = (if p e then 1 else 0) + (s.filter p).length := by
  simp only [List.filter_cons]
  split <;> simp [Nat.add_comm]

theorem load_ok (s : List E) (w : Paint) (hw : balanced w) :
    loadSum (cached s) w = count s w := by
  simp only [loadSum,lookup_ok,score,count]
  induction s with
  | nil => rfl
  | cons e s ih =>
    simp only [add_head]
    have h := contribution w hw e
    omega

theorem guard_sound (s : List E) (k : Nat) (test : guardMin s k = true)
    (w : Paint) (hw : balanced w) : k ≤ count s w := by
  obtain ⟨u,hu,ident,same⟩ := normalize w hw
  let a (i : B) : Col := fun j => u (i,j)
  have ha (i : B) := (perm_ok (a i)).mp (hu i)
  have h1 := List.all_eq_true.mp test _ (ha 1)
  have h2 := List.all_eq_true.mp h1 _ (ha 2)
  have h3 := List.all_eq_true.mp h2 _ (ha 3)
  have h4 := List.all_eq_true.mp h3 _ (ha 4)
  have h5 := List.all_eq_true.mp h4 _ (ha 5)
  have h6 := List.all_eq_true.mp h5 _ (ha 6)
  have eq : assign id (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) = u := by
    funext ⟨i,j⟩
    match i with
    | 0 => exact (ident j).symm
    | 1 | 2 | 3 | 4 | 5 | 6 => rfl
  rw [←same s,←load_ok s u hu,←eq]
  exact of_decide_eq_true h6

theorem passes_sound (r : Claim) (ok : Valid (fromCode r.1)) (h : passes r = true)
    (n : Nat) : succeeds (fromCode r.1) n ↔ r.2.1 ≤ n := by
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  rw [threshold _ ok]
  constructor
  · rintro ⟨w,hw,hc⟩
    exact Nat.le_trans (guard_sound _ _ h.2 w hw) hc
  · intro le
    exact ⟨chosen r.2.2,h.1.1.2,by rw [h.1.2]; exact le⟩

#print axioms lookup_ok
#print axioms load_ok
#print axioms guard_sound
#print axioms passes_sound
end ECM
