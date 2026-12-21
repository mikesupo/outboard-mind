/- Balanced deletion budgets. Normalize one column before exhaustive enumeration. -/
import Archives
namespace ECM
open Sheet33
abbrev Col := C → C
def options : List Col := [perm 0,perm 1,perm 2,perm 3,perm 4,perm 5]
def distinct (x y z : C) := x ≠ y ∧ x ≠ z ∧ y ≠ z
def balanced (w : Paint) := ∀ i : B, distinct (w (i,0)) (w (i,1)) (w (i,2))
theorem perm_ok (f : Col) : distinct (f 0) (f 1) (f 2) ↔ f ∈ options := by
  have key : ∀ x y z : C, (x ≠ y ∧ x ≠ z ∧ y ≠ z) ↔
      options.any (fun g => x == g 0 && y == g 1 && z == g 2) = true := by decide
  constructor
  · intro h
    obtain ⟨g,hg,eq⟩ := List.any_eq_true.mp ((key _ _ _).mp h)
    simp only [Bool.and_eq_true,beq_iff_eq] at eq
    have fg : f = g := by
      funext j
      match j with
      | 0 => exact eq.1.1
      | 1 => exact eq.1.2
      | 2 => exact eq.2
    exact fg.symm ▸ hg
  · intro h
    exact (key _ _ _).mpr (List.any_eq_true.mpr ⟨f,h,by simp⟩)
def assign (a b c d e f g : Col) : Paint := fun v =>
  match v.1 with
  | 0 => a v.2
  | 1 => b v.2
  | 2 => c v.2
  | 3 => d v.2
  | 4 => e v.2
  | 5 => f v.2
  | 6 => g v.2
-- Normalize column zero. Choose an injective permutation of all label names
-- carrying that column to 012. This preserves the bad-clue count.
def count (es : List E) (w : Paint) := (es.filter (solid w)).length
theorem normalize (w : Paint) (hw : balanced w) :
    ∃ g : Paint, balanced g ∧ (∀ j : C, g (0,j) = j) ∧ ∀ es, count es g = count es w := by
  have inv : ∀ a b c : C, a ≠ b → a ≠ c → b ≠ c →
      options.any (fun f => f a == 0 && f b == 1 && f c == 2 &&
        decide (∀ x y : C, f x = f y → x = y)) = true := by decide
  obtain ⟨ha,hb,hc⟩ := hw 0
  obtain ⟨f,_,hf⟩ := List.any_eq_true.mp (inv _ _ _ ha hb hc)
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hf
  obtain ⟨⟨⟨f0,f1⟩,f2⟩,inj⟩ := hf
  refine ⟨fun a => f (w a),?_,?_,?_⟩
  · intro i
    have d := hw i
    exact ⟨fun e => d.1 (inj _ _ e),fun e => d.2.1 (inj _ _ e),fun e => d.2.2 (inj _ _ e)⟩
  · intro j
    match j with | 0 => exact f0 | 1 => exact f1 | 2 => exact f2
  · intro es
    have eq : ∀ x y, (f x == f y) = (x == y) := by
      intro x y
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      exact ⟨inj _ _,congrArg f⟩
    have fn : solid (fun a => f (w a)) = solid w := by
      funext e
      simp [solid,mono,eq]
    unfold count
    rw [fn]

def all_bal (test : Paint → Bool) :=
  options.all fun b => options.all fun c =>
  options.all fun d => options.all fun e => options.all fun f =>
  options.all fun g => test (assign id b c d e f g)

def lower (es : List E) (n : Nat) := all_bal (fun w => decide (n ≤ count es w))
theorem exhaustive (es : List E) (n : Nat) (h : lower es n = true)
    (w : Paint) (hw : balanced w) : n ≤ count es w := by
  obtain ⟨u,hu,ident,same⟩ := normalize w hw
  let a (i : B) : Col := fun j => u (i,j)
  have ha (i : B) := (perm_ok (a i)).mp (hu i)
  have h1 := List.all_eq_true.mp h _ (ha 1)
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
  rw [← same es,← eq]
  exact of_decide_eq_true h6
theorem bound118 : lower full 3 = true := by native_decide
theorem bound98 : lower exceptional 7 = true := by native_decide
theorem boundCore : lower core 6 = true := by native_decide
#print axioms exhaustive
#print axioms bound118
#print axioms bound98
#print axioms boundCore
end ECM
