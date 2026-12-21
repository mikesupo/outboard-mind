/-
The Outboard Mind | S.A.I.L. | private connected-cover supplement
Michael S. Moniz. Witness from Claude, Review 03, section 3.1.
Independent sheet test and Lean formulation by ChatGPT. Lean 4.19.0, Std.
This is a finite computation with native_decide. Inspect #print axioms.
-/
import Std

namespace Sheet33
abbrev C := Fin 3
abbrev B := Fin 7
abbrev Word := B → C
def colors : List C := [0,1,2]
def bases : List B := [0,1,2,3,4,5,6]

def word (a b c d e f g : C) : Word
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | 6 => g

def words : List Word :=
  colors.flatMap fun a =>
  colors.flatMap fun b =>
  colors.flatMap fun c =>
  colors.flatMap fun d =>
  colors.flatMap fun e =>
  colors.flatMap fun f =>
  colors.flatMap fun g =>
  [word a b c d e f g]

theorem occurs (w : Word) : w ∈ words := by
  have hc : ∀ c : C, c ∈ colors := by decide
  unfold words
  simp only [List.mem_flatMap, List.mem_singleton]
  refine ⟨w 0,hc _,w 1,hc _,w 2,hc _,w 3,hc _,w 4,hc _,w 5,hc _,w 6,hc _,?_⟩
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl

def inside (w : Word) : Bool :=
  bases.all fun i => !(w i == w (i+2) && w i == w (i+4))

def step (x y : Word) : Bool :=
  bases.all fun i =>
    let a := x i
    !(a == x (i+2) && a == y (i+1)) &&
    !(a == x (i+1) && (a == y (i+3) || a == y (i+4) || a == y (i+5)))

def legal : List Word := words.filter inside

def noLoop : Bool :=
  legal.all fun x =>
    let prev := legal.filter fun z => step z x
    let next := legal.filter (step x)
    next.all fun y => prev.all fun z => !(step y z)

set_option maxHeartbeats 1000000 in
theorem checked : noLoop = true := by native_decide

theorem noTriangle (x y z : Word)
    (hx : inside x = true) (hy : inside y = true) (hz : inside z = true)
    (hxy : step x y = true) (hyz : step y z = true) (hzx : step z x = true) : False := by
  have mx : x ∈ legal := List.mem_filter.mpr ⟨occurs x, hx⟩
  have my : y ∈ legal := List.mem_filter.mpr ⟨occurs y, hy⟩
  have mz : z ∈ legal := List.mem_filter.mpr ⟨occurs z, hz⟩
  have h := checked
  unfold noLoop at h
  have hx' := List.all_eq_true.mp h x mx
  have hy' := List.all_eq_true.mp hx' y (List.mem_filter.mpr ⟨my, hxy⟩)
  have hz' := List.all_eq_true.mp hy' z (List.mem_filter.mpr ⟨mz, hzx⟩)
  simp [hyz] at hz'

abbrev Pattern := Fin 5
abbrev Coloring := C → Word

def mono (a b c : C) : Bool := a == b && a == c

-- One table supplies the same three labels to both tests (Review 05).
def onClue (test : C → C → C → Bool) (w : Coloring) (j : C) (i : B) : Pattern → Bool
  | 0 => test (w j i) (w j (i+2)) (w (j+1) (i+1))
  | 1 => test (w j i) (w j (i+1)) (w (j+1) (i+3))
  | 2 => test (w j i) (w j (i+1)) (w (j+1) (i+4))
  | 3 => test (w j i) (w j (i+1)) (w (j+1) (i+5))
  | 4 => test (w j i) (w j (i+2)) (w j (i+4))

def bad := onClue mono

def pairMatch (a b c : C) : Bool := a == b || a == c || b == c
def twoSame := onClue pairMatch

theorem forced (w : Coloring) : ∃ j i p, bad w j i p = true := by
  apply Classical.byContradiction
  intro hn
  have h (j : C) (i : B) (p : Pattern) : bad w j i p = false := by
    cases he : bad w j i p with
    | false => rfl
    | true => exact False.elim (hn ⟨j,i,p,he⟩)
  have hi (j : C) : inside (w j) = true := by
    apply List.all_eq_true.mpr
    intro i _
    change (!bad w j i 4) = true
    rw [h]; rfl
  have hs (j : C) : step (w j) (w (j+1)) = true := by
    apply List.all_eq_true.mpr
    intro i _
    have h0 := h j i 0
    have h1 := h j i 1
    have h2 := h j i 2
    have h3 := h j i 3
    simp only [bad, onClue, mono] at h0 h1 h2 h3
    change (!(w j i == w j (i+2) && w j i == w (j+1) (i+1)) &&
      !(w j i == w j (i+1) && (w j i == w (j+1) (i+3) ||
      w j i == w (j+1) (i+4) || w j i == w (j+1) (i+5)))) = true
    rw [h0]
    cases he : (w j i == w j (i+1)) with
    | false => rfl
    | true =>
      rw [he, Bool.true_and] at h1 h2 h3
      rw [h1,h2,h3]
      rfl
  exact noTriangle (w 0) (w 1) (w 2) (hi 0) (hi 1) (hi 2) (hs 0) (hs 1) (hs 2)

-- Each row is a coloring whose only bad clue is the indicated pattern at (0,0).
def exampleFor : Pattern → Coloring
  | 0, 0 => word 0 1 0 0 1 1 2
  | 0, 1 => word 2 0 0 1 0 2 1
  | 0, 2 => word 0 2 0 1 2 2 1
  | 1, 0 => word 0 0 0 1 2 1 2
  | 1, 1 => word 0 1 1 0 2 1 2
  | 1, 2 => word 1 0 0 1 2 0 2
  | 2, 0 => word 0 0 1 0 2 1 2
  | 2, 1 => word 0 0 1 2 0 1 2
  | 2, 2 => word 1 0 0 1 1 2 2
  | 3, 0 => word 0 0 1 0 0 1 2
  | 3, 1 => word 2 2 1 1 2 0 1
  | 3, 2 => word 2 0 2 1 1 0 2
  | 4, 0 => word 0 0 0 1 0 2 1
  | 4, 1 => word 0 1 0 2 1 2 2
  | 4, 2 => word 2 1 0 1 0 2 2

def shifted (j : C) (i : B) (p : Pattern) : Coloring :=
  fun v u => exampleFor p (v-j) (u-i)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem exactlyOne : ∀ (j : C) (i : B) (p : Pattern) (v : C) (u : B) (q : Pattern),
    bad (shifted j i p) v u q = decide (v = j ∧ u = i ∧ q = p) := by
  decide

theorem edgeCritical (j : C) (i : B) (p : Pattern) :
    ∃ w : Coloring, ∀ v u q, bad w v u q = true ↔ v = j ∧ u = i ∧ q = p := by
  refine ⟨shifted j i p, ?_⟩
  intro v u q
  rw [exactlyOne, decide_eq_true_eq]

-- One intact sheet already forces a repeated color in an internal clue.
def repeatAt (w : Word) (i : B) : Bool :=
  w i == w (i+2) || w i == w (i+4) || w (i+2) == w (i+4)

theorem lowerTwo (w : Coloring) (removed : C) :
    ∃ j : C, j ≠ removed ∧ ∃ i : B, repeatAt (w j) i = true := by
  have neq : ∀ c : C, c + 1 ≠ c := by decide
  refine ⟨removed+1,neq _,?_⟩
  let x := w (removed+1)
  -- Two adjacent rainbow triples on the step-two cycle agree at the outer ends.
  have slide : ∀ a b c d : C,
      (a == b || a == c || b == c) = true ∨
      (b == c || b == d || c == d) = true ∨ a = d := by decide
  rcases slide (x 0) (x 2) (x 4) (x 6) with h | h | h0
  · exact ⟨0,h⟩
  · exact ⟨2,h⟩
  rcases slide (x 6) (x 1) (x 3) (x 5) with h | h | h6
  · exact ⟨6,h⟩
  · exact ⟨1,h⟩
  refine ⟨5,?_⟩
  change (x 5 == x 0 || x 5 == x 2 || x 0 == x 2) = true
  rw [h0,h6]
  simp

-- Upper and lower conditions for a specified deleted index.
-- A bad (all equal) triple costs three. A repetition costs at least two.
-- The lower bound produces an intact internal triple (pattern 4, zero based).
def remains (j : C) (i : B) (p : Pattern) (v : C) (u : B) (q : Pattern) : Prop :=
  ¬ (v = j ∧ u = i ∧ q = p)

theorem afterDeletion (j : C) (i : B) (p : Pattern) :
    (∃ w : Coloring, ∀ v u q, remains j i p v u q → bad w v u q = false) ∧
    (∀ w : Coloring, ∃ v u q, remains j i p v u q ∧ twoSame w v u q = true) := by
  constructor
  · obtain ⟨w, hw⟩ := edgeCritical j i p
    refine ⟨w, ?_⟩
    intro v u q left
    cases hb : bad w v u q with
    | false => rfl
    | true => exact False.elim (left ((hw v u q).mp hb))
  · intro w
    obtain ⟨v, h, u, hu⟩ := lowerTwo w j
    exact ⟨v, u, 4, fun he => h he.1, hu⟩

#print axioms afterDeletion
#print axioms lowerTwo
#print axioms forced
#print axioms edgeCritical
end Sheet33
