/- How a renaming preserves columns. A renaming is represented by a vertex
   map with an inverse. It carries each unordered clue to a clue and back. -/
import Listed
namespace ECM
open Sheet33
def Carries (s t : List E) (f : V → V) :=
  ∀ e ∈ s, ∃ d ∈ t, ∀ x : V, has e x = true → has d (f x) = true

theorem maps_pairs {s t : List E} {f : V → V} (h : Carries s t f) (x y : V)
    (p : together s x y = true) : together t (f x) (f y) = true := by
  obtain ⟨e,he,hp⟩ := List.any_eq_true.mp p
  obtain ⟨d,hd,hm⟩ := h e he
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp hp
  exact List.any_eq_true.mpr ⟨d,hd,Bool.and_eq_true_iff.mpr ⟨hm x a,hm y b⟩⟩

theorem one_column {s t : List E} {f g : V → V}
    (cs : columns s) (ct : columns t) (gf : ∀ x, g (f x) = x) (back : Carries t s g)
    (x y : V) (he : x.1 = y.1) : (f x).1 = (f y).1 := by
  by_cases e : x = y
  · rw [e]
  apply Classical.byContradiction
  intro ne
  have p := (ct (f x).1 (f x).2 (f y).1 (f y).2
    (fun h => ne (congrArg Prod.fst h))).mpr ne
  have b := maps_pairs back (f x) (f y) p
  rw [gf,gf] at b
  exact (cs x.1 x.2 y.1 y.2 e).mp b he

theorem separation (w : Paint) (h : balanced w) (x y : V)
    (col : x.1 = y.1) (ne : x ≠ y) : w x ≠ w y := by
  rcases x with ⟨i,j⟩
  rcases y with ⟨a,b⟩
  change i = a at col
  subst a
  have d := h i
  match j,b with
  | 0,0 | 1,1 | 2,2 => exact False.elim (ne rfl)
  | 0,1 => exact d.1
  | 0,2 => exact d.2.1
  | 1,2 => exact d.2.2
  | 1,0 => exact Ne.symm d.1
  | 2,0 => exact Ne.symm d.2.1
  | 2,1 => exact Ne.symm d.2.2

theorem pull {s t : List E} {f g : V → V}
    (cs : columns s) (ct : columns t) (gf : ∀ x, g (f x) = x) (back : Carries t s g)
    (w : Paint) (h : balanced w) : balanced (w ∘ f) := by
  intro i
  have sep (a b : C) (hab : a ≠ b) : w (f (i,a)) ≠ w (f (i,b)) := by
    apply separation w h _ _ (one_column cs ct gf back (i,a) (i,b) rfl)
    intro e
    have e' := congrArg g e
    rw [gf,gf] at e'
    exact hab (congrArg Prod.snd e')
  exact ⟨sep 0 1 (by decide),sep 0 2 (by decide),sep 1 2 (by decide)⟩

theorem intrinsic {a b : Code} (ha : a ∈ listed) (hb : b ∈ listed)
    (f g : V → V) (gf : ∀ x, g (f x) = x) (fg : ∀ y, f (g y) = y)
    (fw : Carries (archive (asRow a)) (archive (asRow b)) f)
    (bw : Carries (archive (asRow b)) (archive (asRow a)) g) :
    (∀ x y : V, x.1 = y.1 ↔ (f x).1 = (f y).1) ∧
    ∀ w : Paint, balanced (w ∘ f) ↔ balanced w := by
  have cs := (all_shapes a ha).2.2.1
  have ct := (all_shapes b hb).2.2.1
  constructor
  · intro x y
    refine ⟨one_column cs ct gf bw x y,?_⟩
    intro same
    have z := one_column ct cs fg fw (f x) (f y) same
    rwa [gf,gf] at z
  · intro w
    refine ⟨?_,pull cs ct gf bw w⟩
    intro hw
    have z := pull ct cs fg fw _ hw
    have eq : (w ∘ f) ∘ g = w := by funext x; simp [fg]
    rwa [eq] at z
#print axioms one_column
#print axioms pull
#print axioms intrinsic
end ECM
