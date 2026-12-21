/- Structural checks in the indexed archive. Clues are compared as sets via
   sorted keys. An unordered base triple is represented by i < j < k. -/
import UniqueCore
namespace ECM
open Sheet33
def has (e : E) (x : V) := x == e.1 || x == e.2.1 || x == e.2.2
def together (es : List E) (x y : V) :=
  es.any fun e => has e x && has e y
def columns (es : List E) := ∀ (i : B) (j : C) (a : B) (b : C),
  (i,j) ≠ (a,b) → (together es (i,j) (a,b) = true ↔ i ≠ a)
def linked (es : List E) := ∀ x y : V,
  ∃ z : V, together es x z = true ∧ together es z y = true
theorem link_of_columns {es : List E} (hc : columns es) : linked es := by
  rintro ⟨i,j⟩ ⟨a,b⟩
  have choices : ∀ i a : B, (i ≠ 0 ∧ a ≠ 0) ∨ (i ≠ 1 ∧ a ≠ 1) ∨ (i ≠ 2 ∧ a ≠ 2) := by decide
  have via (t : B) (h : i ≠ t ∧ a ≠ t) :
      together es (i,j) (t,0) = true ∧ together es (t,0) (a,b) = true :=
    ⟨(hc i j t 0 (fun e => h.1 (congrArg Prod.fst e))).mpr h.1,
     (hc t 0 a b (fun e => h.2 (congrArg Prod.fst e.symm))).mpr (Ne.symm h.2)⟩
  rcases choices i a with h|h|h
  · exact ⟨_,via 0 h⟩
  · exact ⟨_,via 1 h⟩
  · exact ⟨_,via 2 h⟩

def overBase (es : List E) (i j k : B) :=
  es.filter (fun e => let bs := [e.1.1,e.2.1.1,e.2.2.1]; bs.contains i && bs.contains j && bs.contains k)
def sheetsOnce (es : List E) (i : B) :=
  ∀ j : C, (es.filter (fun e => has e (i,j))).length = 1
def threeCover (es : List E) := es.length = 105 ∧ (keys es).Nodup ∧
  ∀ i j k : B, i < j → j < k →
    let block := overBase es i j k
    block.length = 3 ∧ sheetsOnce block i ∧ sheetsOnce block j ∧ sheetsOnce block k

theorem structure118 : threeCover full ∧ columns full := by
  unfold threeCover columns sheetsOnce
  native_decide
theorem structure98 : threeCover exceptional ∧ columns exceptional := by
  unfold threeCover columns sheetsOnce
  native_decide
theorem core_columns : columns core := by unfold columns; native_decide
theorem connected : linked full ∧ linked exceptional ∧ linked core :=
  ⟨link_of_columns structure118.2,link_of_columns structure98.2,link_of_columns core_columns⟩

theorem pair_bound (es : List E) (w : Paint) (x y : V) (ne : x ≠ y)
    (h : together es x y = true) (same : w x = w y) :
    ∃ e ∈ es, 2 ≤ price w e := by
  obtain ⟨e,he,hp⟩ := List.any_eq_true.mp h
  refine ⟨e,he,large w e ?_⟩
  simp only [Bool.and_eq_true,has,Bool.or_eq_true,beq_iff_eq] at hp
  simp only [repeated,pairMatch,Bool.or_eq_true,beq_iff_eq]
  rcases hp with ⟨((rfl|rfl)|rfl),((rfl|rfl)|rfl)⟩ <;>
    first | exact False.elim (ne rfl) | exact Or.inl (Or.inl same) |
      exact Or.inl (Or.inr same) | exact Or.inr same |
      exact Or.inl (Or.inl same.symm) | exact Or.inl (Or.inr same.symm) | exact Or.inr same.symm

def clique (es : List E) := together es (0,0) (1,0) && together es (0,0) (2,0) &&
  together es (0,0) (3,0) && together es (1,0) (2,0) && together es (1,0) (3,0) &&
  together es (2,0) (3,0)
def withoutEdge (es : List E) (e : E) := es.filter (fun a => !(a == e))
theorem robust : core.all (fun e => clique (withoutEdge core e)) = true := by native_decide

theorem cost_two_after (s : List E) (sub : s ⊆ exceptional) (inc : core ⊆ s)
    (e : E) (he : e ∈ core) (X : Nat) : Can (withoutEdge s e) X ↔ 2 ≤ X := by
  have ins : withoutEdge s e ⊆ exceptional := fun _ h => sub (List.mem_filter.mp h).1
  have ok : Valid (withoutEdge s e) := fun a ha => ok98 a (ins ha)
  have keep : withoutEdge core e ⊆ withoutEdge s e := by
    intro a ha
    obtain ⟨h1,h2⟩ := List.mem_filter.mp ha
    exact List.mem_filter.mpr ⟨inc h1,h2⟩
  constructor
  · intro hx
    obtain ⟨w,hw⟩ := (search_iff _ ok _).mp hx
    have pairs := List.all_eq_true.mp robust e he
    simp only [clique,Bool.and_eq_true] at pairs
    obtain ⟨⟨⟨⟨⟨p01,p02⟩,p03⟩,p12⟩,p13⟩,p23⟩ := pairs
    have use {x y : V} (p : together (withoutEdge core e) x y = true) (h : w x = w y)
        (d : x ≠ y) : 2 ≤ X := by
      obtain ⟨a,ha,hb⟩ := pair_bound _ w x y d p h
      exact Nat.le_trans hb (hw _ (keep ha))
    have pigeon : ∀ a b c d : C, a=b ∨ a=c ∨ a=d ∨ b=c ∨ b=d ∨ c=d := by decide
    rcases pigeon (w (0,0)) (w (1,0)) (w (2,0)) (w (3,0)) with h|h|h|h|h|h
    · exact use p01 h (by decide)
    · exact use p02 h (by decide)
    · exact use p03 h (by decide)
    · exact use p12 h (by decide)
    · exact use p13 h (by decide)
    · exact use p23 h (by decide)
  · intro hx
    have h := missing ins e he (by simp [withoutEdge])
    obtain ⟨w,hw⟩ := (search_iff _ ok _).mp h
    exact (search_iff _ ok _).mpr ⟨w,fun a ha => Nat.le_trans (hw a ha) hx⟩
#print axioms structure118
#print axioms structure98
#print axioms connected
#print axioms cost_two_after
end ECM
