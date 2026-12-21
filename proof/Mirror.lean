/- Row 106 is the image of row 98 under (i,j) ↦ (−i,2−j).
   Use the transported list order. Membership is checked against the input codes. -/
import Structure
import Budgets
namespace ECM
open Sheet33
def mirror (v : V) : V := (0-v.1,2-v.2)
theorem twice (v : V) : mirror (mirror v) = v := by
  have h : ∀ i : B, ∀ j : C, mirror (mirror (i,j)) = (i,j) := by decide
  exact h _ _
def rev (e : E) : E :=
  let (a,b,c) := e
  if b.1 == a.1 + 2 && c.1 == a.1 + 4 then (mirror c,mirror b,mirror a)
  else (mirror b,mirror a,mirror c)
def row106 : Row := fun p => match p with | 0 => 9 | 1 => 27 | 2 => 19 | 3 => 0 | 4 => 9
def other := exceptional.map rev
def otherCore := core.map rev
def inputCore := (indices.filter (fun x => !(x.1 == 3 && x.2.2 == 0))).map (edge row106)
def sameSet (s t : List E) := s.all t.contains && t.all s.contains

theorem check106 :
    sameSet other (archive row106) = true ∧ sameSet otherCore inputCore = true ∧
    other.length = 105 ∧ otherCore.length = 98 ∧ (keys other).Nodup ∧
    (keys otherCore).Nodup ∧ simple other = true ∧
    exceptional.all (fun e => rev (rev e) == e) = true := by native_decide

theorem input_eq (s t : List E) (h : sameSet s t = true) (a : E) :
    a ∈ s ↔ a ∈ t := by
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
  constructor
  · intro ha; simpa using List.all_eq_true.mp h1 a ha
  · intro ha; simpa using List.all_eq_true.mp h2 a ha

theorem correspondence (a : E) :
    (a ∈ other ↔ a ∈ archive row106) ∧ (a ∈ otherCore ↔ a ∈ inputCore) :=
  ⟨input_eq _ _ check106.1 _,input_eq _ _ check106.2.1 _⟩

theorem inv (e : E) (h : e ∈ exceptional) : rev (rev e) = e :=
  eq_of_beq (List.all_eq_true.mp check106.2.2.2.2.2.2.2 e h)
theorem ok106 : Valid other := simple_ok check106.2.2.2.2.2.2.1
theorem back (s : List E) (hs : s ⊆ other) : s.map rev ⊆ exceptional := by
  intro e he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (hs ha)
  rw [inv _ hb]
  exact hb

theorem price_rev (w : Paint) (e : E) : price w (rev e) = price (w ∘ mirror) e := by
  have sym : ∀ a b c : C, fee c b a = fee a b c ∧ fee b a c = fee a b c := by decide
  rcases e with ⟨a,b,c⟩
  simp only [rev,price,Function.comp_apply]
  split
  · exact (sym _ _ _).1
  · exact (sym _ _ _).2

theorem transfer (s : List E) (hs : s ⊆ other) (X : Nat) :
    Can s X ↔ Can (s.map rev) X := by
  rw [search_iff _ (fun a ha => ok106 a (hs ha)),
      search_iff _ (fun a ha => ok98 a (back s hs ha))]
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨w ∘ mirror,?_⟩
    intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    have eq : (w ∘ mirror) ∘ mirror = w := by funext v; simp [twice]
    rw [price_rev,eq]
    exact hw a ha
  · rintro ⟨w,hw⟩
    exact ⟨w ∘ mirror,fun a ha => (price_rev w a) ▸ hw _ (List.mem_map.mpr ⟨a,ha,rfl⟩)⟩

theorem core106_iff (s : List E) (hs : s ⊆ other) :
    (∀ X, Can s X ↔ 3 ≤ X) ↔ otherCore ⊆ s := by
  simp only [transfer s hs,core_iff _ (back s hs)]
  constructor
  · intro h a ha
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    obtain ⟨x,hx,hxe⟩ := List.mem_map.mp (h he)
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (hs hx)
    rw [inv b hb] at hxe
    exact hxe ▸ hx
  · intro h e he
    exact List.mem_map.mpr ⟨rev e,h (List.mem_map.mpr ⟨e,he,rfl⟩),inv _ (core_sub he)⟩

theorem bal_rev (w : Paint) (h : balanced w) : balanced (w ∘ mirror) := by
  intro i
  have g := h (0-i)
  exact ⟨Ne.symm g.2.2,Ne.symm g.2.1,Ne.symm g.1⟩
theorem count_rev (s : List E) (w : Paint) : count (s.map rev) w = count s (w ∘ mirror) := by
  have eq : solid w ∘ rev = solid (w ∘ mirror) := by
    have sym : ∀ a b c : C, mono c b a = mono a b c ∧ mono b a c = mono a b c := by decide
    funext ⟨a,b,c⟩
    simp only [Function.comp_apply,rev,solid]
    split
    · exact (sym _ _ _).1
    · exact (sym _ _ _).2
  unfold count
  rw [List.filter_map,eq,List.length_map]
theorem bal_transfer (s : List E) (ok : Valid s) (ok' : Valid (s.map rev)) (n : Nat) :
    succeeds (s.map rev) n ↔ succeeds s n := by
  rw [threshold _ ok' _,threshold _ ok _]
  constructor
  · rintro ⟨w,hw,h⟩
    rw [count_rev] at h
    exact ⟨_,bal_rev w hw,h⟩
  · rintro ⟨w,hw,h⟩
    refine ⟨_,bal_rev w hw,?_⟩
    have eq : (w ∘ mirror) ∘ mirror = w := by funext v; simp [twice]
    rw [count_rev,eq]
    exact h
theorem sub106 : otherCore ⊆ other := by
  intro a ha
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
  exact List.mem_map.mpr ⟨e,core_sub he,rfl⟩
theorem balanced106 (n : Nat) : succeeds other n ↔ 7 ≤ n :=
  (bal_transfer _ ok98 ok106 n).trans (balanced98 n)
theorem balancedCore106 (n : Nat) : succeeds otherCore n ↔ 6 ≤ n :=
  (bal_transfer _ okCore (fun a ha => ok106 a (sub106 ha)) n).trans (balancedCore n)
#print axioms correspondence
#print axioms core106_iff
#print axioms balanced106
#print axioms balancedCore106
end ECM
