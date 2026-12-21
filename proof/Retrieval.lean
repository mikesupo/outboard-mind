/- Every Clue Matters. Michael S. Moniz, S.A.I.L. | 19 December 2026.
   Lean implementation by ChatGPT. Confirmed search on arbitrary lists of triples. -/
import AllCovers
import Sheet33
namespace ECM
open Sheet33 Outboard
abbrev V := B × C
abbrev E := V × V × V
abbrev Paint := V → C
def recOf (v : V) : Record := (v.1.val,v.2.val)
def records (e : E) := [recOf e.1, recOf e.2.1, recOf e.2.2]
def Valid (es : List E) := ∀ e ∈ es, (records e).Nodup
def solid (w : Paint) (e : E) := mono (w e.1) (w e.2.1) (w e.2.2)
def repeated (w : Paint) (e : E) := pairMatch (w e.1) (w e.2.1) (w e.2.2)
def fee (x y z : C) : Nat := if mono x y z then 3 else if pairMatch x y z then 2 else 1
def price (w : Paint) (e : E) := fee (w e.1) (w e.2.1) (w e.2.2)
def Extend (w : Paint) (r : Record) : Nat := (w (⟨r.1 % 7,Nat.mod_lt _ (by decide)⟩,⟨r.2 % 3,Nat.mod_lt _ (by decide)⟩)).val

theorem extend_val (w : Paint) (v : V) : Extend w (recOf v) = (w v).val := by
  have h : ∀ v : V, (⟨v.1.val % 7,Nat.mod_lt _ (by decide)⟩, ⟨v.2.val % 3,Nat.mod_lt _ (by decide)⟩) = v := by
    intro a
    exact Prod.ext (Fin.ext (Nat.mod_eq_of_lt a.1.isLt)) (Fin.ext (Nat.mod_eq_of_lt a.2.isLt))
  unfold Extend recOf
  exact congrArg (fun a => (w a).val) (h v)

private theorem bounds : ∀ a b c : C,
    (∀ j : C, load [a.val,b.val,c.val] id j.val ≤ fee a b c) ∧
    ¬ (∀ j : C, load [a.val,b.val,c.val] id j.val < fee a b c) := by decide

theorem tariff (w : Paint) (f : Record → Nat) (hf : ∀ v, f (recOf v) = (w v).val)
    (e : E) (X : Nat) :
    (∀ j < 3, load (records e) f j ≤ X) ↔ price w e ≤ X := by
  have eq (j : C) : load (records e) f j.val =
      load [(w e.1).val,(w e.2.1).val,(w e.2.2).val] id j.val := by
    simp only [records,load,List.filter_cons,hf,id_eq]
    split <;> split <;> split <;> rfl
  obtain ⟨h,hj⟩ := bounds (w e.1) (w e.2.1) (w e.2.2)
  constructor
  · intro g
    apply Nat.le_of_not_lt
    intro hlt
    apply hj
    intro j
    rw [← eq j]
    exact Nat.lt_of_le_of_lt (g _ j.isLt) hlt
  · intro g u hu
    exact (eq ⟨u,hu⟩).symm ▸ Nat.le_trans (h ⟨u,hu⟩) g

def Can (es : List E) (X : Nat) := Handoff (es.map records) 3 X

theorem search_iff (es : List E) (ok : Valid es) (X : Nat) :
    Can es X ↔ ∃ w : Paint, ∀ e ∈ es, price w e ≤ X := by
  have nd : ∀ xs ∈ es.map records, xs.Nodup := by
    intro xs hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    exact ok e he
  unfold Can
  rw [handoff_iff _ _ _ nd]
  constructor
  · rintro ⟨f,hf,h⟩
    let w : Paint := fun v => ⟨f (recOf v), hf _⟩
    exact ⟨w,fun e he => (tariff w f (fun _ => rfl) e X).mp (h _ (List.mem_map.mpr ⟨e,he,rfl⟩))⟩
  · rintro ⟨w,h⟩
    refine ⟨Extend w, fun _ => Fin.isLt _, ?_⟩
    intro xs hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    exact (tariff w _ (extend_val w) e X).mpr (h _ he)

theorem small (w : Paint) (e : E) : price w e ≤ 2 ↔ solid w e = false := by
  unfold price fee solid
  split <;> simp_all <;> split <;> decide

theorem large (w : Paint) (e : E) (h : repeated w e = true) : 2 ≤ price w e := by
  unfold repeated at h
  simp [price,fee,h]
  split <;> decide

theorem ceiling3 (es : List E) (ok : Valid es) (X : Nat) (hx : 3 ≤ X) : Can es X := by
  apply (search_iff es ok X).mpr
  refine ⟨fun _ => 0,fun _ _ => ?_⟩
  exact hx

theorem cost3 (es : List E) (ok : Valid es)
    (forced : ∀ w : Paint, ∃ e ∈ es, solid w e = true) (X : Nat) :
    Can es X ↔ 3 ≤ X := by
  refine ⟨fun h => ?_,ceiling3 es ok X⟩
  obtain ⟨w,hw⟩ := (search_iff es ok X).mp h
  obtain ⟨e,he,hs⟩ := forced w
  have g := hw e he
  unfold solid at hs
  simpa [price,fee,hs] using g

#print axioms search_iff
#print axioms cost3
end ECM
