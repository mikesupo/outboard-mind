/- Every Clue Matters | S.A.I.L. private v0.9 | Michael S. Moniz
   Claude identified the missing implication in Review 02 §4.8.
   Lean implementation by ChatGPT. No new compiled decisions. -/
import Intrinsic
namespace ECM
open Sheet33 Outboard

theorem equalSize {α : Type} [DecidableEq α] (a b : List α)
    (nd : a.Nodup) (sub : a ⊆ b) (len : a.length = b.length) : a.Perm b := by
  induction a generalizing b with
  | nil => have e : b = [] := List.length_eq_zero_iff.mp len.symm
           subst b; exact .nil
  | cons x xs ih =>
    have hx := sub (List.mem_cons_self ..)
    obtain ⟨nx,ndx⟩ := List.nodup_cons.mp nd
    have s : xs ⊆ b.erase x := by
      intro y hy
      have ne : y ≠ x := by rintro rfl; exact nx hy
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem x hy))
    have n : xs.length = (b.erase x).length := by
      rw [List.length_erase_of_mem hx,←len]; simp
    exact (List.Perm.cons x (ih _ ndx s n)).trans (List.perm_cons_erase hx).symm

def verts (e : E) := [e.1,e.2.1,e.2.2]
theorem has_iff (e : E) (x : V) : has e x = true ↔ x ∈ verts e := by
  simp [has,verts,or_assoc]
private theorem nd_vertices {e : E} (nd : (records e).Nodup) : (verts e).Nodup := by
  have h : ((verts e).map recOf).Nodup := nd
  exact (List.pairwise_map.mp h).imp (fun g eq => g (congrArg recOf eq))

private def leCode (a b : Record) : Bool := decide (3*a.1+a.2 ≤ 3*b.1+b.2)
def key (e : E) := (records e).mergeSort leCode
theorem key_eq {e d : E} (p : (verts e).Perm (verts d)) : key e = key d := by
  have h : (records e).Perm (records d) := p.map recOf
  have tr : ∀ a b c, leCode a b = true → leCode b c = true → leCode a c = true := by
    simp only [leCode,decide_eq_true_eq]; intros; omega
  have tot : ∀ a b, (leCode a b || leCode b a) = true := by
    simp only [leCode,Bool.or_eq_true,decide_eq_true_eq]; intros; omega
  have small (x : E) (u : Record) (hu : u ∈ key x) : u.2 < 3 := by
    have hx : u ∈ (verts x).map recOf :=
      (List.mergeSort_perm (records x) leCode).mem_iff.mp hu
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
    exact v.2.isLt
  apply List.Perm.eq_of_sorted _ (List.sorted_mergeSort tr tot (records e))
    (List.sorted_mergeSort tr tot (records d))
    (((List.mergeSort_perm _ _).trans h).trans (List.mergeSort_perm _ _).symm)
  intro a b ha hb hab hba
  have sa := small e a ha
  have sb := small d b hb
  simp only [leCode,decide_eq_true_eq] at hab hba
  exact Prod.ext (by omega) (by omega)

theorem image {s t : List E} (ok : Valid s) {f g : V → V}
    (gf : ∀ x, g (f x) = x) (fw : Carries s t f) (e : E) (he : e ∈ s) :
    ∃ d ∈ t, ((verts e).map f).Perm (verts d) := by
  obtain ⟨d,hd,hh⟩ := fw e he
  refine ⟨d,hd,equalSize _ _ ?_ ?_ rfl⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (nd_vertices (ok e he))
    intro a b ne eq
    exact ne (by simpa only [gf] using congrArg g eq)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact (has_iff _ _).mp (hh _ ((has_iff _ _).mpr hx))

private theorem constant_iff (w : Paint) (e : E) :
    solid w e = true ↔ ∃ j, ∀ x ∈ verts e, w x = j := by
  simp only [solid,mono,Bool.and_eq_true,beq_iff_eq,verts,List.mem_cons,
    List.not_mem_nil,or_false]
  constructor
  · rintro ⟨h,k⟩
    refine ⟨w e.1,?_⟩
    rintro x (rfl|rfl|rfl)
    · rfl
    · exact h.symm
    · exact k.symm
  · rintro ⟨j,h⟩
    exact ⟨(h _ (Or.inl rfl)).trans (h _ (Or.inr (Or.inl rfl))).symm,
      (h _ (Or.inl rfl)).trans (h _ (Or.inr (Or.inr rfl))).symm⟩

private theorem shorter {α : Type} [DecidableEq α] (a b : List α)
    (nd : a.Nodup) (sub : a ⊆ b) : a.length ≤ b.length := by
  induction a generalizing b with
  | nil => simp
  | cons x xs ih =>
    have hx := sub (List.mem_cons_self ..)
    obtain ⟨nx,ndx⟩ := List.nodup_cons.mp nd
    have s : xs ⊆ b.erase x := by
      intro y hy
      have ne : y ≠ x := by rintro rfl; exact nx hy
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem x hy))
    have step := ih _ ndx s
    have len := (List.perm_cons_erase hx).length_eq
    simp only [List.length_cons] at len ⊢
    omega

private def backKey (g : V → V) (d : E) := key (g d.1,g d.2.1,g d.2.2)

-- Each solid source clue contributes a distinct key among the images.
private theorem one_way {s t : List E} (ok : Valid s) (uniq : (keys s).Nodup)
    (f g : V → V) (gf : ∀ x, g (f x) = x) (fw : Carries s t f) (w : Paint) :
    count s (w ∘ f) ≤ count t w := by
  have nodup : (s.map key).Nodup := uniq
  have nd : ((s.filter (solid (w ∘ f))).map key).Nodup :=
    List.pairwise_map.mpr ((List.pairwise_map.mp nodup).filter _)
  have sub : ((s.filter (solid (w ∘ f))).map key) ⊆
      ((t.filter (solid w)).map (backKey g)) := by
    intro a ha
    obtain ⟨e,hf,rfl⟩ := List.mem_map.mp ha
    obtain ⟨he,sol⟩ := List.mem_filter.mp hf
    obtain ⟨d,hd,p⟩ := image ok gf fw e he
    obtain ⟨j,hj⟩ := (constant_iff _ _).mp sol
    have sd : solid w d = true := by
      apply (constant_iff _ _).mpr
      refine ⟨j,?_⟩
      intro y hy
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (p.mem_iff.mpr hy)
      exact hj x hx
    refine List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨hd,sd⟩,?_⟩
    unfold backKey
    apply key_eq
    have h := (p.map g).symm
    have idgf : g ∘ f = id := funext gf
    rw [List.map_map,idgf,List.map_id] at h
    exact h
  simpa only [List.length_map,count] using shorter _ _ nd sub

theorem solid_count_iso {s t : List E} (os : Valid s) (ot : Valid t)
    (ns : (keys s).Nodup) (nt : (keys t).Nodup)
    (f g : V → V) (gf : ∀ x, g (f x) = x) (fg : ∀ y, f (g y) = y)
    (fw : Carries s t f) (bw : Carries t s g) (w : Paint) :
    count s (w ∘ f) = count t w := by
  apply Nat.le_antisymm (one_way os ns f g gf fw w)
  have z := one_way ot nt g f fg bw (w ∘ f)
  have h : (w ∘ f) ∘ g = w := by funext x; simp [fg]
  rwa [h] at z

theorem budget_iso {s t : List E} (os : Valid s) (ot : Valid t)
    (ns : (keys s).Nodup) (nt : (keys t).Nodup) (cs : columns s) (ct : columns t)
    (f g : V → V) (gf : ∀ x, g (f x) = x) (fg : ∀ y, f (g y) = y)
    (fw : Carries s t f) (bw : Carries t s g) (n : Nat) :
    succeeds s n ↔ succeeds t n := by
  rw [threshold s os,threshold t ot]
  constructor
  · rintro ⟨w,bal,h⟩
    refine ⟨w ∘ g,pull ct cs fg fw w bal,?_⟩
    rw [solid_count_iso ot os nt ns g f fg gf bw fw]
    exact h
  · rintro ⟨w,bal,h⟩
    refine ⟨w ∘ f,pull cs ct gf bw w bal,?_⟩
    rw [solid_count_iso os ot ns nt f g gf fg fw bw]
    exact h

theorem listed_budget_iso {a b : Code} (ha : a ∈ listed) (hb : b ∈ listed)
    (f g : V → V) (gf : ∀ x, g (f x) = x) (fg : ∀ y, f (g y) = y)
    (fw : Carries (archive (asRow a)) (archive (asRow b)) f)
    (bw : Carries (archive (asRow b)) (archive (asRow a)) g) (n : Nat) :
    succeeds (archive (asRow a)) n ↔ succeeds (archive (asRow b)) n := by
  obtain ⟨os,hs,cs,_⟩ := all_shapes a ha
  obtain ⟨ot,ht,ct,_⟩ := all_shapes b hb
  exact budget_iso os ot hs.2.1 ht.2.1 cs ct f g gf fg fw bw n

#print axioms solid_count_iso
#print axioms budget_iso
#print axioms listed_budget_iso
end ECM
