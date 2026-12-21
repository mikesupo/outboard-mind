/- Every Clue Matters | S.A.I.L. private | Michael S. Moniz
   Distinguishing the representatives by the sum of entrywise cubes of Q²,
   where Q is the matrix of clue intersection sizes. -/
import Reduction
namespace ECM
open Sheet33

def overlap (e d : E) : Nat := ((verts e).filter (has d)).length
def common (s : List E) (e d : E) : Nat :=
  (s.map fun h => overlap e h * overlap d h).sum
def signatureValue (s : List E) : Nat :=
  (s.map fun e => (s.map fun d => (common s e d)^3).sum).sum

-- Tabulate the rows once. This avoids recomputing intersections in the inner loop.
def dot : List Nat → List Nat → Nat
  | a::as', b::bs => a*b + dot as' bs
  | _, _ => 0
def fastValue (s : List E) : Nat :=
  let rows := s.map fun e => s.map (overlap e)
  (rows.map fun a => (rows.map fun b => (dot a b)^3).sum).sum

private theorem dot_map (s : List E) (e d : E) :
    dot (s.map (overlap e)) (s.map (overlap d)) = common s e d := by
  induction s with
  | nil => rfl
  | cons h t ih => simp only [List.map_cons,dot,ih,common,List.sum_cons]

theorem fast_correct (s : List E) : fastValue s = signatureValue s := by
  simp only [fastValue,signatureValue,List.map_map,Function.comp_def,dot_map]

private theorem sum_perm {a b : List Nat} (p : a.Perm b) : a.sum = b.sum := by
  induction p with
  | nil => rfl
  | cons _ _ h => simp only [List.sum_cons,h]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ h k => exact h.trans k

private theorem sum_move {s t : List E} {F : E → E} (p : (s.map F).Perm t)
    {u v : E → Nat} (h : ∀ x ∈ s, u x = v (F x)) : (s.map u).sum = (t.map v).sum := by
  have a := sum_perm (p.map v)
  rw [List.map_map] at a
  exact (congrArg List.sum (List.map_congr_left (g := v ∘ F) h)).trans a

private theorem overlap_move {e d a b : E} {f g : V → V}
    (gf : ∀ x, g (f x) = x) (p : ((verts e).map f).Perm (verts a))
    (q : ((verts d).map f).Perm (verts b)) : overlap e d = overlap a b := by
  have point (x : V) : has b (f x) = has d x := by
    apply Bool.eq_iff_iff.mpr
    rw [has_iff,has_iff,←q.mem_iff,List.mem_map]
    constructor
    · rintro ⟨y,hy,h⟩
      have eq : y = x := by simpa only [gf] using congrArg g h
      exact eq ▸ hy
    · exact fun h => ⟨x,h,rfl⟩
  have aux (l : List V) : ((l.map f).filter (has b)).length = (l.filter (has d)).length := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons,List.filter_cons,point]
      split <;> simp only [List.length_cons,ih]
  exact (aux (verts e)).symm.trans (p.filter (has b)).length_eq

private theorem align {s t : List E} (valid : Valid s) (ns : (keys s).Nodup)
    (len : s.length = t.length) {f g : V → V} (gf : ∀ x, g (f x) = x)
    (fw : Carries s t f) :
    ∃ F : E → E, (s.map F).Perm t ∧ ∀ e ∈ s, ((verts e).map f).Perm (verts (F e)) := by
  classical
  have choice (e : E) : ∃ d : E, e ∈ s → d ∈ t ∧ ((verts e).map f).Perm (verts d) := by
    by_cases h : e ∈ s
    · obtain ⟨d,hd,hp⟩ := image valid gf fw e h
      exact ⟨d,fun _ => ⟨hd,hp⟩⟩
    · exact ⟨e,fun he => (h he).elim⟩
  let F (e : E) := Classical.choose (choice e)
  have spec (e : E) (he : e ∈ s) : F e ∈ t ∧ ((verts e).map f).Perm (verts (F e)) :=
    Classical.choose_spec (choice e) he
  refine ⟨F,equalSize _ _ ?_ ?_ (by rw [List.length_map,len]),fun e he => (spec e he).2⟩
  · have nd : (s.map key).Nodup := ns
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (List.pairwise_map.mp nd)
    intro e d he hd ne eq
    have a := (spec e he).2
    rw [eq] at a
    have b := (a.trans (spec d hd).2.symm).map g
    have h : g ∘ f = id := funext gf
    rw [List.map_map,List.map_map,h,List.map_id,List.map_id] at b
    exact ne (key_eq b)
  · intro y hy
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hy
    exact (spec e he).1

theorem signature_invariant {s t : List E} (valid : Valid s) (ns : (keys s).Nodup)
    (len : s.length = t.length) (iso : Isomorphic s t) :
    signatureValue s = signatureValue t := by
  obtain ⟨f,g,gf,_,fw,_⟩ := iso
  obtain ⟨F,p,h⟩ := align valid ns len gf fw
  unfold signatureValue
  apply sum_move p
  intro e he
  apply sum_move p
  intro d hd
  apply congrArg (fun n : Nat => n^3)
  unfold common
  apply sum_move p
  intro x hx
  rw [overlap_move gf (h e he) (h x hx),overlap_move gf (h d hd) (h x hx)]

def fingerprint (a : Code) := fastValue (fromCode a)

theorem fingerprints_differ : (reps.map fingerprint).Nodup := by native_decide

private theorem injective_on {α : Type} {fn : α → Nat} {l : List α} (nd : (l.map fn).Nodup)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) (eq : fn a = fn b) :
    a = b := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil ha)
  | cons x xs ih =>
    obtain ⟨hx,rest⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with rfl | ta
    · rcases List.mem_cons.mp hb with rfl | tb
      · rfl
      · exact False.elim (hx (List.mem_map.mpr ⟨b,tb,eq.symm⟩))
    · rcases List.mem_cons.mp hb with rfl | tb
      · exact False.elim (hx (List.mem_map.mpr ⟨a,ta,eq⟩))
      · exact ih rest ta tb

theorem separate_reps {a b : Code} (ha : a ∈ reps) (hb : b ∈ reps)
    (iso : Isomorphic (fromCode a) (fromCode b)) : a = b := by
  have sa := all_shapes a (representatives.2.2.1 ha)
  have sb := all_shapes b (representatives.2.2.1 hb)
  apply injective_on fingerprints_differ ha hb
  unfold fingerprint
  rw [fast_correct,fast_correct]
  exact signature_invariant sa.1 sa.2.1.2.1 (sa.2.1.1.trans sb.2.1.1.symm) iso

-- A complete list of pairwise nonisomorphic representatives for the given table.
theorem exactly_39 :
    reps.length = 39 ∧ reps.Nodup ∧ reps ⊆ listed ∧
    (∀ a ∈ listed, ∃ b ∈ reps, Isomorphic (fromCode a) (fromCode b)) ∧
    (∀ a ∈ reps, ∀ b ∈ reps, Isomorphic (fromCode a) (fromCode b) → a = b) :=
  ⟨representatives.1,representatives.2.1,representatives.2.2.1,
    representatives.2.2.2,fun _ ha _ hb => separate_reps ha hb⟩

#print axioms fast_correct
#print axioms signature_invariant
#print axioms fingerprints_differ
#print axioms separate_reps
#print axioms exactly_39
end ECM
