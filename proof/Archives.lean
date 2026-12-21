/- Every Clue Matters. Archive convention from note.txt §1. -/
import Retrieval
namespace ECM
open Sheet33
abbrev Row := Pattern → Nat
abbrev Idx := Pattern × B × C
def indices : List Idx := (List.finRange 5).flatMap fun p =>
  bases.flatMap fun i => colors.map fun j => (p,i,j)
theorem all_idx (x : Idx) : x ∈ indices := by
  have h : ∀ p : Pattern, ∀ i : B, ∀ j : C, (p,i,j) ∈ indices := by decide
  exact h x.1 x.2.1 x.2.2

def perm (n : Nat) (j : C) : C :=
  match n with
  | 0 => j
  | 1 => 0-j
  | 2 => 1-j
  | 3 => j+1
  | 4 => j+2
  | _ => 2-j

def edge (r : Row) (x : Idx) : E :=
  let (p,i,j) := x
  let a : B := if p == 4 then 2 else 1
  let b : B := match p with | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 4
  let v := (i+a,perm (r p / 6) j)
  let u := (i+b,perm (r p % 6) j)
  if p == 0 then ((i,j),u,v) else ((i,j),v,u)

def archive (r : Row) := indices.map (edge r)
def row118 : Row := fun p => match p with | 0 => 18 | 4 => 0 | _ => 3
def row98 : Row := fun p => match p with | 0 => 9 | 1 => 0 | 2 => 19 | 3 => 27 | 4 => 9
def full := archive row118
def exceptional := archive row98
def core := (indices.filter (fun x => !(x.1 == 1 && x.2.2 == 2))).map (edge row98)

theorem mem_archive (r : Row) (e : E) :
    e ∈ archive r ↔ ∃ p i j, edge r (p,i,j) = e := by
  constructor
  · intro he
    obtain ⟨⟨p,i,j⟩,_,h⟩ := List.mem_map.mp he
    exact ⟨p,i,j,h⟩
  · rintro ⟨p,i,j,h⟩
    exact List.mem_map.mpr ⟨_,all_idx (p,i,j),h⟩

def simple (es : List E) := es.all (fun e => decide (records e).Nodup)
theorem simple_ok {es : List E} (h : simple es = true) : Valid es := by
  intro e he
  exact of_decide_eq_true (List.all_eq_true.mp h e he)

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
theorem ok118 : Valid full := simple_ok (by decide)
theorem ok98 : Valid exceptional := simple_ok (by decide)
theorem okCore : Valid core := simple_ok (by decide)

def toSheet (w : Paint) : Coloring := fun j i => w (i,j)
def toPaint (w : Coloring) : Paint := fun x => w x.2 x.1
theorem matches_bad (w : Paint) (p : Pattern) (i : B) (j : C) :
    solid w (edge row118 (p,i,j)) = bad (toSheet w) j i p := by
  match p with | 0 | 1 | 2 | 3 | 4 => rfl
theorem matches_pair (w : Paint) (p : Pattern) (i : B) (j : C) :
    repeated w (edge row118 (p,i,j)) = twoSame (toSheet w) j i p := by
  match p with | 0 | 1 | 2 | 3 | 4 => rfl

theorem full_cost (X : Nat) : Can full X ↔ 3 ≤ X := by
  apply cost3 full ok118
  intro w
  obtain ⟨j,i,p,h⟩ := forced (toSheet w)
  exact ⟨_, (mem_archive _ _).mpr ⟨p,i,j,rfl⟩, (matches_bad w p i j).trans h⟩

def dropAt (j : C) (i : B) (p : Pattern) :=
  (indices.filter (fun x => decide (x ≠ (p,i,j)))).map (edge row118)

theorem mem_drop (j : C) (i : B) (p : Pattern) (e : E) :
    e ∈ dropAt j i p ↔ ∃ v u q, remains j i p v u q ∧ edge row118 (q,u,v) = e := by
  constructor
  · intro h
    obtain ⟨⟨q,u,v⟩,hf,hx⟩ := List.mem_map.mp h
    have hn := of_decide_eq_true (List.mem_filter.mp hf).2
    exact ⟨v,u,q,fun ⟨a,b,c⟩ => hn (by rw [a,b,c]),hx⟩
  · rintro ⟨v,u,q,hr,rfl⟩
    refine List.mem_map.mpr ⟨(q,u,v), List.mem_filter.mpr ⟨all_idx _,decide_eq_true ?_⟩,rfl⟩
    intro h
    cases h
    exact hr ⟨rfl,rfl,rfl⟩

theorem deletion_cost (j : C) (i : B) (p : Pattern) (X : Nat) :
    Can (dropAt j i p) X ↔ 2 ≤ X := by
  have ok : Valid (dropAt j i p) := by
    intro e he
    obtain ⟨v,u,q,_,rfl⟩ := (mem_drop _ _ _ _).mp he
    exact ok118 _ ((mem_archive _ _).mpr ⟨q,u,v,rfl⟩)
  rw [search_iff _ ok]
  obtain ⟨⟨w,hw⟩,low⟩ := afterDeletion j i p
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨v,u,q,hr,h⟩ := low (toSheet f)
    exact Nat.le_trans (large f _ ((matches_pair f q u v).trans h))
      (hf _ ((mem_drop _ _ _ _).mpr ⟨v,u,q,hr,rfl⟩))
  · intro hx
    refine ⟨toPaint w,?_⟩
    intro e he
    obtain ⟨v,u,q,hr,rfl⟩ := (mem_drop _ _ _ _).mp he
    exact Nat.le_trans ((small _ _).mpr ((matches_bad (toPaint w) q u v).trans (hw v u q hr))) hx

#print axioms full_cost
#print axioms deletion_cost
end ECM
