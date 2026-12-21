/- Every Clue Matters | S.A.I.L. private | Michael S. Moniz
   Precompute the number of triples in each transversal of the seven
   columns. For a balanced coloring the three classes are transversals. -/
import Reduction
namespace ECM
open Sheet33

def pick (c : Col) (j : C) : C :=
  if c 0 == j then 0 else if c 1 == j then 1 else 2
def sheet (w : Paint) (j : C) (i : B) : C := pick (fun t => w (i,t)) j
def meets (u : Word) (x : V) := u x.1 == x.2
def insideWord (u : Word) (e : E) :=
  meets u e.1 && meets u e.2.1 && meets u e.2.2
def score (s : List E) (u : Word) := (s.filter (insideWord u)).length

structure Three (α : Type) where
  x : α
  y : α
  z : α

def tab {α : Type} (f : C → α) : Three α := ⟨f 0,f 1,f 2⟩
def atC {α : Type} (t : Three α) (i : C) : α :=
  match i with | 0 => t.x | 1 => t.y | 2 => t.z
abbrev Cache := Three (Three (Three (Three (Three (Three (Three Nat))))))
def cached (s : List E) : Cache :=
  tab fun a => tab fun b => tab fun c => tab fun d =>
    tab fun e => tab fun f => tab fun g => score s (word a b c d e f g)
def lookup (t : Cache) (u : Word) :=
  atC (atC (atC (atC (atC (atC (atC t (u 0)) (u 1)) (u 2)) (u 3)) (u 4)) (u 5)) (u 6)
def loadSum (t : Cache) (w : Paint) :=
  lookup t (sheet w 0) + lookup t (sheet w 1) + lookup t (sheet w 2)
def guardMin (s : List E) (k : Nat) :=
  let t := cached s
  all_bal fun w => decide (k ≤ loadSum t w)

abbrev Claim := Code × Nat × List Nat
def chosen (z : List Nat) : Paint := fun v =>
  perm (z[v.1.val]?.getD 0) v.2
def canonical (z : List Nat) := z.length == 7 && z.all (· < 6)
def passes (r : Claim) :=
  let s := fromCode r.1
  let w := chosen r.2.2
  canonical r.2.2 && (decide (∀ i : B, w (i,0) ≠ w (i,1) ∧ w (i,0) ≠ w (i,2) ∧
    w (i,1) ≠ w (i,2))) && count s w == r.2.1 && guardMin s r.2.1

set_option maxRecDepth 30000
def claims : List Claim := [
  ((0,8,20,26,11),5,[0,0,4,1,5,1,5]),
  ((0,18,3,28,18),3,[0,0,3,0,3,0,4]),
  ((0,18,4,24,18),3,[0,0,4,0,4,3,3]),
  ((0,18,4,24,22),3,[0,3,0,4,0,4,3]),
  ((0,18,24,24,22),3,[0,0,4,0,4,4,3]),
  ((0,18,27,18,24),3,[0,0,3,4,4,3,4]),
  ((0,18,28,22,4),3,[0,0,0,3,0,3,4]),
  ((0,18,28,24,22),3,[0,0,4,0,4,4,3]),
  ((0,19,19,25,32),6,[0,0,2,1,1,5,4]),
  ((0,22,18,27,18),3,[0,0,3,0,3,0,3]),
  ((0,22,18,27,24),3,[0,0,3,0,3,0,3]),
  ((0,22,21,27,24),3,[0,0,4,0,4,0,4]),
  ((1,13,35,22,2),6,[0,0,2,0,2,5,4]),
  ((1,15,21,34,29),6,[0,0,5,0,4,0,4]),
  ((1,18,4,24,24),3,[0,2,0,4,3,4,3]),
  ((1,18,24,4,15),5,[0,0,4,0,4,0,3]),
  ((1,18,24,13,15),4,[0,3,1,3,4,0,5]),
  ((1,18,29,16,21),5,[0,0,3,0,4,2,4]),
  ((1,19,25,12,25),4,[0,0,2,2,5,2,4]),
  ((1,20,16,24,24),6,[0,0,0,0,5,0,5]),
  ((1,20,17,24,18),5,[0,0,3,3,1,4,2]),
  ((1,20,28,26,17),4,[0,0,5,3,5,1,4]),
  ((1,21,13,29,24),5,[0,0,2,0,5,2,4]),
  ((1,22,28,12,25),4,[0,0,5,0,5,0,5]),
  ((3,0,18,27,21),6,[0,0,0,3,0,3,4]),
  ((3,0,21,27,21),6,[0,0,0,3,0,4,3]),
  ((3,0,21,27,22),3,[0,0,0,3,3,3,4]),
  ((3,0,24,22,27),3,[0,3,0,4,0,4,3]),
  ((3,0,27,27,28),3,[0,0,4,3,0,4,3]),
  ((3,0,28,22,27),3,[0,3,0,4,0,4,3]),
  ((3,0,28,24,27),3,[0,0,0,4,3,0,3]),
  ((3,24,27,0,4),3,[0,0,0,3,0,4,3]),
  ((3,27,27,0,27),3,[0,0,3,0,3,0,3]),
  ((3,28,22,0,18),3,[0,0,0,3,3,4,4]),
  ((8,0,27,27,10),4,[0,0,5,3,0,5,3]),
  ((8,15,8,35,9),4,[0,0,2,4,0,5,2]),
  ((8,27,13,0,8),7,[0,0,0,1,5,3,3]),
  ((9,0,19,27,9),7,[0,0,0,1,3,3,3]),
  ((18,0,27,21,22),3,[0,0,0,0,3,3,3])]

theorem checked_minima :
    claims.map Prod.fst = reps ∧ claims.all passes = true := by native_decide
#print axioms checked_minima
end ECM
