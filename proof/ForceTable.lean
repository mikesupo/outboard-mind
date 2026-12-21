/- Every Clue Matters | Michael S. Moniz | S.A.I.L. private
   One bit per vertex in each of the three color classes. -/
import Reduction
namespace ECM
open Sheet33

def vnum (x : V) := 3*x.1.val+x.2.val
def flag (x : V) := 1 <<< vnum x
def mask (e : E) := flag e.1 ||| flag e.2.1 ||| flag e.2.2
def tasks (s : List E) (vs : List V) :=
  (plan s vs).map fun p => (flag p.1,p.2.map mask)

def clash (l : List Nat) (a : Nat) : Bool :=
  l.any fun t => (t &&& a) == t

def blocked : List (Nat × List Nat) → Nat → Nat → Nat → Bool
  | [], _, _, _ => false
  | (v,l)::xs, a, b, c =>
    (clash l (a ||| v) || blocked xs (a ||| v) b c) &&
    (clash l (b ||| v) || blocked xs a (b ||| v) c) &&
    (clash l (c ||| v) || blocked xs a b (c ||| v))

def locked (s : List E) : Bool :=
  let ts := tasks s (order.drop 2)
  let a := flag (0,0)
  let b := flag (1,1)
  blocked ts (a ||| b) 0 0 && blocked ts a b 0

theorem table_forced : reps.all (fun a => locked (fromCode a)) = true := by native_decide
#print axioms table_forced
end ECM
