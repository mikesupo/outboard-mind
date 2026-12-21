/- Every Clue Matters | Michael S. Moniz | S.A.I.L. private
   All successful four-clue deletions on row 118. The four seeds use
   zero-based (pattern, starting column, sheet) coordinates. -/
import OptimalSets
namespace ECM
open Sheet33
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

def grow (s : List E) (e : E) := full.filter (fun x => s.contains x || x == e)
def extensions4 := goodSets.flatMap fun s =>
  (full.filter (fun e => !s.contains e)).map (grow s)

def seeds4 : List (List Idx) := [
  [(0,0,0),(1,0,2),(1,4,0),(3,6,0)],
  [(0,0,0),(1,2,0),(3,1,2),(3,4,0)],
  [(0,0,0),(3,1,2),(3,2,1),(4,0,0)],
  [(0,0,0),(1,0,2),(1,6,1),(4,5,0)]]

def shift4 (s : List Idx) (i : B) (j : C) :=
  let es := s.map (fun x => edge row118 (x.1,x.2.1+i,x.2.2+j))
  full.filter es.contains

def newSets4 := seeds4.flatMap fun s =>
  bases.flatMap fun i => colors.map (shift4 s i)
def successful4 := extensions4 ++ newSets4

def rules4 :=
  let t := cached full
  candidates.filter (fun w => loadSum t w == 4)

def exact4Test (ws : List Paint) : Bool :=
  ws.all (fun w => newSets4.contains (hits118 w)) &&
  newSets4.all (fun t => (atSet ws t).length == 6)

theorem four_table :
    extensions4.length = 2142 ∧ newSets4.length = 84 ∧
    successful4.length = 2226 ∧ successful4.Nodup ∧
    successful4.all (fun t => t.length == 4) = true ∧
    rules4.length = 504 ∧ exact4Test rules4 = true := by
  native_decide

#print axioms four_table
end ECM
