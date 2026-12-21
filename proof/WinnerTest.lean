/- Count labeled optimum rules for row 118, with all six names for column zero.
   A repeated winner would fail the projected-key test. -/
import MinSound
namespace ECM
open Sheet33

def candidates : List Paint :=
  options.flatMap fun a => options.flatMap fun b => options.flatMap fun c =>
  options.flatMap fun d => options.flatMap fun e => options.flatMap fun f =>
  options.flatMap fun g => [assign a b c d e f g]

def winners : List Paint :=
  let t := cached full
  candidates.filter (fun w => loadSum t w == 3)

def paintKey (w : Paint) := bases.flatMap fun i => colors.map fun j => (w (i,j)).val

theorem verify_winners :
    candidates.length = 279936 ∧ winners.length = 210 ∧ (winners.map paintKey).Nodup := by
  native_decide
#print axioms verify_winners
end ECM
