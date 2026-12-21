/- Every Clue Matters | a sound rejection test for three-colorability.
   Only completed edges can prune a branch. No ordering heuristic is trusted. -/
import Archives
namespace ECM
open Sheet33
def order : List V :=
  [(0,0),(1,1),(4,0),(6,0),(2,0),(3,0),(4,1),(5,0),(1,0),(2,1),(0,2),
   (3,1),(5,1),(1,2),(6,1),(2,2),(0,1),(5,2),(3,2),(6,2),(4,2)]
theorem coversOrder (v : V) : v ∈ order := by
  have h : ∀ i : B, ∀ j : C, (i,j) ∈ order := by decide
  exact h _ _
def ready (v : V) (vs : List V) (e : E) : Bool :=
  (e.1 == v || e.2.1 == v || e.2.2 == v) &&
  !(vs.contains e.1 || vs.contains e.2.1 || vs.contains e.2.2)
def plan (es : List E) : List V → List (V × List E)
  | [] => []
  | v::vs => (v,es.filter (ready v vs)) :: plan es vs
def put (w : Paint) (v : V) (j : C) : Paint := fun a => if a == v then j else w a
def reject : List (V × List E) → Paint → Bool
  | [], _ => false
  | (v,tests)::tail, w => colors.all fun j =>
      let w' := put w v j
      tests.any (solid w') || reject tail w'

theorem sound (es : List E) (w : Paint) (vs : List V) (f : Paint)
    (agree : ∀ a, a ∉ vs → f a = w a) (h : reject (plan es vs) f = true) :
    ∃ e ∈ es, solid w e = true := by
  induction vs generalizing f with
  | nil => simp [plan,reject] at h
  | cons v vs ih =>
    have hc : ∀ j : C, j ∈ colors := by decide
    have next : ∀ a, a ∉ vs → put f v (w v) a = w a := by
      intro a ha
      by_cases av : a = v
      · subst a; simp [put]
      · simp [put,av,agree a (by simp [av,ha])]
    rw [plan,reject] at h
    have step := List.all_eq_true.mp h (w v) (hc _)
    rcases Bool.or_eq_true_iff.mp step with good | more
    · obtain ⟨e,he,hm⟩ := List.any_eq_true.mp good
      obtain ⟨inside,cond⟩ := List.mem_filter.mp he
      simp [ready] at cond
      refine ⟨e,inside,?_⟩
      unfold solid at hm ⊢
      rwa [next _ cond.2.1.1,next _ cond.2.1.2,next _ cond.2.2] at hm
    · exact ih _ next more

def checkForced (es : List E) := reject (plan es order) (fun _ => 0)
theorem forced_of_checked (es : List E) (h : checkForced es = true) (w : Paint) :
    ∃ e ∈ es, solid w e = true :=
  sound es w order (fun _ => 0) (fun a ha => False.elim (ha (coversOrder a))) h

theorem core_checked : checkForced core = true := by native_decide
theorem core_cost (X : Nat) : Can core X ↔ 3 ≤ X :=
  cost3 core okCore (forced_of_checked core core_checked) X
#print axioms sound
#print axioms core_cost
end ECM
