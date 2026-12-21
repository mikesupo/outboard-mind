/- Every Clue Matters | Michael S. Moniz | S.A.I.L. private
   A labeled rule is a function on the 21 records. No global quotient. -/
import WinnerTest
namespace ECM
open Sheet33
set_option maxRecDepth 15000
set_option maxHeartbeats 2000000

theorem mem_candidates (w : Paint) : w ∈ candidates ↔ balanced w := by
  simp only [candidates,List.mem_flatMap,List.mem_singleton]
  constructor
  · rintro ⟨a,ha,b,hb,c,hc,d,hd,e,he,f,hf,g,hg,rfl⟩ i
    match i with
    | 0 => exact (perm_ok a).mpr ha
    | 1 => exact (perm_ok b).mpr hb
    | 2 => exact (perm_ok c).mpr hc
    | 3 => exact (perm_ok d).mpr hd
    | 4 => exact (perm_ok e).mpr he
    | 5 => exact (perm_ok f).mpr hf
    | 6 => exact (perm_ok g).mpr hg
  · intro h
    let a (i : B) : Col := fun j => w (i,j)
    have ha (i : B) := (perm_ok (a i)).mp (h i)
    refine ⟨_,ha 0,_,ha 1,_,ha 2,_,ha 3,_,ha 4,_,ha 5,_,ha 6,?_⟩
    funext ⟨i,j⟩
    match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl

private theorem option_nd : options.Nodup := by
  let f := fun a : Col => (a 0,a 1,a 2)
  have nd : (options.map f).Nodup := by decide +kernel
  exact (List.pairwise_map.mp nd).imp (fun h eq => h (congrArg f eq))

private theorem branch (i : B) (f : Col → List Paint)
    (fixed : ∀ a, ∀ w ∈ f a, (fun j => w (i,j)) = a)
    (nd : ∀ a, (f a).Nodup) : (options.flatMap f).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨fun a _ => nd a,?_⟩
  apply List.Pairwise.imp _ option_nd
  intro a b hab x hx y hy eq
  subst y
  exact hab ((fixed a x hx).symm.trans (fixed b x hy))

theorem all_labeled : candidates.length = 279936 ∧ candidates.Nodup ∧
    ∀ w, w ∈ candidates ↔ balanced w := by
  refine ⟨verify_winners.1,?_,mem_candidates⟩
  unfold candidates
  apply branch 0
  · simp only [List.mem_flatMap,List.mem_singleton]
    rintro _ _ ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩
    rfl
  intro a
  apply branch 1
  · simp only [List.mem_flatMap,List.mem_singleton]
    rintro _ _ ⟨_,_,_,_,_,_,_,_,_,_,rfl⟩
    rfl
  intro b
  apply branch 2
  · simp only [List.mem_flatMap,List.mem_singleton]
    rintro _ _ ⟨_,_,_,_,_,_,_,_,rfl⟩
    rfl
  intro c
  apply branch 3
  · simp only [List.mem_flatMap,List.mem_singleton]
    rintro _ _ ⟨_,_,_,_,_,_,rfl⟩
    rfl
  intro d
  apply branch 4
  · simp only [List.mem_flatMap,List.mem_singleton]
    rintro _ _ ⟨_,_,_,_,rfl⟩
    rfl
  intro e
  apply branch 5
  · simp only [List.mem_flatMap,List.mem_singleton]
    rintro _ _ ⟨_,_,rfl⟩
    rfl
  intro f
  apply branch 6
  · simp only [List.mem_flatMap,List.mem_singleton]
    rintro _ _ rfl
    rfl
  intro g
  simp

theorem winner_iff (w : Paint) : w ∈ winners ↔ balanced w ∧ count full w = 3 := by
  simp only [winners,List.mem_filter,mem_candidates,beq_iff_eq]
  exact ⟨fun h => ⟨h.1,(load_ok full w h.1).symm.trans h.2⟩,
    fun h => ⟨h.1,(load_ok full w h.1).trans h.2⟩⟩

theorem printed_hits :
    indices.filter (fun x => solid w118 (edge row118 x)) =
    [(1,3,0),(1,3,1),(1,3,2)] := by decide +kernel

theorem labeled_optima :
    winners.length = 210 ∧ winners.Nodup ∧
    (∀ w, w ∈ winners ↔ balanced w ∧ count full w = 3) ∧
    (∀ n, succeeds full n ↔ 3 ≤ n) ∧ w118 ∈ winners := by
  refine ⟨verify_winners.2.1,?_,winner_iff,balanced118,?_⟩
  · exact (List.pairwise_map.mp verify_winners.2.2).imp (fun h eq => h (congrArg paintKey eq))
  · exact (winner_iff _).mpr ⟨by unfold balanced distinct; decide,by decide⟩

#print axioms mem_candidates
#print axioms all_labeled
#print axioms winner_iff
#print axioms printed_hits
#print axioms labeled_optima
end ECM
