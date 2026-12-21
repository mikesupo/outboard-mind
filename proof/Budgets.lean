/- Balanced deletion thresholds measured by actual removed clues.
   The rule can change after the deletion. UsingRule still requires confirmation. -/
import Normalized
namespace ECM
open Sheet33 Outboard

def succeeds (es : List E) (n : Nat) :=
  ∃ (del : E → Bool) (w : Paint), (es.filter del).length ≤ n ∧ balanced w ∧
    UsingRule ((es.filter (fun e => !(del e))).map records) 3 2 (Extend w)

private theorem subset_count (es : List E) (f g : E → Bool)
    (h : ∀ e ∈ es, f e = true → g e = true) :
    (es.filter f).length ≤ (es.filter g).length := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    have tail := ih (fun x hx => h x (by simp [hx]))
    have head := h e (by simp)
    cases hf : f e <;> cases hg : g e <;> simp [hf,hg] at head ⊢ <;> omega

theorem threshold (es : List E) (ok : Valid es) (n : Nat) :
    succeeds es n ↔ ∃ w, balanced w ∧ count es w ≤ n := by
  constructor
  · rintro ⟨d,w,hn,bal,_,h⟩
    refine ⟨w,bal,Nat.le_trans (subset_count es (solid w) d ?_) hn⟩
    intro e he hsolid
    cases hd : d e with
    | true => rfl
    | false =>
      have hs : e ∈ es.filter (fun a => !(d a)) := List.mem_filter.mpr ⟨he,by simp [hd]⟩
      have hi := h _ (List.mem_map.mpr ⟨e,hs,rfl⟩)
      have small' := (tariff w _ (extend_val w) e 2).mp (fun j hj =>
        (inspection_iff _ ((ok e he).filter _) 2).mp (hi j hj))
      exact False.elim (by rw [(small w e).mp small'] at hsolid; contradiction)
  · rintro ⟨w,bal,hn⟩
    refine ⟨solid w,w,hn,bal,fun _ => Fin.isLt _,?_⟩
    intro xs hxs j hj
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hxs
    obtain ⟨hin,hnon⟩ := List.mem_filter.mp he
    apply (inspection_iff _ ((ok e hin).filter _) 2).mpr
    exact (tariff w _ (extend_val w) e 2).mpr
      ((small _ _).mpr (by simpa using hnon)) j hj

theorem exact_budget (es : List E) (ok : Valid es) (k : Nat)
    (h : lower es k = true) (w : Paint) (hw : balanced w) (hc : count es w = k)
    (n : Nat) : succeeds es n ↔ k ≤ n := by
  rw [threshold es ok]
  constructor
  · rintro ⟨u,hu,hn⟩
    exact Nat.le_trans (exhaustive es k h u hu) hn
  · intro hn
    exact ⟨w,hw,hc ▸ hn⟩

def w118 := assign (perm 0) (perm 0) (perm 3) (perm 0) (perm 0) (perm 3) (perm 4)
def w98 := assign (perm 0) (perm 0) (perm 0) (perm 1) (perm 3) (perm 3) (perm 3)
def wc := assign (perm 0) (perm 0) (perm 0) (perm 2) (perm 2) (perm 2) (perm 4)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
theorem balanced118 (n : Nat) : succeeds full n ↔ 3 ≤ n :=
  exact_budget full ok118 3 bound118 w118 (by unfold balanced distinct; decide) (by decide) n
theorem balanced98 (n : Nat) : succeeds exceptional n ↔ 7 ≤ n :=
  exact_budget exceptional ok98 7 bound98 w98 (by unfold balanced distinct; decide) (by decide) n
theorem balancedCore (n : Nat) : succeeds core n ↔ 6 ≤ n :=
  exact_budget core okCore 6 boundCore wc (by unfold balanced distinct; decide) (by decide) n
#print axioms threshold
#print axioms balanced118
#print axioms balanced98
#print axioms balancedCore
end ECM
