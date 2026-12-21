/- Soundness of bit-mask rejection. No assumption that a schedule is optimal,
   or even complete, is needed to turn successful rejection into a proof. -/
import ForceTable
namespace ECM
open Sheet33

def Forced (s : List E) := ∀ w : Paint, ∃ e ∈ s, solid w e = true
private def agrees (w : Paint) (a : Nat) (j : C) :=
  ∀ x : V, a.testBit (vnum x) = true → w x = j

private theorem empty_agrees (w : Paint) (j : C) : agrees w 0 j := by
  intro x h
  simp at h

private theorem push {w : Paint} {a : Nat} {j : C} {v : V}
    (h : agrees w a j) (hv : w v = j) : agrees w (a ||| flag v) j := by
  intro x hx
  rw [Nat.testBit_or,flag,Nat.one_shiftLeft,Nat.testBit_two_pow] at hx
  rcases Bool.or_eq_true_iff.mp hx with prev | eq
  · exact h _ prev
  · have n := of_decide_eq_true eq
    unfold vnum at n
    have e : v = x := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    exact e ▸ hv

private theorem failure {s : List E} {v : V} {vs : List V} {w : Paint} {a : Nat} {j : C}
    (ok : agrees w a j) (bad : clash ((s.filter (ready v vs)).map mask) a = true) :
    ∃ e ∈ s, solid w e = true := by
  obtain ⟨m,hm,hit⟩ := List.any_eq_true.mp bad
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
  refine ⟨e,(List.mem_filter.mp he).1,?_⟩
  have got (x : V) (hx : (mask e).testBit (vnum x) = true) : w x = j := by
    have eq := congrArg (fun m : Nat => m.testBit (vnum x)) (eq_of_beq hit)
    simp only [Nat.testBit_and,hx,Bool.true_and] at eq
    exact ok x eq
  have p : w e.1 = j := got _ (by simp [mask,flag,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow])
  have q : w e.2.1 = j := got _ (by simp [mask,flag,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow])
  have r : w e.2.2 = j := got _ (by simp [mask,flag,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow])
  simp [solid,mono,p,q,r]

theorem blocked_sound (s : List E) (w : Paint) (vs : List V) (a b c : Nat)
    (ha : agrees w a 0) (hb : agrees w b 1) (hc : agrees w c 2)
    (h : blocked (tasks s vs) a b c = true) : ∃ e ∈ s, solid w e = true := by
  induction vs generalizing a b c with
  | nil => simp [tasks,plan,blocked] at h
  | cons v vs ih =>
    simp only [tasks,plan,List.map_cons,blocked,Bool.and_eq_true] at h
    match hv : w v with
    | 0 =>
      have next := push ha hv
      rcases Bool.or_eq_true_iff.mp h.1.1 with hit|more
      · exact failure next hit
      · exact ih _ _ _ next hb hc more
    | 1 =>
      have next := push hb hv
      rcases Bool.or_eq_true_iff.mp h.1.2 with hit|more
      · exact failure next hit
      · exact ih _ _ _ ha next hc more
    | 2 =>
      have next := push hc hv
      rcases Bool.or_eq_true_iff.mp h.2 with hit|more
      · exact failure next hit
      · exact ih _ _ _ ha hb next more

theorem locked_sound (s : List E) (h : locked s = true) : Forced s := by
  intro w
  have norm : ∀ a b : C, options.any (fun f =>
      f a == 0 && (f b == 0 || f b == 1) &&
      decide (∀ i j : C, f i = f j → i = j)) = true := by decide
  obtain ⟨f,_,hp⟩ := List.any_eq_true.mp (norm (w (0,0)) (w (1,1)))
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at hp
  obtain ⟨⟨h0,h1⟩,inj⟩ := hp
  let u := f ∘ w
  have ha : agrees u (flag (0,0)) 0 := by
    simpa using push (empty_agrees u 0) (v := (0,0)) h0
  have ans : ∃ e ∈ s, solid u e = true := by
    rcases h1 with same|diff
    · exact blocked_sound s u (order.drop 2) _ _ _ (push ha (v := (1,1)) same)
        (empty_agrees u 1) (empty_agrees u 2) (Bool.and_eq_true_iff.mp h).1
    · have hb : agrees u (flag (1,1)) 1 := by
        simpa using push (empty_agrees u 1) (v := (1,1)) diff
      exact blocked_sound s u (order.drop 2) _ _ _ ha hb (empty_agrees u 2)
        (Bool.and_eq_true_iff.mp h).2
  obtain ⟨e,he,hh⟩ := ans
  refine ⟨e,he,?_⟩
  simp only [solid,mono,Bool.and_eq_true,beq_iff_eq,u,Function.comp_apply] at hh ⊢
  exact ⟨inj _ _ hh.1,inj _ _ hh.2⟩

theorem listed_forced (a : Code) (ha : a ∈ listed) : Forced (fromCode a) := by
  obtain ⟨b,hb,f,g,gf,fg,fw,bw⟩ := representatives.2.2.2 a ha
  have force := locked_sound (fromCode b) (List.all_eq_true.mp table_forced b hb)
  intro w
  obtain ⟨e,he,hs⟩ := force (w ∘ g)
  have sa := all_shapes a ha
  have sb := all_shapes b (representatives.2.2.1 hb)
  have n : 0 < count (fromCode b) (w ∘ g) :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨he,hs⟩)
  rw [solid_count_iso sb.1 sa.1 sb.2.1.2.1 sa.2.1.2.1 g f fg gf bw fw] at n
  obtain ⟨d,hd⟩ := List.exists_mem_of_length_pos n
  exact ⟨d,List.mem_filter.mp hd⟩

theorem all_cost_three (a : Code) (ha : a ∈ listed) (X : Nat) :
    Can (fromCode a) X ↔ 3 ≤ X :=
  cost3 _ (all_shapes a ha).1 (listed_forced a ha) X
#print axioms blocked_sound
#print axioms locked_sound
#print axioms listed_forced
#print axioms all_cost_three
end ECM
