/-
What Will I Remember Tomorrow?  |  S.A.I.L.  |  private v0.1
Research direction and case: Michael S. Moniz. Lean development: ChatGPT.
Checked with Lean 4.19.0 and Std. See the companion paper for scope.

A cue is a list without repetitions. Its load at tag j is the number
of its records tagged j. A feasible assignment bounds every such load.
The list order only indexes the lift and has no role in the cost.
-/
import Std

namespace Outboard

def load {α : Type} (xs : List α) (f : α → Nat) (j : Nat) : Nat :=
  (xs.filter (fun a => f a == j)).length

private theorem splitCount {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length + (xs.filter (fun x => !(p x))).length = xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases hp : p a <;> simp [List.filter_cons, hp] <;> omega

theorem capacity {α : Type} (xs : List α) (f : α → Nat) (k X : Nat)
    (valid : ∀ a ∈ xs, f a < k)
    (bound : ∀ j < k, load xs f j ≤ X) : xs.length ≤ k * X := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => simp
    | cons a xs => have := valid a (by simp); omega
  | succ k ih =>
    let p := fun a => f a == k
    let rest := xs.filter (fun a => !(p a))
    have hv : ∀ a ∈ rest, f a < k := by
      intro a ha
      obtain ⟨h1,h2⟩ := List.mem_filter.mp ha
      have := valid a h1
      simp [p] at h2
      omega
    have hb : ∀ j < k, load rest f j ≤ X := by
      intro j hj
      have sub : rest.Sublist xs := List.filter_sublist
      exact Nat.le_trans (List.Sublist.filter (fun a => f a == j) sub).length_le
        (bound j (by omega))
    have h := ih rest hv hb
    have hs : (xs.filter p).length + rest.length = xs.length := splitCount xs p
    have hl : (xs.filter p).length ≤ X := bound k (by omega)
    rw [Nat.succ_mul]
    omega

private theorem shiftFormula (a t k : Nat) (ht : t < k) :
    (a + t) % k =
      if a % k + t < k then a % k + t else a % k + t - k := by
  have hm := Nat.mod_lt a (by omega : 0 < k)
  rw [← Nat.mod_add_mod]
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega)]
    exact Nat.mod_eq_of_lt (by omega)

theorem shiftInj (a i j k : Nat) (hi : i < k) (hj : j < k)
    (e : (a+i)%k = (a+j)%k) : i = j := by
  rw [shiftFormula a i k hi, shiftFormula a j k hj] at e
  split at e <;> split at e <;> omega

theorem shiftOnto (a u k : Nat) (hu : u < k) :
    ∃ t < k, (a + t) % k = u := by
  have hm := Nat.mod_lt a (by omega : 0 < k)
  by_cases h : a % k ≤ u
  · refine ⟨u - a%k, by omega, ?_⟩
    rw [shiftFormula _ _ _ (by omega)]
    split <;> omega
  · refine ⟨u + k - a%k, by omega, ?_⟩
    rw [shiftFormula _ _ _ (by omega)]
    split <;> omega

private theorem atMostOne {α : Type} (xs : List α) (nd : xs.Nodup)
    (one : ∀ i ∈ xs, ∀ j ∈ xs, i = j) : xs.length ≤ 1 := by
  match xs with
  | [] => simp
  | [a] => simp
  | a :: b :: ys =>
    have eq := one a (by simp) b (by simp)
    exact False.elim ((List.nodup_cons.mp nd).1 (by simp [eq]))

private theorem oneBlock (s k t j : Nat) :
    load ((List.range k).map (fun i => s + i)) (fun i => (i+t)%k) j ≤ 1 := by
  unfold load
  rw [List.filter_map, List.length_map]
  refine atMostOne _ (List.filter_sublist.nodup List.nodup_range) ?_
  intro u hu v hv
  obtain ⟨u1,u2⟩ := List.mem_filter.mp hu
  obtain ⟨v1,v2⟩ := List.mem_filter.mp hv
  simp only [Function.comp_apply, beq_iff_eq] at u2 v2
  apply shiftInj (s+t) u v k (List.mem_range.mp u1) (List.mem_range.mp v1)
  rw [show s+t+u=s+u+t by omega, show s+t+v=s+v+t by omega, u2, v2]

theorem residueBound (n k X t j : Nat) (h : n ≤ k * X) :
    load (List.range n) (fun i => (i+t)%k) j ≤ X := by
  have full : load (List.range (k * X)) (fun i => (i+t)%k) j ≤ X := by
    clear h
    induction X with
    | zero => simp [load]
    | succ X ih =>
      have hb := oneBlock (k*X) k t j
      unfold load at *
      rw [Nat.mul_succ, List.range_add, List.filter_append, List.length_append]
      omega
  exact Nat.le_trans (List.Sublist.filter _ (List.range_sublist.mpr h)).length_le full

abbrev Record := Nat × Nat
def layer (k : Nat) (offset : Nat → Nat) (t : Nat) : List Nat → List Record
  | [] => []
  | x :: xs => (x, (offset xs.length + t) % k) :: layer k offset t xs

def Feasible (k d m : Nat) (offset : Nat → Nat) (X : Nat) : Prop :=
  ∃ f : Record → Nat, (∀ a, f a < k) ∧
    ∀ b : List Nat, b.Sublist (List.range d) → b.length = m →
    ∀ t < k, ∀ j < k, load (layer k offset t b) f j ≤ X

theorem projection (k : Nat) (o : Nat → Nat) (t : Nat) (b : List Nat) :
    (layer k o t b).map Prod.fst = b := by
  induction b with
  | nil => rfl
  | cons x xs ih => simp [layer, ih]

theorem layerSize (k : Nat) (o : Nat → Nat) (t : Nat) (b : List Nat) :
    (layer k o t b).length = b.length := by
  have := congrArg List.length (projection k o t b)
  simpa using this

theorem occurrence (k : Nat) (o : Nat → Nat) (b : List Nat) (nd : b.Nodup)
    (a u : Nat) (ha : a ∈ b) (hu : u < k) :
    ∃ t, (t < k ∧ (a,u) ∈ layer k o t b) ∧
      ∀ v, (v < k ∧ (a,u) ∈ layer k o v b) → v = t := by
  induction b with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨hx,hnd⟩ := List.nodup_cons.mp nd
    by_cases h : a = x
    · subst a
      obtain ⟨t,ht,et⟩ := shiftOnto (o xs.length) u k hu
      refine ⟨t, ⟨ht, by simp [layer, et]⟩, ?_⟩
      rintro v ⟨hv,mem⟩
      rcases List.mem_cons.mp mem with he | hm
      · have he' : u = (o xs.length + v) % k := congrArg Prod.snd he
        exact shiftInj _ _ _ _ hv ht (he'.symm.trans et.symm)
      · have hbad := List.mem_map_of_mem (f := Prod.fst) hm
        rw [projection] at hbad
        exact False.elim (hx hbad)
    · have ax := (List.mem_cons.mp ha).resolve_left h
      obtain ⟨t,⟨ht,hm⟩,uniq⟩ := ih hnd ax
      refine ⟨t,⟨ht,List.mem_cons_of_mem _ hm⟩,?_⟩
      rintro v ⟨hv,mem⟩
      apply uniq v
      exact ⟨hv, (List.mem_cons.mp mem).resolve_left (fun eq => h (congrArg Prod.fst eq))⟩

theorem distinct (k : Nat) (o : Nat → Nat) (t u : Nat) (ht : t < k) (hu : u < k)
    (b c : List Nat) (ne : 0 < b.length)
    (eq : layer k o t b = layer k o u c) : b = c ∧ t = u := by
  have e := congrArg (List.map Prod.fst) eq
  rw [projection, projection] at e
  subst c
  refine ⟨rfl, ?_⟩
  cases b with
  | nil => simp at ne
  | cons a b =>
    have es := (List.cons.inj eq).1
    exact shiftInj (o b.length) t u k ht hu (congrArg Prod.snd es)

theorem anyLower (k d m X : Nat) (o : Nat → Nat) (hk : 0 < k) (hd : m ≤ d)
    (feas : Feasible k d m o X) : m ≤ k * X := by
  obtain ⟨f,valid,ok⟩ := feas
  have hi := capacity (layer k o 0 (List.range m)) f k X (fun a _ => valid a)
    (ok _ (List.range_sublist.mpr hd) List.length_range 0 hk)
  simpa only [layerSize, List.length_range] using hi

theorem anyUpper (k d m X : Nat) (o : Nat → Nat) (hk : 0 < k) (h : m ≤ X) :
    Feasible k d m o X := by
  refine ⟨fun _ => 0, fun _ => hk, ?_⟩
  intro b _ hm t _ j _
  unfold load
  apply Nat.le_trans (List.length_filter_le _ _)
  rw [layerSize, hm]
  exact h

def baseSize (k m : Nat) := k * (m - 1) + 1

theorem baseLarge (k m : Nat) (hk : 0 < k) : m ≤ baseSize k m := by
  have := Nat.le_mul_of_pos_left (m-1) hk
  unfold baseSize
  omega

private theorem flatLayer (k : Nat) (b : List Nat) :
    layer k (fun _ => 0) 0 b = b.map (fun x => (x,0)) := by
  induction b with
  | nil => rfl
  | cons x xs ih => simp [layer, ih]

/-- All records in a cue are taken from the same layer. -/
theorem flat_iff (k m X : Nat) (hk : 0 < k) :
    Feasible k (baseSize k m) m (fun _ => 0) X ↔ m ≤ X := by
  refine ⟨?_, anyUpper _ _ _ _ _ hk⟩
  rintro ⟨f,valid,ok⟩
  let d := baseSize k m
  let xs := List.range d
  let g := fun x => f (x,0)
  have big : ∃ j < k, m ≤ load xs g j := by
    apply Classical.byContradiction
    intro none
    have small : ∀ j < k, load xs g j ≤ m - 1 := by
      intro j hj
      have hn : ¬m ≤ load xs g j := fun h => none ⟨j,hj,h⟩
      omega
    have bound := capacity xs g k (m-1) (fun a _ => valid (a,0)) small
    simp only [xs, List.length_range, d, baseSize] at bound
    omega
  obtain ⟨j,hj,hbig⟩ := big
  let ys := xs.filter (fun a => g a == j)
  let b := ys.take m
  have sub : b.Sublist xs := (List.take_sublist _ _).trans List.filter_sublist
  have hb : b.length = m := (List.length_take).trans (Nat.min_eq_left hbig)
  have hload := ok b sub hb 0 hk j hj
  rw [flatLayer] at hload
  unfold load at hload
  rw [List.filter_map, List.length_map] at hload
  have same : b.filter (fun a => g a == j) = b := by
    apply List.filter_eq_self.mpr
    intro a mem
    have hy : a ∈ ys := (List.take_sublist _ _).subset mem
    exact (List.mem_filter.mp hy).2
  change (b.filter (fun a => g a == j)).length ≤ X at hload
  rwa [same, hb] at hload

private theorem staggeredLoad (k t j : Nat) (b : List Nat) :
    load (layer k id t b) (fun v => v.2 % k) j =
      load (List.range b.length) (fun i => (i+t)%k) j := by
  induction b with
  | nil => rfl
  | cons x xs ih =>
    unfold load at *
    rw [List.length_cons, List.range_succ, List.filter_append, List.length_append]
    simp only [layer, id_eq, List.filter_cons, Nat.mod_mod]
    split <;> simp [ih]

/-- Successive positions use cyclically shifted layers. -/
theorem staggered_iff (k m X : Nat) (hk : 0 < k) :
    Feasible k (baseSize k m) m id X ↔ m ≤ k * X := by
  refine ⟨anyLower _ _ _ _ _ hk (baseLarge k m hk), ?_⟩
  intro h
  refine ⟨fun a => a.2 % k, fun a => Nat.mod_lt _ hk, ?_⟩
  intro b _ hb t _ j _
  rw [staggeredLoad, hb]
  exact residueBound _ _ _ _ _ h

theorem separation (k m X : Nat) (hk : 0 < k) :
    (Feasible k (baseSize k m) m id X ∧
    ¬ Feasible k (baseSize k m) m (fun _ => 0) X) ↔ X < m ∧ m ≤ k*X := by
  rw [flat_iff _ _ _ hk, staggered_iff _ _ _ hk]
  omega

/-- The case of three records and three pair cues. -/
theorem threeRecords (a b c : Bool) : a = b ∨ b = c ∨ a = c := by
  cases a <;> cases b <;> cases c <;> decide

/-- A plan follows the all-negative branch of equality inspections.
    A target is confirmed only by inspecting that record. -/
def CanInspect (candidates : List Record) (X : Nat) : Prop :=
  ∃ plan : List Record, plan.length ≤ X ∧ ∀ a ∈ candidates, a ∈ plan

private theorem coverLength (xs plan : List Record) (nd : xs.Nodup)
    (cover : ∀ a ∈ xs, a ∈ plan) : xs.length ≤ plan.length := by
  induction xs generalizing plan with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp nd
    have hm := cover a (by simp)
    have rest : ∀ b ∈ xs, b ∈ plan.erase a := by
      intro b hb
      have ne : b ≠ a := fun e => ha (e ▸ hb)
      exact (List.mem_erase_of_ne ne).mpr (cover b (by simp [hb]))
    have h := ih (plan.erase a) ht rest
    have pos : 0 < plan.length := by
      cases plan with
      | nil => simp at hm
      | cons => simp
    rw [List.length_erase_of_mem hm] at h
    simp only [List.length_cons]
    omega

theorem inspection_iff (xs : List Record) (nd : xs.Nodup) (X : Nat) :
    CanInspect xs X ↔ xs.length ≤ X := by
  constructor
  · rintro ⟨plan,hplan,hcover⟩
    exact Nat.le_trans (coverLength xs plan nd hcover) hplan
  · intro h
    exact ⟨xs,h,fun _ ha => ha⟩

theorem bucket_iff (xs : List Record) (nd : xs.Nodup) (f : Record → Nat)
    (j X : Nat) :
    CanInspect (xs.filter (fun a => f a == j)) X ↔ load xs f j ≤ X :=
  inspection_iff _ (List.filter_sublist.nodup nd) X

/-- One fixed labeling is selected before any future clue is revealed.
    The reader gets the clue and the correct label. Each possible remaining
    group needs a plan. This definition also covers empty groups. -/
def Handoff (cues : List (List Record)) (k X : Nat) : Prop :=
  ∃ f : Record → Nat, (∀ a, f a < k) ∧
    ∀ xs ∈ cues, ∀ j < k, CanInspect (xs.filter (fun a => f a == j)) X

theorem handoff_iff (cues : List (List Record)) (k X : Nat)
    (nd : ∀ xs ∈ cues, xs.Nodup) :
    Handoff cues k X ↔
    ∃ f : Record → Nat, (∀ a, f a < k) ∧
      ∀ xs ∈ cues, ∀ j < k, load xs f j ≤ X := by
  constructor
  · rintro ⟨f,hf,plans⟩
    exact ⟨f,hf,fun xs hx j hj =>
      (bucket_iff xs (nd xs hx) f j X).mp (plans xs hx j hj)⟩
  · rintro ⟨f,hf,loads⟩
    exact ⟨f,hf,fun xs hx j hj =>
      (bucket_iff xs (nd xs hx) f j X).mpr (loads xs hx j hj)⟩

private theorem singlePlan (plan : List Record) (h : plan.length ≤ 1)
    {a b : Record} (ha : a ∈ plan) (hb : b ∈ plan) : a = b := by
  match plan with
  | [] => simp at ha
  | [x] =>
    simp at ha hb
    exact ha.trans hb.symm
  | _ :: _ :: _ => simp at h

/-- Search fits the one inspection needed to verify a supplied target iff
    a single available labeling separates every pair sharing any clue. -/
theorem oneCheck_iff (cues : List (List Record)) (k : Nat)
    (nd : ∀ xs ∈ cues, xs.Nodup) :
    Handoff cues k 1 ↔
    ∃ f : Record → Nat, (∀ a, f a < k) ∧
      ∀ xs ∈ cues, ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b := by
  constructor
  · rintro ⟨f,hf,plans⟩
    refine ⟨f,hf,?_⟩
    intro xs hx a ha b hb eq
    obtain ⟨p,hp,cover⟩ := plans xs hx (f b) (hf b)
    exact singlePlan p hp (cover a (List.mem_filter.mpr ⟨ha,beq_iff_eq.mpr eq⟩))
      (cover b (List.mem_filter.mpr ⟨hb,by simp⟩))
  · rintro ⟨f,hf,sep⟩
    apply (handoff_iff cues k 1 nd).mpr
    refine ⟨f,hf,?_⟩
    intro xs hx j _
    unfold load
    refine atMostOne _ (List.filter_sublist.nodup (nd xs hx)) ?_
    intro a ha b hb
    obtain ⟨ha,ea⟩ := List.mem_filter.mp ha
    obtain ⟨hb,eb⟩ := List.mem_filter.mp hb
    have aeq : f a = j := beq_iff_eq.mp ea
    have beq : f b = j := beq_iff_eq.mp eb
    exact sep xs hx a ha b hb (aeq.trans beq.symm)

theorem layerNodup (k : Nat) (o : Nat → Nat) (t : Nat) (b : List Nat) (nd : b.Nodup) :
    (layer k o t b).Nodup := by
  induction b with
  | nil => simp [layer]
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := List.nodup_cons.mp nd
    refine List.nodup_cons.mpr ⟨?_,ih hxs⟩
    intro hm
    have h := List.mem_map_of_mem (f := Prod.fst) hm
    rw [projection] at h
    exact hx h

/-- Objective for the three pair types AB, AC, BC. -/
def unresolved (p q r : Nat) (a b c : Bool) : Nat :=
  (if a = b then p else 0) + (if a = c then q else 0) + (if b = c then r else 0)

theorem unresolved_iff (p q r X : Nat) :
    (∃ a b c : Bool, unresolved p q r a b c ≤ X) ↔ min p (min q r) ≤ X := by
  constructor
  · rintro ⟨a,b,c,h⟩
    cases a <;> cases b <;> cases c <;> simp [unresolved] at h <;> omega
  · intro h
    by_cases hp : p ≤ X
    · exact ⟨true,true,false,by simp [unresolved,hp]⟩
    by_cases hq : q ≤ X
    · exact ⟨true,false,true,by simp [unresolved,hq]⟩
    exact ⟨false,true,true,by simp [unresolved]; omega⟩

theorem caseAudit (X : Nat) :
    (∃ a b c : Bool, unresolved 58 12 13 a b c ≤ X) ↔ 12 ≤ X := by
  rw [unresolved_iff]
  omega

end Outboard

#print axioms Outboard.separation
#print axioms Outboard.occurrence
#print axioms Outboard.distinct
#print axioms Outboard.threeRecords
#print axioms Outboard.handoff_iff
#print axioms Outboard.oneCheck_iff
#print axioms Outboard.bucket_iff
#print axioms Outboard.layerNodup
#print axioms Outboard.caseAudit
#print axioms Outboard.flat_iff
#print axioms Outboard.staggered_iff

namespace Outboard

/- S.A.I.L. private review supplement 1. New proofs below the v0.1 source. -/

-- All sublists, including the empty one. Explicit enumeration in Std.
def subs : List Nat → List (List Nat)
  | [] => [[]]
  | a :: l => let rest := subs l; rest ++ rest.map (a :: ·)

theorem mem_subs (b l : List Nat) : b ∈ subs l ↔ b.Sublist l := by
  induction l generalizing b with
  | nil => simp [subs]
  | cons a l ih =>
    simp only [subs, List.mem_append, List.mem_map, ih, List.sublist_cons_iff]
    constructor
    · rintro (h | ⟨r,hr,e⟩)
      · exact Or.inl h
      · exact Or.inr ⟨r,e.symm,hr⟩
    · rintro (h | ⟨r,e,hr⟩)
      · exact Or.inl h
      · exact Or.inr ⟨r,hr,e.symm⟩

def systemCues (k d m : Nat) (o : Nat → Nat) : List (List Record) :=
  ((subs (List.range d)).filter (fun b => b.length == m)).flatMap
    (fun b => (List.range k).map (fun t => layer k o t b))

theorem mem_system (k d m : Nat) (o : Nat → Nat) (xs : List Record) :
    xs ∈ systemCues k d m o ↔
    ∃ b, (b.Sublist (List.range d) ∧ b.length = m) ∧
      ∃ t, t < k ∧ layer k o t b = xs := by
  simp only [systemCues, List.mem_flatMap, List.mem_filter, mem_subs, beq_iff_eq,
    List.mem_map, List.mem_range]

def UsingRule (cues : List (List Record)) (k X : Nat) (f : Record → Nat) : Prop :=
  (∀ a, f a < k) ∧
    ∀ xs ∈ cues, ∀ j < k, CanInspect (xs.filter (fun a => f a == j)) X

theorem rule_iff (k d m X : Nat) (o : Nat → Nat) (f : Record → Nat) :
    UsingRule (systemCues k d m o) k X f ↔
    (∀ a, f a < k) ∧ ∀ b : List Nat, b.Sublist (List.range d) → b.length = m →
    ∀ t < k, ∀ j < k, load (layer k o t b) f j ≤ X := by
  constructor
  · rintro ⟨hf,p⟩
    refine ⟨hf,?_⟩
    intro b hb hm t ht j hj
    apply (bucket_iff _ (layerNodup k o t b (hb.nodup List.nodup_range)) f j X).mp
    exact p _ ((mem_system _ _ _ _ _).mpr ⟨b,⟨hb,hm⟩,t,ht,rfl⟩) j hj
  · rintro ⟨hf,p⟩
    refine ⟨hf,?_⟩
    intro xs hx j hj
    obtain ⟨b,⟨hb,hm⟩,t,ht,rfl⟩ := (mem_system _ _ _ _ _).mp hx
    exact (bucket_iff _ (layerNodup k o t b (hb.nodup List.nodup_range)) f j X).mpr
      (p b hb hm t ht j hj)

theorem bridge (k d m X : Nat) (o : Nat → Nat) :
    Handoff (systemCues k d m o) k X ↔ Feasible k d m o X := by
  exact exists_congr (rule_iff k d m X o)

theorem exact_handoff (k m X : Nat) (hk : 0 < k) :
    (Handoff (systemCues k (baseSize k m) m id) k X ∧
    ¬ Handoff (systemCues k (baseSize k m) m (fun _ => 0)) k X) ↔
    X < m ∧ m ≤ k * X := by
  rw [bridge, bridge, separation _ _ _ hk]

-- Deterministic tests. A yes terminates successfully. A no follows the continuation.
inductive Search where
  | stop
  | test (r : Record) (onNo : Search)

def Search.depth : Search → Nat
  | .stop => 0
  | .test _ s => s.depth + 1

def Search.wins (a : Record) : Search → Prop
  | .stop => False
  | .test x s => if a = x then True else s.wins a

def Search.spine : Search → List Record
  | .stop => []
  | .test x s => x :: s.spine

theorem spine_correct (s : Search) :
    s.spine.length = s.depth ∧ ∀ a, s.wins a ↔ a ∈ s.spine := by
  induction s with
  | stop => simp [Search.spine, Search.depth, Search.wins]
  | test x s ih =>
    refine ⟨by simp [Search.spine, Search.depth, ih.1],?_⟩
    intro a
    by_cases e : a = x <;> simp [Search.wins, Search.spine, e, ih.2]

theorem adaptive_iff (xs : List Record) (X : Nat) :
    (∃ s : Search, s.depth ≤ X ∧ ∀ a ∈ xs, s.wins a) ↔ CanInspect xs X := by
  constructor
  · rintro ⟨s,h,hc⟩
    exact ⟨s.spine,(spine_correct s).1 ▸ h,fun a ha => ((spine_correct s).2 a).mp (hc a ha)⟩
  · rintro ⟨p,h,hc⟩
    have realise (l : List Record) : ∃ s : Search, s.spine = l := by
      induction l with
      | nil => exact ⟨.stop,rfl⟩
      | cons x l ih =>
        obtain ⟨s,hs⟩ := ih
        exact ⟨.test x s, by simp [Search.spine,hs]⟩
    obtain ⟨s,rfl⟩ := realise p
    exact ⟨s,(spine_correct s).1 ▸ h,fun a ha => ((spine_correct s).2 a).mpr (hc a ha)⟩

-- The same membership in two sublists of a duplicate-free list determines the order.
private theorem canonical (l b c : List Nat) (nd : l.Nodup)
    (hb : b.Sublist l) (hc : c.Sublist l) (he : ∀ a, a ∈ b ↔ a ∈ c) : b = c := by
  induction l generalizing b c with
  | nil => simp at hb hc; exact hb.trans hc.symm
  | cons x l ih =>
    obtain ⟨hn,nd⟩ := List.nodup_cons.mp nd
    rcases List.sublist_cons_iff.mp hb with hb | ⟨u,rfl,hu⟩ <;>
      rcases List.sublist_cons_iff.mp hc with hc | ⟨v,rfl,hv⟩
    · exact ih _ _ nd hb hc he
    · exact False.elim (hn (hb.subset ((he x).mpr (by simp))))
    · exact False.elim (hn (hc.subset ((he x).mp (by simp))))
    · apply congrArg (x :: ·)
      apply ih _ _ nd hu hv
      intro a
      by_cases e : a = x
      · subst a
        exact iff_of_false (fun h => hn (hu.subset h)) (fun h => hn (hv.subset h))
      · simpa [e] using he a

theorem distinct_set (k d : Nat) (o : Nat → Nat) (t u : Nat)
    (ht : t < k) (hu : u < k) (b c : List Nat) (hb : b.Sublist (List.range d))
    (hc : c.Sublist (List.range d)) (ne : 0 < b.length)
    (e : ∀ a, a ∈ layer k o t b ↔ a ∈ layer k o u c) : b = c ∧ t = u := by
  have eq : b = c := by
    apply canonical _ _ _ List.nodup_range hb hc
    intro a
    have mapEq : a ∈ (layer k o t b).map Prod.fst ↔ a ∈ (layer k o u c).map Prod.fst := by
      simp only [List.mem_map, e]
    rwa [projection, projection] at mapEq
  subst c
  refine ⟨rfl,?_⟩
  cases b with
  | nil => simp at ne
  | cons a l =>
    obtain ⟨v,_,unique⟩ := occurrence k o (a::l) (hb.nodup List.nodup_range)
      a ((o l.length+t)%k) (by simp) (Nat.mod_lt _ (by omega))
    have h : (a,(o l.length+t)%k) ∈ layer k o t (a::l) := by simp [layer]
    exact (unique t ⟨ht,h⟩).trans (unique u ⟨hu,(e _).mp h⟩).symm

/- Supplement, fixed archive. The two predetermined rules use each label once
   per base record. Their worst-case costs can differ by an unbounded factor.
   This is a comparison of prescribed rules, not two optima for one system. -/
def cyclicTag (k : Nat) (h : Nat → Nat) (a : Record) : Nat := (h a.1 + a.2) % k

def Balanced (k : Nat) (f : Record → Nat) : Prop :=
  ∀ b j : Nat, j < k → ∃ u, (u < k ∧ f (b,u) = j) ∧
    ∀ v, (v < k ∧ f (b,v) = j) → v = u

theorem cyclic_balanced (k : Nat) (h : Nat → Nat) : Balanced k (cyclicTag k h) := by
  intro b j hj
  obtain ⟨u,hu,eu⟩ := shiftOnto (h b) j k hj
  refine ⟨u,⟨hu,eu⟩,?_⟩
  rintro v ⟨hv,ev⟩
  exact shiftInj (h b) v u k hv hu (ev.trans eu.symm)

theorem copy_cost (k d m X : Nat) (hk : 0 < k) (hd : m ≤ d) :
    UsingRule (systemCues k d m id) k X (cyclicTag k (fun _ => 0)) ↔ m ≤ k * X := by
  rw [rule_iff]
  constructor
  · intro h
    exact anyLower _ _ _ _ id hk hd ⟨_,h⟩
  · intro h
    refine ⟨fun a => Nat.mod_lt _ hk,?_⟩
    intro b _ hm t ht j hj
    have e : cyclicTag k (fun _ => 0) = (fun a => a.2 % k) := by
      funext a
      simp [cyclicTag]
    rw [e,staggeredLoad,hm]
    exact residueBound _ _ _ _ _ h

-- On any interval of consecutive bases the sum of base and reverse rank is constant.
private theorem consecutive (k n s : Nat) :
    ∀ a ∈ layer k id 0 ((List.range n).map (fun i => s+i)),
      cyclicTag k id a = (s + n - 1) % k := by
  induction n generalizing s with
  | zero => simp [layer]
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have ee : (fun i : Nat => s+i) ∘ Nat.succ = (fun i => s+1+i) := by
      funext i
      simp only [Function.comp_apply]
      omega
    rw [ee,layer]
    intro a ha
    rcases List.mem_cons.mp ha with e|h
    · subst a
      simp only [cyclicTag, id_eq, List.length_map, List.length_range, Nat.add_zero,
        Nat.add_mod_mod]
      congr 1
    · rw [ih (s+1) a h]
      congr 1
      omega

theorem sum_cost (k d m X : Nat) (hk : 0 < k) (hd : m ≤ d) :
    UsingRule (systemCues k d m id) k X (cyclicTag k id) ↔ m ≤ X := by
  rw [rule_iff]
  constructor
  · rintro ⟨_,h⟩
    have h0 := h (List.range m) (List.range_sublist.mpr hd) List.length_range 0 hk
      ((0+m-1)%k) (Nat.mod_lt _ hk)
    have eq := consecutive k m 0
    rw [show (fun i : Nat => 0 + i) = id from funext Nat.zero_add, List.map_id] at eq
    have same : (layer k id 0 (List.range m)).filter
        (fun a => cyclicTag k id a == (0+m-1)%k) = layer k id 0 (List.range m) := by
      apply List.filter_eq_self.mpr
      intro a ha
      exact beq_iff_eq.mpr (by simpa using eq a ha)
    unfold load at h0
    rwa [same,layerSize,List.length_range] at h0
  · intro h
    refine ⟨fun a => Nat.mod_lt _ hk,?_⟩
    intro b _ hm t _ j _
    unfold load
    apply Nat.le_trans (List.length_filter_le _ _)
    rwa [layerSize,hm]

theorem fixed_archive (k d m : Nat) (hk : 0 < k) (hd : m ≤ d) :
    ∃ f g : Record → Nat, Balanced k f ∧ Balanced k g ∧
      ∀ X, (UsingRule (systemCues k d m id) k X f ↔ m ≤ k*X) ∧
           (UsingRule (systemCues k d m id) k X g ↔ m ≤ X) :=
  ⟨_,_,cyclic_balanced k (fun _ => 0),cyclic_balanced k id,
    fun X => ⟨copy_cost k d m X hk hd,sum_cost k d m X hk hd⟩⟩

theorem survives_deletions (p q r a b c : Nat)
    (h : a + b + c < min p (min q r)) :
    0 < p - a ∧ 0 < q - b ∧ 0 < r - c ∧
    ¬ ∃ x y z : Bool, unresolved (p-a) (q-b) (r-c) x y z ≤ 0 := by
  rw [unresolved_iff]
  omega

#print axioms bridge
#print axioms exact_handoff
#print axioms adaptive_iff
#print axioms distinct_set
#print axioms fixed_archive
#print axioms survives_deletions

end Outboard

namespace Outboard

/- S.A.I.L. Joint review 01. Claude's spectrum question.
   One fixed rank offset function across all base subsets. -/

private theorem countMono {α : Type} (xs : List α) (p q : α → Bool)
    (imp : ∀ a ∈ xs, p a → q a) :
    (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons a l ih =>
    have h := ih (fun x hx => imp x (List.mem_cons_of_mem _ hx))
    have e := imp a (by simp)
    cases hp : p a <;> cases hq : q a <;>
      simp [List.filter_cons,hp,hq] at e ⊢ <;> omega

def freq (k m : Nat) (o : Nat → Nat) (j : Nat) :=
  load (List.range m) (fun i => o i % k) j

private theorem ranks (k t j : Nat) (o : Nat → Nat) (b : List Nat) :
    load (layer k o t b) (fun v => v.2 % k) j =
      load (List.range b.length) (fun i => (o i+t)%k) j := by
  induction b with
  | nil => rfl
  | cons x xs ih =>
    unfold load at *
    rw [List.length_cons, List.range_succ, List.filter_append, List.length_append]
    simp only [layer, List.filter_cons, Nat.mod_mod]
    split <;> simp [ih]

private theorem choose_layer (k m j : Nat) (f : Record → Nat) (hf : ∀ a, f a < k) :
    ∃ c < k, ∃ b : List Nat, b.Sublist (List.range (baseSize k m)) ∧
      b.length = m ∧ ∀ a ∈ b, f (a,j) = c := by
  let xs := List.range (baseSize k m)
  let g := fun a => f (a,j)
  have big : ∃ c < k, m ≤ load xs g c := by
    apply Classical.byContradiction
    intro none
    have small : ∀ c < k, load xs g c ≤ m - 1 := by
      intro c hc
      have hn : ¬m ≤ load xs g c := fun h => none ⟨c,hc,h⟩
      omega
    have bound := capacity xs g k (m-1) (fun a _ => hf (a,j)) small
    simp only [xs, List.length_range, baseSize] at bound
    omega
  obtain ⟨c,hc,hbig⟩ := big
  let ys := xs.filter (fun a => g a == c)
  refine ⟨c,hc,ys.take m,(List.take_sublist _ _).trans List.filter_sublist,
    (List.length_take).trans (Nat.min_eq_left hbig),?_⟩
  intro a mem
  have hy : a ∈ ys := (List.take_sublist _ _).subset mem
  exact beq_iff_eq.mp (List.mem_filter.mp hy).2

/-- The budget criterion for an arbitrary rank offset, reduced modulo k. -/
theorem profile_iff (k m X : Nat) (o : Nat → Nat) (hk : 0 < k) :
    Handoff (systemCues k (baseSize k m) m o) k X ↔
    ∀ j < k, freq k m o j ≤ X := by
  rw [bridge]
  constructor
  · rintro ⟨f,hf,ok⟩ j hj
    obtain ⟨c,hc,b,hb,hm,mono⟩ := choose_layer k m j f hf
    have key : load (layer k o 0 b) (fun v => v.2 % k) j = freq k m o j := by
      rw [ranks,hm]
      simp [freq]
    rw [← key]
    refine Nat.le_trans ?_ (ok b hb hm 0 hk c hc)
    unfold load
    apply countMono
    rintro ⟨a,u⟩ ha h
    have hbase := List.mem_map_of_mem (f := Prod.fst) ha
    rw [projection] at hbase
    have hu : u < k := by
      clear h hbase mono hb hm key
      induction b with
      | nil => simp [layer] at ha
      | cons x l ih =>
        rcases List.mem_cons.mp ha with he|he
        · have ue : u = (o l.length+0)%k := congrArg Prod.snd he
          rw [ue]; exact Nat.mod_lt _ hk
        · exact ih he
    have eu : u = j := by simpa [Nat.mod_eq_of_lt hu] using h
    subst u
    exact beq_iff_eq.mpr (mono a hbase)
  · intro bound
    refine ⟨fun v => v.2%k, fun _ => Nat.mod_lt _ hk, ?_⟩
    intro b _ hm t ht j hj
    rw [ranks,hm]
    obtain ⟨u,hu,eu⟩ := shiftOnto t j k hj
    refine Nat.le_trans ?_ (bound u hu)
    unfold freq load
    apply countMono
    intro i hi e
    apply beq_iff_eq.mpr
    apply shiftInj t _ _ k (Nat.mod_lt _ hk) hu
    rw [Nat.add_mod_mod,Nat.add_comm t (o i),eu]
    exact beq_iff_eq.mp e

private theorem div_bound (m r j : Nat) (hr : 0 < r) :
    load (List.range m) (fun i => i / r) j ≤ r := by
  let p := fun i => i/r == j
  let n := j*r+r
  have left : (List.range (j*r)).filter p = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    have h := (Nat.div_lt_iff_lt_mul hr).mpr (List.mem_range.mp hi)
    simp [p, Nat.ne_of_lt h]
  have hsmall : ((List.range n).filter p).length ≤ r := by
    unfold n
    rw [List.range_add, List.filter_append,left,List.nil_append]
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  by_cases h : m ≤ n
  · exact Nat.le_trans (List.Sublist.filter p (List.range_sublist.mpr h)).length_le hsmall
  · obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge h)
    have right : ((List.range a).map (fun i => n+i)).filter p = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro i hi
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hi
      have high : j+1 ≤ (n+u)/r :=
        (Nat.le_div_iff_mul_le hr).mpr (by rw [Nat.succ_mul]; unfold n; omega)
      simp [p,show (n+u)/r ≠ j by omega]
    change ((List.range m).filter p).length ≤ r
    rw [ha,List.range_add,List.filter_append,right,List.append_nil]
    exact hsmall

theorem block_cost (k m r X : Nat) (hk : 0 < k) (hr : 0 < r)
    (small : r ≤ m) (large : m ≤ k*r) :
    Handoff (systemCues k (baseSize k m) m (fun i => i/r)) k X ↔ r ≤ X := by
  rw [profile_iff _ _ _ _ hk]
  constructor
  · intro h
    have lower := h 0 hk
    let p := fun i => (i/r)%k == 0
    have eq : (List.range r).filter p = List.range r := by
      apply List.filter_eq_self.mpr
      intro i hi
      simp [p,Nat.div_eq_of_lt (List.mem_range.mp hi)]
    have hle := (List.Sublist.filter p (List.range_sublist.mpr small)).length_le
    rw [eq,List.length_range] at hle
    exact Nat.le_trans hle lower
  · intro h j hj
    refine Nat.le_trans ?_ (Nat.le_trans (div_bound m r j hr) h)
    unfold freq load
    apply countMono
    intro i hi e
    have lt : i/r < k := (Nat.div_lt_iff_lt_mul hr).mpr
      (Nat.lt_of_lt_of_le (List.mem_range.mp hi) large)
    simpa only [Nat.mod_eq_of_lt lt] using e

theorem spectrum (k m r : Nat) (hk : 0 < k) (hm : 0 < m) :
    (∃ o : Nat → Nat, ∀ X, Handoff (systemCues k (baseSize k m) m o) k X ↔ r ≤ X) ↔
    (m ≤ k*r ∧ r ≤ m) := by
  constructor
  · rintro ⟨o,h⟩
    refine ⟨anyLower k _ m r o hk (baseLarge k m hk) ?_, (h m).mp ?_⟩
    · exact (bridge _ _ _ _ _).mp ((h r).mpr (by omega))
    · exact (bridge _ _ _ _ _).mpr (anyUpper _ _ _ _ _ hk (by omega))
  · rintro ⟨h1,h2⟩
    have hr : 0 < r := by
      apply Classical.byContradiction
      intro he
      have h0 : r = 0 := by omega
      simp [h0] at h1
      omega
    exact ⟨fun i => i/r,fun X => block_cost k m r X hk hr h2 h1⟩

#print axioms profile_iff
#print axioms block_cost
#print axioms spectrum

/- The second spectrum varies the balanced rule only. -/
def prefixTag (k n : Nat) := cyclicTag k (fun a => if a < n then a else 0)

private theorem step_load (k n t j : Nat) (b : List Nat) (nd : b.Nodup) :
    load (layer k id t b) (prefixTag k (n+1)) j ≤
    load (layer k id t b) (prefixTag k n) j + 1 := by
  have same : ∀ l : List Nat, n ∉ l →
      load (layer k id t l) (prefixTag k (n+1)) j =
      load (layer k id t l) (prefixTag k n) j := by
    intro l h
    induction l with
    | nil => rfl
    | cons a l ih =>
      have hn : n ∉ l := fun e => h (List.mem_cons_of_mem _ e)
      have e : a ≠ n := by intro he; subst a; simp at h
      have tag : ∀ u, prefixTag k (n+1) (a,u) = prefixTag k n (a,u) := by
        intro u
        simp only [prefixTag,cyclicTag,show a < n+1 ↔ a < n by omega]
      have he := ih hn
      unfold load at *
      simp only [layer,List.filter_cons,tag]
      split <;> simp [he]
  induction b with
  | nil => simp [layer,load]
  | cons a b ih =>
    obtain ⟨h,nd⟩ := List.nodup_cons.mp nd
    have le := ih nd
    by_cases e : a = n
    · subst a
      have he := same b h
      unfold load at *
      simp only [layer,List.filter_cons]
      split <;> split <;> (try simp only [List.length_cons]) <;> omega
    · have tag : ∀ u, prefixTag k (n+1) (a,u) = prefixTag k n (a,u) := by
        intro u
        simp only [prefixTag,cyclicTag,show a < n+1 ↔ a < n by omega]
      unfold load at *
      simp only [layer,List.filter_cons,tag]
      split <;> (try simp only [List.length_cons]) <;> omega

private theorem threshold_walk (P : Nat → Nat → Prop) (d r : Nat)
    (start : P 0 r) (last : ¬ P d (r-1))
    (step : ∀ n, P n (r-1) → P (n+1) r) :
    ∃ n ≤ d, P n r ∧ ¬ P n (r-1) := by
  induction d with
  | zero => exact ⟨0,by omega,start,last⟩
  | succ d ih =>
    by_cases h : P d (r-1)
    · exact ⟨d+1,by omega,step d h,last⟩
    · obtain ⟨n,hn,hn1,hn2⟩ := ih h
      exact ⟨n,by omega,hn1,hn2⟩

theorem fixed_spectrum (k d m r : Nat) (hk : 0 < k) (hm : 0 < m) (hd : m ≤ d) :
    (∃ f : Record → Nat, Balanced k f ∧
      ∀ X, UsingRule (systemCues k d m id) k X f ↔ r ≤ X) ↔
    (m ≤ k*r ∧ r ≤ m) := by
  constructor
  · rintro ⟨f,_,exactCost⟩
    have pr := (rule_iff _ _ _ _ _ _).mp ((exactCost r).mpr (by omega))
    refine ⟨anyLower _ _ _ _ _ hk hd ⟨f,pr⟩,(exactCost m).mp ?_⟩
    apply (rule_iff _ _ _ _ _ _).mpr
    refine ⟨pr.1,?_⟩
    intro b _ hb t _ j _
    unfold load
    exact Nat.le_trans (List.length_filter_le _ _) (by simp [layerSize,hb])
  · rintro ⟨lo,hi⟩
    have hr : 0 < r := by
      cases r with
      | zero => simp at lo; omega
      | succ => omega
    let P := fun n X => UsingRule (systemCues k d m id) k X (prefixTag k n)
    have start : P 0 r := by
      simpa [P,prefixTag] using (copy_cost k d m r hk hd).mpr lo
    have last : ¬ P d (r-1) := by
      intro h
      have bad := (sum_cost k d m (r-1) hk hd).mp
      apply Nat.not_le.mpr (by omega : r-1 < m)
      apply bad
      apply (rule_iff _ _ _ _ _ _).mpr
      refine ⟨fun a => Nat.mod_lt _ hk,?_⟩
      intro b hb hlen t ht j hj
      have hle := ((rule_iff _ _ _ _ _ _).mp h).2 b hb hlen t ht j hj
      refine Nat.le_trans ?_ hle
      unfold load
      apply countMono
      rintro ⟨a,u⟩ ha e
      have hh := List.mem_map_of_mem (f := Prod.fst) ha
      rw [projection] at hh
      have lt : a < d := List.mem_range.mp (hb.subset hh)
      simpa [prefixTag,cyclicTag,lt] using e
    have step : ∀ n, P n (r-1) → P (n+1) r := by
      intro n h
      apply (rule_iff _ _ _ _ _ _).mpr
      refine ⟨fun a => Nat.mod_lt _ hk,?_⟩
      intro b hb hlen t ht j hj
      have c := ((rule_iff _ _ _ _ _ _).mp h).2 b hb hlen t ht j hj
      have le := step_load k n t j b (hb.nodup List.nodup_range)
      omega
    obtain ⟨n,_,yes,no⟩ := threshold_walk P d r start last step
    have mono : ∀ X Y, X ≤ Y → P n X → P n Y := by
      intro X Y hxy h
      obtain ⟨v,w⟩ := (rule_iff _ _ _ _ _ _).mp h
      exact (rule_iff _ _ _ _ _ _).mpr ⟨v,fun b hb l t ht j hj =>
        Nat.le_trans (w b hb l t ht j hj) hxy⟩
    refine ⟨prefixTag k n,cyclic_balanced k _,?_⟩
    intro X
    constructor
    · intro hX
      apply Classical.byContradiction
      intro h
      exact no (mono X (r-1) (by omega) hX)
    · intro h
      exact mono r X h yes

#print axioms fixed_spectrum

end Outboard
