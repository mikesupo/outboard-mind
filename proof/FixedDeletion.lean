/- Every Clue Matters | Michael S. Moniz | S.A.I.L. private
   A fixed deletion is recorded in source order. Values of the deletion
   predicate outside the archive are immaterial. -/
import Winners
namespace ECM
open Sheet33 Outboard
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def worksWith (s : List E) (d : E → Bool) (w : Paint) : Prop :=
  balanced w ∧ UsingRule ((s.filter (fun e => !(d e))).map records) 3 2 (Extend w)

theorem mask_ext (s : List E) (d f : E → Bool) :
    s.filter d = s.filter f ↔ ∀ e ∈ s, d e = f e := by
  refine ⟨fun eq e he => Bool.eq_iff_iff.mpr ?_,List.filter_congr⟩
  have h : e ∈ s.filter d ↔ e ∈ s.filter f := by rw [eq]
  simpa only [List.mem_filter,he,true_and] using h

theorem fixed_iff (s : List E) (ok : Valid s) (d : E → Bool) (w : Paint) :
    worksWith s d w ↔ balanced w ∧ (s.filter (solid w)).Sublist (s.filter d) := by
  constructor
  · rintro ⟨hb,_,h⟩
    have cover : ∀ e ∈ s, solid w e = true → d e = true := by
      intro e he hsolid
      cases hd : d e with
      | true => rfl
      | false =>
        have hs : e ∈ s.filter (fun a => !(d a)) := List.mem_filter.mpr ⟨he,by simp [hd]⟩
        have hi := h _ (List.mem_map.mpr ⟨e,hs,rfl⟩)
        have sm := (tariff w _ (extend_val w) e 2).mp (fun j hj =>
          (inspection_iff _ ((ok e he).filter _) 2).mp (hi j hj))
        exact False.elim (by rw [(small w e).mp sm] at hsolid; contradiction)
    have eq : (s.filter d).filter (solid w) = s.filter (solid w) := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro e he
      cases h : solid w e with
      | false => rfl
      | true => simp [cover e he h]
    exact ⟨hb,eq ▸ (List.filter_sublist : ((s.filter d).filter (solid w)).Sublist (s.filter d))⟩
  · rintro ⟨hb,sub⟩
    refine ⟨hb,fun _ => Fin.isLt _,?_⟩
    intro xs hxs j hj
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hxs
    obtain ⟨hin,keep⟩ := List.mem_filter.mp he
    apply (inspection_iff _ ((ok e hin).filter _) 2).mpr
    refine (tariff w _ (extend_val w) e 2).mpr ?_ j hj
    apply (small w e).mpr
    cases hs : solid w e with
    | false => rfl
    | true =>
      have del := (List.mem_filter.mp (sub.subset (List.mem_filter.mpr ⟨hin,hs⟩))).2
      simp [del] at keep

theorem optimal_iff (s : List E) (ok : Valid s) (k : Nat)
    (bound : ∀ w, balanced w → k ≤ count s w)
    (d : E → Bool) (size : (s.filter d).length = k) (w : Paint) :
    worksWith s d w ↔ balanced w ∧ s.filter (solid w) = s.filter d := by
  rw [fixed_iff s ok]
  refine ⟨fun h => ⟨h.1,h.2.eq_of_length_le (size ▸ ?_)⟩,?_⟩
  · exact bound w h.1
  · rintro ⟨h,e⟩
    rw [e]
    exact ⟨h,List.Sublist.refl _⟩

def masks {α : Type} : List α → Nat → List (List α)
  | [], 0 => [[]]
  | [], _+1 => []
  | _::_, 0 => [[]]
  | x::xs, k+1 => masks xs (k+1) ++ (masks xs k).map (x :: ·)

theorem mem_masks {α : Type} (xs : List α) (k : Nat) (t : List α) :
    t ∈ masks xs k ↔ t.Sublist xs ∧ t.length = k := by
  induction xs generalizing k t with
  | nil => cases t <;> cases k <;> simp [masks]
  | cons x xs ih =>
    cases k with
    | zero => cases t <;> simp [masks]
    | succ k =>
      rw [masks,List.mem_append,List.mem_map,ih,List.sublist_cons_iff]
      constructor
      · rintro (⟨s,n⟩ | ⟨r,h,rfl⟩)
        · exact ⟨Or.inl s,n⟩
        · obtain ⟨s,n⟩ := (ih k r).mp h
          exact ⟨Or.inr ⟨r,rfl,s⟩,by simp [n]⟩
      · rintro ⟨s,n⟩
        rcases s with s | ⟨r,rfl,s⟩
        · exact Or.inl ⟨s,n⟩
        · exact Or.inr ⟨r,(ih k r).mpr ⟨s,by simpa using n⟩,rfl⟩

theorem mask_nodup {α : Type} (xs : List α) (nd : xs.Nodup) (k : Nat) :
    (masks xs k).Nodup := by
  induction xs generalizing k with
  | nil => cases k <;> simp [masks]
  | cons x xs ih =>
    obtain ⟨nx,nd⟩ := List.nodup_cons.mp nd
    cases k with
    | zero => simp [masks]
    | succ k =>
      rw [masks]
      refine List.pairwise_append.mpr ⟨ih nd _,List.pairwise_map.mpr ?_,?_⟩
      · exact (ih nd k).imp (fun ne eq => ne (List.cons.inj eq).2)
      · intro a ha b hb eq
        obtain ⟨r,_,rfl⟩ := List.mem_map.mp hb
        subst a
        exact nx (((mem_masks _ _ _).mp ha).1.subset (List.mem_cons_self ..))

def ways : Nat → Nat → Nat
  | _,0 => 1
  | 0,_+1 => 0
  | n+1,k+1 => ways n (k+1) + ways n k

theorem masks_count {α : Type} (xs : List α) (k : Nat) :
    (masks xs k).length = ways xs.length k := by
  induction xs generalizing k with
  | nil => cases k <;> simp [masks,ways]
  | cons x xs ih => cases k <;> simp [masks,ways,ih]

theorem total_triples :
    (masks full 3).length = 187460 ∧ (masks full 3).Nodup ∧
    ∀ t, t ∈ masks full 3 ↔ t.Sublist full ∧ t.length = 3 := by
  refine ⟨?_,mask_nodup _ (by decide +kernel) _,mem_masks _ _⟩
  rw [masks_count]
  rfl

#print axioms mask_ext
#print axioms fixed_iff
#print axioms optimal_iff
#print axioms mem_masks
#print axioms mask_nodup
#print axioms masks_count
#print axioms total_triples
end ECM
