/- Every Clue Matters | S.A.I.L. private | Michael S. Moniz
   Upper bound only. The 39 different codes may a priori be isomorphic.
   Arbitrary vertex maps in the conclusion. The checker uses explicit ones. -/
import Links
namespace ECM
open Sheet33

def Isomorphic (s t : List E) : Prop :=
  ∃ f g : V → V, (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) ∧
    Carries s t f ∧ Carries t s g

def moves (s t : List E) (f : V → V) : Bool :=
  s.all fun e => t.any fun d =>
    has d (f e.1) && has d (f e.2.1) && has d (f e.2.2)

theorem moves_sound {s t : List E} {f : V → V} (h : moves s t f = true) :
    Carries s t f := by
  intro e he
  obtain ⟨d,hd,hits⟩ := List.any_eq_true.mp (List.all_eq_true.mp h e he)
  refine ⟨d,hd,?_⟩
  simp only [Bool.and_eq_true] at hits
  intro x hx
  simp only [has,Bool.or_eq_true,beq_iff_eq] at hx
  rcases hx with (rfl|rfl)|rfl
  · exact hits.1.1
  · exact hits.1.2
  · exact hits.2

def action (m p : Nat) (x : V) : V := (⟨(m*x.1.val)%7,by omega⟩,perm p x.2)

def inverseTest (f g : V → V) : Bool :=
  decide (∀ i : B, ∀ j : C, g (f (i,j)) = (i,j))
theorem inverse_sound {f g : V → V} (h : inverseTest f g = true) :
    ∀ x, g (f x) = x := by
  have q : ∀ i : B, ∀ j : C, g (f (i,j)) = (i,j) := of_decide_eq_true h
  exact fun x => q x.1 x.2

abbrev fromCode (a : Code) := archive (asRow a)
def verifyLink (l : Link) : Bool :=
  let (a,b,m,p,k,q) := l
  let f := action m p
  let g := action k q
  reps.contains b && inverseTest f g && inverseTest g f &&
    moves (fromCode a) (fromCode b) f && moves (fromCode b) (fromCode a) g

theorem link_sound (l : Link) (h : verifyLink l = true) :
    l.2.1 ∈ reps ∧ Isomorphic (fromCode l.1) (fromCode l.2.1) := by
  rcases l with ⟨a,b,m,p,k,q⟩
  simp only [verifyLink,Bool.and_eq_true,List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨mem,gf⟩,fg⟩,fw⟩,bw⟩ := h
  exact ⟨mem,action m p,action k q,inverse_sound gf,inverse_sound fg,
    moves_sound fw,moves_sound bw⟩

set_option maxRecDepth 20000
theorem checked_links :
    reps.length = 39 ∧ reps.Nodup ∧ reps.all listed.contains = true ∧
    links.map Prod.fst = listed ∧ links.all verifyLink = true := by native_decide

theorem representatives :
    reps.length = 39 ∧ reps.Nodup ∧ reps ⊆ listed ∧
    ∀ a ∈ listed, ∃ b ∈ reps, Isomorphic (fromCode a) (fromCode b) := by
  obtain ⟨sz,nd,inside,cover,ok⟩ := checked_links
  refine ⟨sz,nd,?_,?_⟩
  · intro b hb
    exact List.contains_iff_mem.mp (List.all_eq_true.mp inside b hb)
  · intro a ha
    rw [←cover] at ha
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ha
    exact ⟨l.2.1,link_sound l (List.all_eq_true.mp ok l hl)⟩

theorem reduce_budgets (a : Code) (ha : a ∈ listed) :
    ∃ b ∈ reps, ∀ n, succeeds (fromCode a) n ↔ succeeds (fromCode b) n := by
  obtain ⟨b,hb,f,g,gf,fg,fw,bw⟩ := representatives.2.2.2 a ha
  exact ⟨b,hb,listed_budget_iso ha (representatives.2.2.1 hb) f g gf fg fw bw⟩

#print axioms moves_sound
#print axioms inverse_sound
#print axioms link_sound
#print axioms checked_links
#print axioms representatives
#print axioms reduce_budgets
end ECM
