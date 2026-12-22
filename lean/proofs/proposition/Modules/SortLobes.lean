import PrunedSearch

namespace E34C

def rolePerm (s t : Bool) : Fin 5 ≃ Fin 5 :=
  (if s then Equiv.swap 0 1 else Equiv.refl _).trans
    (if t then Equiv.swap 2 3 else Equiv.refl _)

theorem rolePerm_zero (s t : Bool) : rolePerm s t 0 = (if s then 1 else 0) := by
  revert s t
  decide

theorem rolePerm_one (s t : Bool) : rolePerm s t 1 = (if s then 0 else 1) := by
  revert s t
  decide

theorem rolePerm_two (s t : Bool) : rolePerm s t 2 = (if t then 3 else 2) := by
  revert s t
  decide

theorem rolePerm_three (s t : Bool) : rolePerm s t 3 = (if t then 2 else 3) := by
  revert s t
  decide

theorem rolePerm_four (s t : Bool) : rolePerm s t 4 = 4 := by
  revert s t
  decide

theorem rolePerm_eq_four (s t : Bool) (a : Fin 5) : rolePerm s t a = 4 ↔ a = 4 := by
  revert s t a
  decide

theorem rolePerm_adj (s t : Bool) (i : Fin 3) (a b : Fin 5) :
    E34CModel.hAdj (some (i,rolePerm s t a)) (some (i,rolePerm s t b)) ↔
      E34CModel.hAdj (some (i,a)) (some (i,b)) := by
  revert s t i a b
  decide

def reorderRoles (s t : Fin 3 → Bool) : Vertex ≃ Vertex where
  toFun
    | none => none
    | some (i,b) => some (i,rolePerm (s i) (t i) b)
  invFun
    | none => none
    | some (i,b) => some (i,(rolePerm (s i) (t i)).symm b)
  left_inv v := by
    cases v with
    | none => rfl
    | some p => obtain ⟨i,b⟩ := p; simp
  right_inv v := by
    cases v with
    | none => rfl
    | some p => obtain ⟨i,b⟩ := p; simp

theorem reorderRoles_adj (s t : Fin 3 → Bool) (u v : Vertex) :
    E34CModel.hAdj (reorderRoles s t u) (reorderRoles s t v) ↔
      E34CModel.hAdj u v := by
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some p =>
      obtain ⟨i,b⟩ := p
      exact rolePerm_eq_four _ _ _
  | some p =>
    obtain ⟨i,a⟩ := p
    cases v with
    | none => exact rolePerm_eq_four _ _ _
    | some q =>
      obtain ⟨j,b⟩ := q
      by_cases hij : i = j
      · subst j
        exact rolePerm_adj _ _ _ _ _
      · simp [reorderRoles,E34CModel.hAdj,hij]

def reorderLobes (s : Bool) : Vertex ≃ Vertex where
  toFun
    | none => none
    | some (i,b) => some ((if s then Equiv.swap 1 2 else Equiv.refl _) i,b)
  invFun
    | none => none
    | some (i,b) => some ((if s then Equiv.swap 1 2 else Equiv.refl _) i,b)
  left_inv := by
    intro v
    revert s v
    decide
  right_inv := by
    intro v
    revert s v
    decide

theorem reorderLobes_adj (s : Bool) (u v : Vertex) :
    E34CModel.hAdj (reorderLobes s u) (reorderLobes s v) ↔
      E34CModel.hAdj u v := by
  revert s u v
  decide

theorem reorderLobes_none (s : Bool) : reorderLobes s none = none := rfl

theorem reorderLobes_first (s : Bool) (b : Fin 5) :
    reorderLobes s (some (0,b)) = some (0,b) := by
  revert s b
  decide

theorem reorderLobes_one (s : Bool) (b : Fin 5) :
    reorderLobes s (some (1,b)) = some ((if s then 2 else 1),b) := by
  revert s b
  decide

theorem reorderLobes_two (s : Bool) (b : Fin 5) :
    reorderLobes s (some (2,b)) = some ((if s then 1 else 2),b) := by
  revert s b
  decide

def SortedLobes {A : Type} (label : A → ℕ) (f : Vertex → A) : Prop :=
  (∀ i : Fin 3, label (f (some (i,0))) < label (f (some (i,1)))) ∧
  (∀ i : Fin 3, label (f (some (i,2))) < label (f (some (i,3)))) ∧
  label (f (some (1,4))) < label (f (some (2,4)))

theorem sorted_lobes {A : Type} (label : A → ℕ) (hlabel : Function.Injective label)
    (f : Vertex → A) (hf : Function.Injective f) :
    ∃ e : Vertex ≃ Vertex,
      (∀ u v, E34CModel.hAdj (e u) (e v) ↔ E34CModel.hAdj u v) ∧
      e none = none ∧ e (some (0,4)) = some (0,4) ∧ SortedLobes label (f ∘ e) ∧
      ((label (f (some (0,0))) < label (f (some (0,1)))) →
       (label (f (some (0,2))) < label (f (some (0,3)))) →
        ∀ b : Fin 5, e (some (0,b)) = some (0,b)) := by
  let s : Fin 3 → Bool := fun i => decide (label (f (some (i,1))) < label (f (some (i,0))))
  let t : Fin 3 → Bool := fun i => decide (label (f (some (i,3))) < label (f (some (i,2))))
  let e₁ := reorderRoles s t
  let l : Bool := decide (label (f (some (2,4))) < label (f (some (1,4))))
  let e₂ := reorderLobes l
  let g := f ∘ e₁
  have hn (i j : Vertex) (h : i ≠ j) : label (f i) ≠ label (f j) :=
    fun he => h (hf (hlabel he))
  have houter (i : Fin 3) : label (g (some (i,0))) < label (g (some (i,1))) := by
    change label (f (some (i,rolePerm (s i) (t i) 0))) <
      label (f (some (i,rolePerm (s i) (t i) 1)))
    rw [rolePerm_zero,rolePerm_one]
    unfold s
    by_cases hc : label (f (some (i,1))) < label (f (some (i,0)))
    · simp [hc]
    · have hne := hn (some (i,0)) (some (i,1)) (by simp)
      have ht : label (f (some (i,0))) < label (f (some (i,1))) := by omega
      simpa [hc] using ht
  have hshared (i : Fin 3) : label (g (some (i,2))) < label (g (some (i,3))) := by
    change label (f (some (i,rolePerm (s i) (t i) 2))) <
      label (f (some (i,rolePerm (s i) (t i) 3)))
    rw [rolePerm_two,rolePerm_three]
    unfold t
    by_cases hc : label (f (some (i,3))) < label (f (some (i,2)))
    · simp [hc]
    · have hne := hn (some (i,2)) (some (i,3)) (by simp)
      have ht : label (f (some (i,2))) < label (f (some (i,3))) := by omega
      simpa [hc] using ht
  have hroot (i : Fin 3) : g (some (i,4)) = f (some (i,4)) := by
    change f (some (i,rolePerm (s i) (t i) 4)) = _
    rw [rolePerm_four]
  refine ⟨e₂.trans e₁, ?_, rfl, ?_, ?_, ?_⟩
  · intro u v
    exact (reorderRoles_adj s t (e₂ u) (e₂ v)).trans (reorderLobes_adj l u v)
  · change e₁ (e₂ (some (0,4))) = some (0,4)
    rw [reorderLobes_first]
    change some (0,rolePerm (s 0) (t 0) 4) = _
    rw [rolePerm_four]
  · refine ⟨?_,?_,?_⟩
    · intro i
      change label (g (e₂ (some (i,0)))) < label (g (e₂ (some (i,1))))
      exact houter _
    · intro i
      change label (g (e₂ (some (i,2)))) < label (g (e₂ (some (i,3))))
      exact hshared _
    · change label (g (e₂ (some (1,4)))) < label (g (e₂ (some (2,4))))
      rw [reorderLobes_one,reorderLobes_two,hroot,hroot]
      unfold l
      by_cases hc : label (f (some (2,4))) < label (f (some (1,4)))
      · simp [hc]
      · have hne := hn (some (1,4)) (some (2,4)) (by simp)
        have ht : label (f (some (1,4))) < label (f (some (2,4))) := by omega
        simpa [hc] using ht
  · intro h0 h1 b
    change e₁ (e₂ (some (0,b))) = some (0,b)
    rw [reorderLobes_first]
    change some (0,rolePerm (s 0) (t 0) b) = _
    have hs0 : s 0 = false := by
      simp [s,Nat.not_lt_of_ge (Nat.le_of_lt h0)]
    have ht0 : t 0 = false := by
      simp [t,Nat.not_lt_of_ge (Nat.le_of_lt h1)]
    rw [hs0,ht0]
    rfl

def earlierPartner : Vertex → Option Vertex
  | some (i,b) =>
    if b = 1 then some (some (i,0))
    else if b = 3 then some (some (i,2))
    else if i = 2 ∧ b = 4 then some (some (1,4))
    else none
  | none => none

def sortedChoices {A : Type} (all : List A) (label : A → ℕ)
    (p : MaskPartial A) (v : Vertex) : List A :=
  match earlierPartner v with
  | none => all
  | some w => all.filter fun a =>
    p.labels.all fun q => q.1 != w || decide (label q.2 < label a)

theorem partner_order {A : Type} (label : A → ℕ) (f : Vertex → A)
    (hs : SortedLobes label f) (v w : Vertex) (h : earlierPartner v = some w) :
    label (f w) < label (f v) := by
  cases v with
  | none => simp [earlierPartner] at h
  | some p =>
    obtain ⟨i,b⟩ := p
    change (if b = 1 then some (some (i,0)) else if b = 3 then some (some (i,2)) else if i=2 ∧ b=4 then some (some (1,4)) else none) = some w at h
    split at h
    next hb =>
      subst b
      injection h with hw
      subst w
      exact hs.1 i
    next hb =>
      split at h
      next hb' =>
        subst b
        injection h with hw
        subst w
        exact hs.2.1 i
      next hb' =>
        split at h
        next hi =>
          obtain ⟨rfl,rfl⟩ := hi
          injection h with hw
          subst w
          exact hs.2.2
        next => simp at h

theorem sortedChoices_mem {A : Type} [AddCommGroup A]
    (all : List A) (hall : ∀ a, a ∈ all) (label : A → ℕ) (f : Vertex → A)
    (hs : SortedLobes label f) (S : Set A) (q : Partial A) (hq : Restricts q S f)
    (v : Vertex) : f v ∈ sortedChoices all label (encodePartial label q) v := by
  unfold sortedChoices
  cases h : earlierPartner v with
  | none => exact hall _
  | some w =>
    refine List.mem_filter.mpr ⟨hall _, ?_⟩
    simp only [List.all_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, encodePartial]
    intro u hu
    by_cases hw : u.1 = w
    · right
      have he : u.2 = f u.1 := hq.1 u.1 u.2 (by simpa using hu)
      rw [he,hw]
      exact partner_order label f hs v w h
    · exact Or.inl hw

end E34C
