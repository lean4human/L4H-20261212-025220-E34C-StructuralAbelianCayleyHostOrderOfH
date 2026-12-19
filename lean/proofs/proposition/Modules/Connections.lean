import Lobes

namespace E34C

def subsets {A : Type} : List A → List (List A)
  | [] => [[]]
  | a :: as => let ss := subsets as; ss ++ ss.map (List.cons a)

theorem filter_mem_subsets {A : Type} (l : List A) (p : A → Bool) :
    l.filter p ∈ subsets l := by
  induction l with
  | nil => simp [subsets]
  | cons a as ih =>
    simp only [List.filter_cons, subsets, List.mem_append, List.mem_map]
    split
    next => exact Or.inr ⟨_, ih, rfl⟩
    next => exact Or.inl ih

def inverseRepresentative {A : Type} [AddCommGroup A] (label : A → ℕ) (a : A) : A :=
  if label a ≤ label (-a) then a else -a

def connectionReps {A : Type} [AddCommGroup A] [DecidableEq A]
    (vs : List A) (label : A → ℕ) : List A :=
  ((vs.filter (fun a => a != 0)).map (inverseRepresentative label)).eraseDups

def fromSubset {A : Type} [AddCommGroup A] [DecidableEq A]
    (label : A → ℕ) (l : List A) (a : A) : Bool :=
  l.contains (inverseRepresentative label a)

theorem representative_mem_iff {A : Type} [AddCommGroup A] (label : A → ℕ)
    (S : Set A) (hs : ∀ s ∈ S, -s ∈ S) (a : A) :
    inverseRepresentative label a ∈ S ↔ a ∈ S := by
  unfold inverseRepresentative
  split
  · rfl
  · constructor
    · intro h
      simpa using hs _ h
    · exact hs _

theorem represent_connection {A : Type} [AddCommGroup A] [DecidableEq A]
    (vs : List A) (hvs : ∀ a, a ∈ vs) (label : A → ℕ)
    (S : Set A) (hz : 0 ∉ S) (hs : ∀ s ∈ S, -s ∈ S) :
    ∃ l ∈ subsets (connectionReps vs label),
      ∀ a, fromSubset label l a = true ↔ a ∈ S := by
  classical
  let p : A → Bool := fun a => decide (a ∈ S)
  refine ⟨(connectionReps vs label).filter p, filter_mem_subsets _ _, ?_⟩
  intro a
  simp only [fromSubset, List.contains_eq_mem, decide_eq_true_eq, List.mem_filter, p]
  constructor
  · intro h
    exact (representative_mem_iff label S hs a).mp h.2
  · intro h
    have ha : a ≠ 0 := fun he => hz (he ▸ h)
    refine ⟨?_, (representative_mem_iff label S hs a).mpr h⟩
    simp only [connectionReps, List.mem_eraseDups, List.mem_map, List.mem_filter, bne_iff_ne]
    exact ⟨a, ⟨hvs a, ha⟩, rfl⟩

theorem exclusion_of_subsets {A : Type} [AddCommGroup A] [DecidableEq A]
    (vs : List A) (hvs : ∀ a, a ∈ vs) (label : A → ℕ)
    (hcheck : (subsets (connectionReps vs label)).any (fun l => hasThree vs (fromSubset label l)) = false) :
    ¬ E34CModel.hasCayleyHost A := by
  intro h
  obtain ⟨S,hz,hs,g,hg,hc⟩ := host_has_three_lobes h
  obtain ⟨l,hl,hm⟩ := represent_connection vs hvs label S hz hs
  have hh := hasThree_of_lobes vs hvs _ S hm g hg hc
  have hfalse := List.any_eq_false.mp hcheck l hl
  rw [hh] at hfalse
  contradiction

end E34C
