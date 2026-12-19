import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel

/-- The central vertex is none. Each of the three copies has four original
vertices and the subdivision vertex numbered four. The subdivided edge
has endpoints zero and one. -/
def E34CModel.hAdj :
    Option (Fin 3 × Fin 5) → Option (Fin 3 × Fin 5) → Prop
  | none, none => False
  | none, some (_, b) => b = 4
  | some (_, a), none => a = 4
  | some (i, a), some (j, b) =>
      i = j ∧
        ((a = 4 ∧ (b = 0 ∨ b = 1)) ∨
         (b = 4 ∧ (a = 0 ∨ a = 1)) ∨
         (a ≠ 4 ∧ b ≠ 4 ∧ a ≠ b ∧
          ¬ ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0))))

/-- An induced abelian Cayley embedding with a symmetric, zero-free
connection set. -/
def E34CModel.hasCayleyHost (A : Type) [AddCommGroup A] : Prop :=
  ∃ S : Set A, 0 ∉ S ∧ (∀ s ∈ S, -s ∈ S) ∧
    ∃ f : Option (Fin 3 × Fin 5) → A, Function.Injective f ∧
      ∀ u v, u ≠ v → (E34CModel.hAdj u v ↔ f u - f v ∈ S)

/-- Problem 2 asks for a structural explanation of the exclusion of the
host orders left by the computer-free lower bound and the explicit host. -/
def E34CModel.target : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Finite A],
    24 ≤ Nat.card A → Nat.card A < 36 → ¬ E34CModel.hasCayleyHost A


namespace E34C

abbrev Vertex := Option (Fin 3 × Fin 5)

/-- All edge differences must be distinct from all nonedge differences. -/
def Consistent {A : Type*} [AddCommGroup A] (f : Vertex → A) : Prop :=
  ∀ u v x y : Vertex, u ≠ v → x ≠ y →
    E34CModel.hAdj u v → ¬ E34CModel.hAdj x y →
    f u - f v ≠ f x - f y

theorem consistent_of_embedding {A : Type*} [AddCommGroup A]
    {S : Set A} {f : Vertex → A}
    (hf : ∀ u v, u ≠ v → (E34CModel.hAdj u v ↔ f u - f v ∈ S)) :
    Consistent f := by
  intro u v x y huv hxy he hn heq
  exact hn ((hf x y hxy).2 (heq ▸ (hf u v huv).1 he))

instance adjDecidable (u v : Vertex) : Decidable (E34CModel.hAdj u v) := by
  cases u <;> cases v <;> unfold E34CModel.hAdj <;> infer_instance

theorem adj_symm (u v : Vertex) :
    E34CModel.hAdj u v ↔ E34CModel.hAdj v u := by
  revert u v
  decide

theorem host_of_consistent {A : Type} [AddCommGroup A]
    (f : Vertex → A) (hinj : Function.Injective f) (hf : Consistent f) :
    E34CModel.hasCayleyHost A := by
  let S : Set A := {s | ∃ u v : Vertex, u ≠ v ∧
    E34CModel.hAdj u v ∧ f u - f v = s}
  refine ⟨S, ?_, ?_, f, hinj, ?_⟩
  · rintro ⟨u, v, huv, _, heq⟩
    exact huv (hinj (sub_eq_zero.mp heq))
  · rintro s ⟨u, v, huv, h, rfl⟩
    exact ⟨v, u, Ne.symm huv, (adj_symm u v).1 h, by abel⟩
  · intro u v huv
    constructor
    · intro h
      exact ⟨u, v, huv, h, rfl⟩
    · rintro ⟨x, y, hxy, h, heq⟩
      by_contra hn
      exact hf x y u v hxy huv h hn heq

theorem host_has_normalized_embedding {A : Type} [AddCommGroup A]
    (h : E34CModel.hasCayleyHost A) :
    ∃ S : Set A, 0 ∉ S ∧ (∀ s ∈ S, -s ∈ S) ∧
      ∃ f : Vertex → A, f none = 0 ∧ Function.Injective f ∧
        ∀ u v, u ≠ v → (E34CModel.hAdj u v ↔ f u - f v ∈ S) := by
  obtain ⟨S, hz, hs, f, hinj, hf⟩ := h
  refine ⟨S, hz, hs, (fun u => f u - f none), sub_self _, ?_, ?_⟩
  · intro u v huv
    exact hinj (sub_left_inj.mp huv)
  · intro u v huv
    rw [show f u - f none - (f v - f none) = f u - f v by abel]
    exact hf u v huv

theorem transport {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (h : E34CModel.hasCayleyHost A) :
    E34CModel.hasCayleyHost B := by
  obtain ⟨S, hz, hs, f, hinj, hf⟩ := h
  refine ⟨e.symm ⁻¹' S, ?_, ?_, e ∘ f, e.injective.comp hinj, ?_⟩
  · simpa using hz
  · intro s hmem
    change e.symm (-s) ∈ S
    rw [map_neg]
    exact hs _ hmem
  · intro u v huv
    change E34CModel.hAdj u v ↔ e.symm (e (f u) - e (f v)) ∈ S
    simpa only [map_sub, AddEquiv.symm_apply_apply] using hf u v huv

def RootedLobe {A : Type*} [AddCommGroup A] (S : Set A)
    (g : Fin 5 → A) : Prop :=
  Function.Injective g ∧ (∀ i, g i ≠ 0) ∧ (∀ i, g i ∈ S ↔ i = 4) ∧
    ∀ i j, i ≠ j →
      (E34CModel.hAdj (some (0, i)) (some (0, j)) ↔ g i - g j ∈ S)

def Compatible {A : Type*} [AddCommGroup A] (S : Set A)
    (g h : Fin 5 → A) : Prop :=
  ∀ i j, g i ≠ h j ∧ g i - h j ∉ S

theorem host_has_three_lobes {A : Type} [AddCommGroup A]
    (h : E34CModel.hasCayleyHost A) :
    ∃ S : Set A, 0 ∉ S ∧ (∀ s ∈ S, -s ∈ S) ∧
      ∃ g : Fin 3 → Fin 5 → A,
        (∀ i, RootedLobe S (g i)) ∧
        (∀ i j, i ≠ j → Compatible S (g i) (g j)) := by
  obtain ⟨S, hz, hs, f, hzero, hinj, hf⟩ := host_has_normalized_embedding h
  refine ⟨S, hz, hs, (fun i j => f (some (i, j))), ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b heq
      have h := hinj heq
      simpa using h
    · intro a ha
      have h := hinj (ha.trans hzero.symm)
      cases h
    · intro a
      have h := hf (some (i, a)) none (by simp)
      simpa [E34CModel.hAdj, hzero] using h.symm
    · intro a b hab
      have h := hf (some (i, a)) (some (i, b)) (by simpa)
      simpa [E34CModel.hAdj] using h
  · intro i j hij a b
    have huv : (some (i, a) : Vertex) ≠ some (j, b) := by
      simp [hij]
    exact ⟨fun h => huv (hinj h), fun h => by
      have h' := (hf _ _ huv).2 h
      exact hij h'.1⟩

end E34C
