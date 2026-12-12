import Mathlib

/-- The central vertex is none. Each of the three copies has four original
vertices and the subdivision vertex numbered four. The subdivided edge
has endpoints zero and one. -/
def fokamSouopBitjokaHAdj :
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
def fokamSouopBitjokaHHasCayleyHost (A : Type) [AddCommGroup A] : Prop :=
  ∃ S : Set A, 0 ∉ S ∧ (∀ s ∈ S, -s ∈ S) ∧
    ∃ f : Option (Fin 3 × Fin 5) → A, Function.Injective f ∧
      ∀ u v, u ≠ v → (fokamSouopBitjokaHAdj u v ↔ f u - f v ∈ S)

/-- Problem 2 asks for a structural explanation of the exclusion of the
host orders left by the computer-free lower bound and the explicit host. -/
def wishpool_target_prop : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Finite A],
    24 ≤ Nat.card A → Nat.card A < 36 → ¬ fokamSouopBitjokaHHasCayleyHost A
