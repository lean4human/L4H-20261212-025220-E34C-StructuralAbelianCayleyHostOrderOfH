import Bounded
import Mathlib.Data.Nat.Bitwise

namespace E34C

def maskOf {A : Type} (label : A → ℕ) : List A → ℕ
  | [] => 0
  | a :: as => 2^(label a) ||| maskOf label as

theorem maskOf_testBit {A : Type} (label : A → ℕ) (l : List A) (n : ℕ) :
    (maskOf label l).testBit n = true ↔ ∃ a ∈ l, label a = n := by
  induction l with
  | nil => simp [maskOf]
  | cons a l ih =>
    simp only [maskOf, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨b,hb,he⟩)
      · exact ⟨a, Or.inl rfl, h⟩
      · exact ⟨b, Or.inr hb, he⟩
    · rintro ⟨b,hb,he⟩
      rcases hb with rfl | hb
      · exact Or.inl he
      · exact Or.inr ⟨b,hb,he⟩

def checkMaskConnection {A : Type} [AddCommGroup A] [DecidableEq A]
    (vs : List A) (label : A → ℕ) (l : List A) : Bool :=
  let selected := vs.filter (fromSubset label l)
  let mask := maskOf label selected
  let s := fun a => mask.testBit (label a)
  admissibleDegree vs.length selected.length && hasThree vs s

theorem checkMaskConnection_eq {A : Type} [AddCommGroup A] [DecidableEq A]
    (vs : List A) (hvs : ∀ a, a ∈ vs)
    (label : A → ℕ) (hinj : Function.Injective label) (l : List A) :
    checkMaskConnection vs label l = checkConnection vs label l := by
  have heq : (fun a => (maskOf label (vs.filter (fromSubset label l))).testBit (label a)) =
      fromSubset label l := by
    funext a
    apply Bool.eq_iff_iff.mpr
    rw [maskOf_testBit]
    constructor
    · rintro ⟨b,hb,he⟩
      have heq : b = a := hinj he
      subst b
      exact (List.mem_filter.mp hb).2
    · intro ha
      exact ⟨a,List.mem_filter.mpr ⟨hvs a, ha⟩,rfl⟩
  simp only [checkMaskConnection, checkConnection, heq]

theorem exclusion_of_mask_subsets {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (vs : List A) (hvs : ∀ a, a ∈ vs) (hnodup : vs.Nodup)
    (label : A → ℕ) (hinj : Function.Injective label)
    (hcheck : (subsets (connectionReps vs label)).any (checkMaskConnection vs label) = false) :
    ¬ E34CModel.hasCayleyHost A := by
  apply exclusion_of_bounded_subsets vs hvs hnodup label
  rwa [show checkConnection vs label = checkMaskConnection vs label by
    funext l; exact (checkMaskConnection_eq vs hvs label hinj l).symm]

end E34C
