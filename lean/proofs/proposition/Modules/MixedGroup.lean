import NumericAutos
import Mathlib.Data.ZMod.Basic

namespace E34C

abbrev MixedGroup (factors : List ℕ) := ∀ i : Fin factors.length, ZMod (factors.get i)

def mixedWeight (factors : List ℕ) (i : ℕ) : ℕ :=
  (factors.drop (i+1)).prod

def mixedCode (factors : List ℕ) (a : MixedGroup factors) : ℕ :=
  (List.finRange factors.length).foldr
    (fun i acc => (a i).val * mixedWeight factors i.val + acc) 0

def mixedDecode (factors : List ℕ) (a : ℕ) : MixedGroup factors :=
  fun i => ((a / mixedWeight factors i.val) % factors.get i : ℕ)

def mixedValues (factors : List ℕ) : List (MixedGroup factors) :=
  (List.range factors.prod).map (mixedDecode factors)

def mixedDiff (factors : List ℕ) (a b : ℕ) : ℕ :=
  (List.finRange factors.length).foldr (fun i acc =>
    let m := factors.get i
    let w := mixedWeight factors i.val
    let u := (a / w) % m
    let v := (b / w) % m
    ((u + m - v) % m) * w + acc) 0

theorem factor_pos_neZero (factors : List ℕ) (h : ∀ a ∈ factors, 0 < a)
    (i : Fin factors.length) : NeZero (factors.get i) :=
  ⟨Nat.ne_of_gt (h _ (List.get_mem _ _))⟩

end E34C
