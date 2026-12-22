import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic

namespace E34C

abbrev Binary (r : ℕ) := Fin r → ZMod 2

def Below {r : ℕ} (k : ℕ) (x : Binary r) : Prop :=
  ∀ i, k ≤ i.val → x i = 0

theorem below_mono {r k l : ℕ} {x : Binary r} (h : Below k x) (hkl : k ≤ l) :
    Below l x := fun i hi => h i (hkl.trans hi)

def basisVector {r : ℕ} (k : Fin r) : Binary r :=
  fun i => if i = k then 1 else 0

def swapCoordinates {r : ℕ} (j k : Fin r) : Binary r ≃+ Binary r where
  toFun x i := x (Equiv.swap j k i)
  invFun x i := x (Equiv.swap j k i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp
  map_add' _ _ := rfl

theorem binary_add_self (x : ZMod 2) : x + x = 0 := by
  revert x
  decide

theorem binary_eq_one {x : ZMod 2} (h : x ≠ 0) : x = 1 := by
  revert x
  decide

def shear {r : ℕ} (k : Fin r) (t : Binary r) (ht : t k = 0) : Binary r ≃+ Binary r where
  toFun x i := x i + x k * t i
  invFun x i := x i + x k * t i
  left_inv x := by
    funext i
    simp only [ht, mul_zero, add_zero]
    rw [add_assoc, binary_add_self, add_zero]
  right_inv x := by
    funext i
    simp only [ht, mul_zero, add_zero]
    rw [add_assoc, binary_add_self, add_zero]
  map_add' x y := by
    funext i
    simp only [Pi.add_apply, add_mul]
    ac_rfl

theorem flagStep {r : ℕ} (k : ℕ) (x : Binary r) :
    ∃ e : Binary r ≃+ Binary r, (∀ y, Below k y → e y = y) ∧ Below (k+1) (e x) := by
  classical
  by_cases hx : Below k x
  · exact ⟨AddEquiv.refl _, fun _ _ => rfl, below_mono hx (by omega)⟩
  · have hj : ∃ j : Fin r, k ≤ j.val ∧ x j ≠ 0 := by
      by_contra hn
      apply hx
      intro i hi
      by_contra h
      exact hn ⟨i,hi,h⟩
    obtain ⟨j,hj,hxj⟩ := hj
    have hk : k < r := hj.trans_lt j.isLt
    let i : Fin r := ⟨k,hk⟩
    let s := swapCoordinates j i
    have hsi : (s x) i = 1 := by
      change x (Equiv.swap j i i) = 1
      rw [Equiv.swap_apply_right]
      exact binary_eq_one hxj
    let t := s x - basisVector i
    have ht : t i = 0 := by
      change (s x) i - basisVector i i = 0
      simp [basisVector, hsi]
    let e := s.trans (shear i t ht)
    refine ⟨e, ?_, ?_⟩
    · intro y hy
      have hsfix : s y = y := by
        funext v
        change y (Equiv.swap j i v) = y v
        by_cases hjv : v = j
        · subst v
          rw [Equiv.swap_apply_left, hy i (by rfl), hy j hj]
        · by_cases hiv : v = i
          · subst v
            rw [Equiv.swap_apply_right, hy i (by rfl), hy j hj]
          · rw [Equiv.swap_apply_of_ne_of_ne hjv hiv]
      funext v
      change (s y) v + (s y) i * t v = y v
      simp [hsfix, hy i (by rfl)]
    · have hex : e x = basisVector i := by
        funext v
        change (s x) v + (s x) i * t v = basisVector i v
        rw [hsi, one_mul]
        change (s x) v + ((s x) v - basisVector i v) = _
        rw [← add_sub_assoc, binary_add_self, zero_sub]
        exact (neg_eq_iff_add_eq_zero).mpr (binary_add_self _)
      rw [hex]
      intro v hv
      have hne : v ≠ i := by
        intro he
        subst v
        change k+1 ≤ k at hv
        omega
      simp [basisVector,hne]

theorem normalizeFlagFrom {r : ℕ} (xs : List (Binary r)) (k : ℕ) :
    ∃ e : Binary r ≃+ Binary r, (∀ y, Below k y → e y = y) ∧
      ∀ i : Fin xs.length, Below (k+i.val+1) (e (xs.get i)) := by
  cases xs with
  | nil =>
    refine ⟨AddEquiv.refl _, fun _ _ => rfl, ?_⟩
    intro i
    exact Fin.elim0 i
  | cons x xs =>
    obtain ⟨e,hfix,hx⟩ := flagStep k x
    obtain ⟨g,hgfix,hg⟩ := normalizeFlagFrom (xs.map e) (k+1)
    refine ⟨e.trans g, ?_, ?_⟩
    · intro y hy
      change g (e y) = y
      rw [hfix y hy, hgfix y (below_mono hy (by omega))]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change Below (k+0+1) (g (e x))
        rw [hgfix _ hx]
        exact hx
      · let j' : Fin (xs.map e).length := Fin.cast (by simp) j
        have h := hg j'
        change Below (k+j.val+1+1) (g (e (xs.get j)))
        simpa [j', Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
termination_by xs.length
decreasing_by simp

end E34C
