import FlagHost

namespace E34C

theorem flagStepExact {r : ℕ} (k : ℕ) (x : Binary r) :
    ∃ e : Binary r ≃+ Binary r, (∀ y, Below k y → e y = y) ∧
      (Below k (e x) ∨ ∃ i : Fin r, i.val = k ∧ e x = basisVector i) := by
  classical
  by_cases hx : Below k x
  · exact ⟨AddEquiv.refl _, fun _ _ => rfl, Or.inl hx⟩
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
      exact Or.inr ⟨i,rfl,hex⟩

def canonicalVectors {r : ℕ} (all : List (Binary r)) (k : ℕ) : ℕ → List (List (Binary r))
  | 0 => [[]]
  | n+1 =>
    ((all.filter fun x => decide (Below k x)).flatMap fun x =>
       (canonicalVectors all k n).map (List.cons x)) ++
    if h : k < r then
      (canonicalVectors all (k+1) n).map (List.cons (basisVector ⟨k,h⟩))
    else []

theorem basis_below_next {r : ℕ} (i : Fin r) : Below (i.val+1) (basisVector i) := by
  intro j hj
  have hne : j ≠ i := by
    intro h
    subst j
    omega
  simp [basisVector,hne]

theorem normalizeExactFlagFrom {r : ℕ} (all : List (Binary r))
    (hall : ∀ a, a ∈ all) (xs : List (Binary r)) (k : ℕ) :
    ∃ e : Binary r ≃+ Binary r, (∀ y, Below k y → e y = y) ∧
      xs.map e ∈ canonicalVectors all k xs.length := by
  cases xs with
  | nil => exact ⟨AddEquiv.refl _, fun _ _ => rfl, by simp [canonicalVectors]⟩
  | cons x xs =>
    obtain ⟨e,hfix,hx⟩ := flagStepExact k x
    rcases hx with hx | ⟨i,hi,hx⟩
    · obtain ⟨g,hgfix,hg⟩ := normalizeExactFlagFrom all hall (xs.map e) k
      refine ⟨e.trans g, ?_, ?_⟩
      · intro y hy
        change g (e y) = y
        rw [hfix y hy, hgfix y hy]
      · simp only [List.map_cons, List.length_cons, canonicalVectors, List.mem_append]
        left
        rw [List.mem_flatMap]
        refine ⟨e x,List.mem_filter.mpr ⟨hall _, by simpa using hx⟩, ?_⟩
        rw [List.mem_map]
        refine ⟨(xs.map e).map g, ?_, ?_⟩
        · simpa using hg
        · simp [List.map_map, Function.comp_def, hgfix _ hx]
    · obtain ⟨g,hgfix,hg⟩ := normalizeExactFlagFrom all hall (xs.map e) (k+1)
      refine ⟨e.trans g, ?_, ?_⟩
      · intro y hy
        change g (e y) = y
        rw [hfix y hy, hgfix y (below_mono hy (by omega))]
      · simp only [List.map_cons, List.length_cons, canonicalVectors, List.mem_append]
        right
        have hk : k < r := hi ▸ i.isLt
        rw [dite_eq_left hk, List.mem_map]
        refine ⟨(xs.map e).map g, ?_, ?_⟩
        · simpa using hg
        · have hb : Below (k+1) (basisVector i) := hi ▸ basis_below_next i
          have he : i = ⟨k,hk⟩ := Fin.ext hi
          have hfixb := hgfix _ hb
          rw [he] at hfixb
          simp [List.map_map, Function.comp_def, hx, hfixb, he]
termination_by xs.length
decreasing_by all_goals simp

end E34C
