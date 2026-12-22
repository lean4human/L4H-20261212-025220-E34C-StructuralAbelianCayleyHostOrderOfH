import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Fintype.BigOperators

open scoped DirectSum BigOperators

namespace E34C

theorem finite_abelian_product (A : Type) [AddCommGroup A] [Finite A] :
    ∃ (ι : Type) (_ : Fintype ι) (n : ι → ℕ),
      (∀ i, 1 < n i) ∧
      Nat.card A = ∏ i, n i ∧
      Nonempty (A ≃+ (∀ i, ZMod (n i))) := by
  classical
  obtain ⟨ι, inst, n, h, ⟨e⟩⟩ :=
    AddCommGroup.equiv_directSum_zmod_of_finite' A
  let : ∀ i, NeZero (n i) := fun i => ⟨by have := h i; omega⟩
  let e' : (⨁ i, ZMod (n i)) ≃+ (∀ i, ZMod (n i)) :=
    { DFinsupp.equivFunOnFintype with map_add' := by intros; rfl }
  let f := e.trans e'
  refine ⟨ι, inst, n, h, ?_, ⟨f⟩⟩
  rw [Nat.card_congr f.toEquiv, Nat.card_eq_fintype_card, Fintype.card_pi]
  simp only [ZMod.card]

theorem finite_abelian_fin_product (A : Type) [AddCommGroup A] [Finite A] :
    ∃ k : ℕ, ∃ n : Fin k → ℕ,
      (∀ i, 1 < n i) ∧ Nat.card A = ∏ i, n i ∧
      Nonempty (A ≃+ (∀ i, ZMod (n i))) := by
  classical
  obtain ⟨ι, inst, n, h, hc, ⟨e⟩⟩ := finite_abelian_product A
  let g := Fintype.equivFin ι
  let e' : (∀ i, ZMod (n i)) ≃+ (∀ i, ZMod (n (g.symm i))) :=
    { Equiv.piCongrLeft' _ g with map_add' := by intros; rfl }
  refine ⟨Fintype.card ι, n ∘ g.symm, fun i => h _, ?_, ⟨e.trans e'⟩⟩
  rw [hc]
  exact Fintype.prod_equiv g n (n ∘ g.symm) (by simp)

theorem factor_count_bound {k : ℕ} (n : Fin k → ℕ)
    (h : ∀ i, 1 < n i) (hc : (∏ i, n i) < 36) : k ≤ 5 := by
  have hprod : (∏ _i : Fin k, (2 : ℕ)) ≤ ∏ i, n i :=
    Finset.prod_le_prod (fun i _ => h i)
  simp at hprod
  by_contra hn
  have h6 : 6 ≤ k := by omega
  have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h6
  norm_num at hpow
  omega

def factorLists : ℕ → ℕ → List (List ℕ)
  | 0, n => if n = 1 then [[]] else []
  | fuel+1, n =>
      if n = 1 then [[]] else
        (List.range (n+1)).flatMap (fun a =>
          if 1 < a ∧ a ∣ n then
            (factorLists fuel (n/a)).map (fun l => a :: l)
          else [])

theorem factorLists_complete (fuel : ℕ) (l : List ℕ)
    (hlen : l.length ≤ fuel) (h : ∀ a ∈ l, 1 < a) :
    l ∈ factorLists fuel l.prod := by
  induction fuel generalizing l with
  | zero =>
    cases l with
    | nil => simp [factorLists]
    | cons a l => simp at hlen
  | succ fuel ih =>
    cases l with
    | nil => simp [factorLists]
    | cons a l =>
      have ha : 1 < a := h a (by simp)
      have hl : ∀ b ∈ l, 1 < b := fun b hb => h b (by simp [hb])
      have hpos : 0 < l.prod := by
        exact List.prod_pos (fun b hb => by have := hl b hb; omega)
      have hdiv : a ∣ a * l.prod := dvd_mul_right _ _
      have hle : a ≤ a * l.prod := Nat.le_mul_of_pos_right a hpos
      have hne : a * l.prod ≠ 1 := by
        intro he
        omega
      rw [List.prod_cons, factorLists, ite_eq_right hne, List.mem_flatMap]
      refine ⟨a, List.mem_range.mpr (by omega), ?_⟩
      rw [ite_eq_left ⟨ha, hdiv⟩, Nat.mul_div_cancel_left _ (by omega)]
      exact List.mem_map.mpr ⟨l, ih l (by simpa using hlen) hl, rfl⟩

abbrev FactorGroup (l : List ℕ) := ∀ i : Fin l.length, ZMod (l.get i)

theorem finite_abelian_factorLists (A : Type) [AddCommGroup A] [Finite A]
    (hc : Nat.card A < 36) :
    ∃ l ∈ factorLists 5 (Nat.card A), Nonempty (A ≃+ FactorGroup l) := by
  obtain ⟨k, n, hn, hp, ⟨e⟩⟩ := finite_abelian_fin_product A
  have hk : k ≤ 5 := factor_count_bound n hn (hp ▸ hc)
  let l := List.ofFn n
  have hl : l.length = k := List.length_ofFn
  have hlprod : l.prod = Nat.card A := by
    rw [hp]
    exact List.prod_ofFn
  have hm : l ∈ factorLists 5 (Nat.card A) := by
    rw [← hlprod]
    apply factorLists_complete
    · omega
    · intro a ha
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      exact hn i
  let g : Fin k ≃ Fin l.length := finCongr hl.symm
  let e₁ : (∀ i, ZMod (n i)) ≃+ (∀ i : Fin l.length, ZMod (n (g.symm i))) :=
    { Equiv.piCongrLeft' _ g with map_add' := by intros; rfl }
  have heq : ∀ i : Fin l.length, n (g.symm i) = l.get i := by
    intro i
    simp [l, g]
    congr 1
  let e₂ : (∀ i : Fin l.length, ZMod (n (g.symm i))) ≃+ FactorGroup l :=
    AddEquiv.piCongrRight fun i => by rw [heq]
  exact ⟨l, hm, ⟨e.trans (e₁.trans e₂)⟩⟩

end E34C
