import Core
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Prod

open scoped BigOperators
namespace E34C

theorem vertex_degree (u : Vertex) :
    (Finset.univ.filter (E34CModel.hAdj u)).card = 3 := by
  revert u
  decide

theorem adj_irrefl (u : Vertex) : ¬ E34CModel.hAdj u u := by
  revert u
  decide

theorem degree_bound {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (S : Finset A) (hz : 0 ∉ S)
    (f : Vertex → A) (hinj : Function.Injective f)
    (hf : ∀ u v, u ≠ v → (E34CModel.hAdj u v ↔ f u - f v ∈ S)) :
    16 * S.card ≤ 48 + (Fintype.card A - 16) * S.card := by
  classical
  let U : Finset A := Finset.univ.image f
  let X : Finset (Vertex × A) := Finset.univ.product S
  let inside := X.filter (fun p => f p.1 - p.2 ∈ U)
  let outside := X.filter (fun p => f p.1 - p.2 ∉ U)
  have hU : U.card = 16 := by
    rw [Finset.card_image_of_injective _ hinj]
    decide
  have hX : X.card = 16 * S.card := by
    simp [X]
  have hsplit : inside.card + outside.card = X.card :=
    Finset.card_filter_add_card_filter_not _
  have hin : inside.card = 48 := by
    let E : Finset (Vertex × Vertex) :=
      (Finset.univ.product Finset.univ).filter (fun p => E34CModel.hAdj p.1 p.2)
    have hE : E.card = 48 := by
      dsimp [E]
      decide
    rw [← hE]
    symm
    refine Finset.card_bij (fun p _ => (p.1, f p.1 - f p.2)) ?_ ?_ ?_
    · intro p hp
      have hed : E34CModel.hAdj p.1 p.2 := (Finset.mem_filter.mp hp).2
      have hne : p.1 ≠ p.2 := by
        intro h
        rw [h] at hed
        exact adj_irrefl _ hed
      apply Finset.mem_filter.mpr
      constructor
      · simp [X, (hf _ _ hne).mp hed]
      · simp [U]
    · intro p hp q hq heq
      have h1 : p.1 = q.1 := congrArg (fun p => p.1) heq
      have h2 : f p.1 - f p.2 = f q.1 - f q.2 := congrArg (fun p => p.2) heq
      rw [h1] at h2
      exact Prod.ext h1 (hinj (sub_right_inj.mp h2))
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp hp'.2
      have hs : p.2 ∈ S := (Finset.mem_product.mp hp'.1).2
      have he : f p.1 - f v = p.2 := by rw [heq]; abel
      have hne : p.1 ≠ v := by
        intro h
        rw [h, sub_self] at he
        exact hz (he.symm ▸ hs)
      refine ⟨(p.1,v), ?_, ?_⟩
      · simp [E, (hf _ _ hne).mpr (he.symm ▸ hs)]
      · exact Prod.ext rfl he
  have hout : outside.card ≤ (Fintype.card A - 16) * S.card := by
    have hcard : (Finset.univ \ U).card = Fintype.card A - 16 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hU]
    rw [← hcard, ← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun p : Vertex × A => (f p.1 - p.2, p.2)) ?_ ?_
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      exact Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hp'.2⟩,
        (Finset.mem_product.mp hp'.1).2⟩
    · intro p hp q hq heq
      have h1 : f p.1 - p.2 = f q.1 - q.2 := congrArg (fun p => p.1) heq
      have h2 : p.2 = q.2 := congrArg (fun p => p.2) heq
      rw [h2] at h1
      exact Prod.ext (hinj (sub_left_inj.mp h1)) h2
  omega

theorem root_degree_bound {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (S : Finset A) (hz : 0 ∉ S)
    (f : Vertex → A) (hzero : f none = 0) (hinj : Function.Injective f)
    (hf : ∀ u v, u ≠ v → (E34CModel.hAdj u v ↔ f u - f v ∈ S)) :
    S.card + 13 ≤ Fintype.card A := by
  let W : Finset Vertex := Finset.univ.filter (fun u => ¬ E34CModel.hAdj u none)
  have hW : W.card = 13 := by decide
  have himage : (W.image f).card = 13 := by
    rw [Finset.card_image_of_injective _ hinj, hW]
  have hd : Disjoint S (W.image f) := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx'
    have h := (Finset.mem_filter.mp hu).2
    by_cases hune : u = none
    · exact hz (by rwa [hune, hzero] at hx)
    · exact h ((hf u none hune).mpr (by simpa [hzero] using hx))
  rw [← himage, ← Finset.card_union_of_disjoint hd]
  exact Finset.card_le_univ _

end E34C
