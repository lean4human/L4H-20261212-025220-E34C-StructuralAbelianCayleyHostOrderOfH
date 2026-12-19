import Connections
import Degree

namespace E34C

def admissibleDegree (n d : ℕ) : Bool :=
  decide (16*d ≤ 48 + (n-16)*d ∧ d + 13 ≤ n)

def checkConnection {A : Type} [AddCommGroup A] [DecidableEq A]
    (vs : List A) (label : A → ℕ) (l : List A) : Bool :=
  let s := fromSubset label l
  admissibleDegree vs.length (vs.filter s).length && hasThree vs s

theorem exclusion_of_bounded_subsets {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (vs : List A) (hvs : ∀ a, a ∈ vs) (hnodup : vs.Nodup) (label : A → ℕ)
    (hcheck : (subsets (connectionReps vs label)).any (checkConnection vs label) = false) :
    ¬ E34CModel.hasCayleyHost A := by
  intro h
  obtain ⟨S,hz,hs,f,hzero,hinj,hf⟩ := host_has_normalized_embedding h
  obtain ⟨l,hl,hm⟩ := represent_connection vs hvs label S hz hs
  let SS : Finset A := (vs.filter (fromSubset label l)).toFinset
  have hSS (a : A) : a ∈ SS ↔ a ∈ S := by
    simp [SS, hvs, hm]
  have hz' : 0 ∉ SS := fun hh => hz ((hSS _).mp hh)
  have hf' (u v : Vertex) (hne : u ≠ v) :
      E34CModel.hAdj u v ↔ f u - f v ∈ SS :=
    (hf u v hne).trans (hSS _).symm
  have hbound := degree_bound SS hz' f hinj hf'
  have hroot := root_degree_bound SS hz' f hzero hinj hf'
  have hcardS : SS.card = (vs.filter (fromSubset label l)).length :=
    List.toFinset_card_of_nodup (hnodup.filter _)
  have hcardV : Fintype.card A = vs.length := by
    have heq : vs.toFinset = Finset.univ := by
      ext a
      simp [hvs]
    rw [← Finset.card_univ, ← heq, List.toFinset_card_of_nodup hnodup]
  rw [hcardV, hcardS] at hbound hroot
  have hdeg : admissibleDegree vs.length (vs.filter (fromSubset label l)).length = true := by
    simp [admissibleDegree, hbound, hroot]
  -- The three lobes can be taken from f, with the same S.
  have hthree : hasThree vs (fromSubset label l) = true := by
    let g : Fin 3 → Fin 5 → A := fun i j => f (some (i,j))
    have hg : ∀ i, RootedLobe S (g i) := by
      intro i
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro a b heq
        have h := hinj heq
        simpa [g] using h
      · intro a ha
        have h := hinj (ha.trans hzero.symm)
        cases h
      · intro a
        have h := hf (some (i, a)) none (by simp)
        simpa [g, E34CModel.hAdj, hzero] using h.symm
      · intro a b hab
        have h := hf (some (i, a)) (some (i, b)) (by simpa)
        simpa [g, E34CModel.hAdj] using h
    have hc : ∀ i j, i ≠ j → Compatible S (g i) (g j) := by
      intro i j hij a b
      have huv : (some (i, a) : Vertex) ≠ some (j, b) := by simp [hij]
      exact ⟨fun h => huv (hinj h), fun h => by
        have h' := (hf _ _ huv).2 h
        exact hij h'.1⟩
    exact hasThree_of_lobes vs hvs _ S hm g hg hc
  have hc := List.any_eq_false.mp hcheck l hl
  simp [checkConnection, hdeg, hthree] at hc

end E34C
