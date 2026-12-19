import CanonicalShapes
import Core

namespace E34C

theorem reduce_to_standard
    (hcases : ∀ l ∈ standardShapes, ¬ E34CModel.hasCayleyHost (FactorGroup l)) :
    E34CModel.target := by
  intro A _ _ hlow hhigh h
  obtain ⟨l,hl,⟨e⟩⟩ := finite_abelian_standard A hlow hhigh
  exact hcases l hl (transport e h)

end E34C
