import TreeCertificate

namespace E34C

def stateFrom (reverseLabels : List ℕ) (positive negative : ℕ) : MaskPartial ℕ :=
  ⟨((none :: rootedOrder).take reverseLabels.length).reverse.zip reverseLabels,
    positive, negative⟩

def boundaryFrom (s : MaskPartial ℕ) : Boundary :=
  (s, rootedOrder.drop (s.labels.length - 1))

def boundaryClosed (n : ℕ) (diff : ℕ → ℕ → ℕ) (cap : ℕ)
    (choices : MaskPartial ℕ → Vertex → List ℕ) (s : MaskPartial ℕ) : Prop :=
  encodedSearch (List.range n) diff cap choices s (boundaryFrom s).2 = false

theorem compactTree_sound (n : ℕ) (diff : ℕ → ℕ → ℕ) (rules : ℕ → List ShiftRule)
    (ht : ∀ a y : Fin n, translatedSources (rules y) a = [diff a y])
    (cap : ℕ) (choices : MaskPartial ℕ → Vertex → List ℕ)
    (hchoices : ∀ p v a, a ∈ choices p v → a<n)
    (s : MaskPartial ℕ) (boundary : List (MaskPartial ℕ)) (t : SearchTree)
    (hb : ∀ b ∈ boundary, boundaryClosed n diff cap choices b)
    (h : checkTree n diff rules cap choices (boundary.map boundaryFrom) 16 s
      (boundaryFrom s).2 t = true) :
    boundaryClosed n diff cap choices s := by
  apply checkTree_sound n diff rules ht cap choices hchoices (boundary.map boundaryFrom) ?_ 16 s
    (boundaryFrom s).2 t h
  intro b hm
  obtain ⟨b,hb',rfl⟩ := List.mem_map.mp hm
  exact hb b hb'

end E34C
