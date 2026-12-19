import Sorted14x2Base
import CompactTree

namespace E34C.Sorted14x2
set_option maxRecDepth 10000

abbrev Closed := boundaryClosed 28 diff 12 choices
theorem closeTree (s : MaskPartial ℕ) (b : List (MaskPartial ℕ)) (t : SearchTree)
    (hb : ∀ a ∈ b, Closed a)
    (h : checkTree 28 diff shifts 12 choices (b.map boundaryFrom) 16 s (boundaryFrom s).2 t = true) :
    Closed s :=
  compactTree_sound 28 diff shifts shifts_sound 12 choices choices_bound s b t hb h
end E34C.Sorted14x2
