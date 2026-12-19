import Sorted33Base
import CompactTree

namespace E34C.Sorted33
set_option maxRecDepth 10000

abbrev Closed := boundaryClosed 33 diff 20 choices
theorem closeTree (s : MaskPartial ℕ) (b : List (MaskPartial ℕ)) (t : SearchTree)
    (hb : ∀ a ∈ b, Closed a)
    (h : checkTree 33 diff shifts 20 choices (b.map boundaryFrom) 16 s (boundaryFrom s).2 t = true) :
    Closed s :=
  compactTree_sound 33 diff shifts shifts_sound 20 choices choices_bound s b t hb h
end E34C.Sorted33
