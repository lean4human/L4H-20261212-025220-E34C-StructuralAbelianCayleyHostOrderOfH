import Sorted8x2x2Base
import CompactTree

namespace E34C.Sorted8x2x2
set_option maxRecDepth 10000

abbrev Closed := boundaryClosed 32 diff 19 choices
theorem closeTree (s : MaskPartial ℕ) (b : List (MaskPartial ℕ)) (t : SearchTree)
    (hb : ∀ a ∈ b, Closed a)
    (h : checkTree 32 diff shifts 19 choices (b.map boundaryFrom) 16 s (boundaryFrom s).2 t = true) :
    Closed s :=
  compactTree_sound 32 diff shifts shifts_sound 19 choices choices_bound s b t hb h
end E34C.Sorted8x2x2
