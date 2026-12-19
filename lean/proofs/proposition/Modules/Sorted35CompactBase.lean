import Sorted35Base
import CompactTree

namespace E34C.Sorted35
set_option maxRecDepth 10000

abbrev Closed := boundaryClosed 35 diff 22 choices
theorem closeTree (s : MaskPartial ℕ) (b : List (MaskPartial ℕ)) (t : SearchTree)
    (hb : ∀ a ∈ b, Closed a)
    (h : checkTree 35 diff shifts 22 choices (b.map boundaryFrom) 16 s (boundaryFrom s).2 t = true) :
    Closed s :=
  compactTree_sound 35 diff shifts shifts_sound 22 choices choices_bound s b t hb h
end E34C.Sorted35
