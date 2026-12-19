import Sorted31Base
import CompactTree

namespace E34C.Sorted31
set_option maxRecDepth 10000

abbrev Closed := boundaryClosed 31 diff 18 choices
theorem closeTree (s : MaskPartial ℕ) (b : List (MaskPartial ℕ)) (t : SearchTree)
    (hb : ∀ a ∈ b, Closed a)
    (h : checkTree 31 diff shifts 18 choices (b.map boundaryFrom) 16 s (boundaryFrom s).2 t = true) :
    Closed s :=
  compactTree_sound 31 diff shifts shifts_sound 18 choices choices_bound s b t hb h
end E34C.Sorted31
