import Sorted12x2Base
import CompactTree

namespace E34C.Sorted12x2
set_option maxRecDepth 10000

abbrev Closed := boundaryClosed 24 diff 6 choices
theorem closeTree (s : MaskPartial ℕ) (b : List (MaskPartial ℕ)) (t : SearchTree)
    (hb : ∀ a ∈ b, Closed a)
    (h : checkTree 24 diff shifts 6 choices (b.map boundaryFrom) 16 s (boundaryFrom s).2 t = true) :
    Closed s :=
  compactTree_sound 24 diff shifts shifts_sound 6 choices choices_bound s b t hb h
end E34C.Sorted12x2
