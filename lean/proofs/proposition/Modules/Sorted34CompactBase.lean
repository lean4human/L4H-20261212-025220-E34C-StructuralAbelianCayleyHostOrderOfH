import Sorted34Base
import CompactTree

namespace E34C.Sorted34
set_option maxRecDepth 10000

abbrev Closed := boundaryClosed 34 diff 21 choices
theorem closeTree (s : MaskPartial ℕ) (b : List (MaskPartial ℕ)) (t : SearchTree)
    (hb : ∀ a ∈ b, Closed a)
    (h : checkTree 34 diff shifts 21 choices (b.map boundaryFrom) 16 s (boundaryFrom s).2 t = true) :
    Closed s :=
  compactTree_sound 34 diff shifts shifts_sound 21 choices choices_bound s b t hb h
end E34C.Sorted34
