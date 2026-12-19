import Sorted29Base
import CompactTree

namespace E34C.Sorted29
set_option maxRecDepth 10000

abbrev Closed := boundaryClosed 29 diff 16 choices
theorem closeTree (s : MaskPartial ℕ) (b : List (MaskPartial ℕ)) (t : SearchTree)
    (hb : ∀ a ∈ b, Closed a)
    (h : checkTree 29 diff shifts 16 choices (b.map boundaryFrom) 16 s (boundaryFrom s).2 t = true) :
    Closed s :=
  compactTree_sound 29 diff shifts shifts_sound 16 choices choices_bound s b t hb h
end E34C.Sorted29
