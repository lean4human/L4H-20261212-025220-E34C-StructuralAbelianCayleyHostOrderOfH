import Sorted30Base
import CompactTree

namespace E34C.Sorted30
set_option maxRecDepth 10000

abbrev Closed := boundaryClosed 30 diff 17 choices
theorem closeTree (s : MaskPartial ℕ) (b : List (MaskPartial ℕ)) (t : SearchTree)
    (hb : ∀ a ∈ b, Closed a)
    (h : checkTree 30 diff shifts 17 choices (b.map boundaryFrom) 16 s (boundaryFrom s).2 t = true) :
    Closed s :=
  compactTree_sound 30 diff shifts shifts_sound 17 choices choices_bound s b t hb h
end E34C.Sorted30
