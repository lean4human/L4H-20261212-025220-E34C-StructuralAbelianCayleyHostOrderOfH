import Mixed26PackedBase
import CompactTree

namespace E34C.Mixed26
set_option maxRecDepth 10000

abbrev Closed := boundaryClosed 26 diff 8 choices
theorem closeTree (s : MaskPartial ℕ) (b : List (MaskPartial ℕ)) (t : SearchTree)
    (hb : ∀ a ∈ b, Closed a)
    (h : checkTree 26 diff shifts 8 choices (b.map boundaryFrom) 16 s (boundaryFrom s).2 t = true) :
    Closed s :=
  compactTree_sound 26 diff shifts shifts_sound 8 choices choices_bound s b t hb h
end E34C.Mixed26
