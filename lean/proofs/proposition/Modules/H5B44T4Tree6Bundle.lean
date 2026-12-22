import H5B44T4Tree0Bundle

namespace E34C.High1x5
namespace H5B44T4Defs
def state72 : MaskPartial ℕ := ⟨[(some (1, 1), 25), (some (1, 0), 30), (some (1, 4), 10), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 1610794, 4282543060⟩
theorem tree72 : encodedSearch all diff 19 choices state72 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state72 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state73 : MaskPartial ℕ := ⟨[(some (1, 1), 26), (some (1, 0), 30), (some (1, 4), 10), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 1152042, 4282674132⟩
theorem tree73 : encodedSearch all diff 19 choices state73 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state73 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state74 : MaskPartial ℕ := ⟨[(some (1, 0), 30), (some (1, 4), 10), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 1086506, 3594546132⟩
theorem tree74 : encodedSearch all diff 19 choices state74 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_local all diff 19 choices state74 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  rw [show encodedValidChoices all diff 19 choices state74 (some (1, 1)) = [23, 24, 25, 26] by decide]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state70 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree70
  · change encodedSearch all diff 19 choices state71 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree71
  · change encodedSearch all diff 19 choices state72 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree72
  · change encodedSearch all diff 19 choices state73 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree73
def state75 : MaskPartial ℕ := ⟨[(some (1, 1), 22), (some (1, 0), 31), (some (1, 4), 10), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 270570538, 3923143636⟩
theorem tree75 : encodedSearch all diff 19 choices state75 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state75 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state76 : MaskPartial ℕ := ⟨[(some (1, 1), 24), (some (1, 0), 31), (some (1, 4), 10), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 2397226, 4286671828⟩
theorem tree76 : encodedSearch all diff 19 choices state76 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state76 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state77 : MaskPartial ℕ := ⟨[(some (1, 1), 25), (some (1, 0), 31), (some (1, 4), 10), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 2659370, 3951193044⟩
theorem tree77 : encodedSearch all diff 19 choices state77 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state77 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state78 : MaskPartial ℕ := ⟨[(some (1, 1), 27), (some (1, 0), 31), (some (1, 4), 10), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 2266154, 4287130580⟩
theorem tree78 : encodedSearch all diff 19 choices state78 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state78 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state79 : MaskPartial ℕ := ⟨[(some (1, 0), 31), (some (1, 4), 10), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 2135082, 3917507540⟩
theorem tree79 : encodedSearch all diff 19 choices state79 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_local all diff 19 choices state79 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  rw [show encodedValidChoices all diff 19 choices state79 (some (1, 1)) = [22, 24, 25, 27] by decide]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state75 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree75
  · change encodedSearch all diff 19 choices state76 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree76
  · change encodedSearch all diff 19 choices state77 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree77
  · change encodedSearch all diff 19 choices state78 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree78
def state80 : MaskPartial ℕ := ⟨[(some (1, 4), 10), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 37930, 27604⟩
theorem tree80 : encodedSearch all diff 19 choices state80 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_local all diff 19 choices state80 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  rw [show encodedValidChoices all diff 19 choices state80 (some (1, 0)) = [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] by decide]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state4 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree4
  · change encodedSearch all diff 19 choices state9 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree9
  · change encodedSearch all diff 19 choices state14 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree14
  · change encodedSearch all diff 19 choices state19 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree19
  · change encodedSearch all diff 19 choices state24 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree24
  · change encodedSearch all diff 19 choices state29 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree29
  · change encodedSearch all diff 19 choices state34 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree34
  · change encodedSearch all diff 19 choices state39 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree39
  · change encodedSearch all diff 19 choices state44 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree44
  · change encodedSearch all diff 19 choices state49 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree49
  · change encodedSearch all diff 19 choices state54 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree54
  · change encodedSearch all diff 19 choices state59 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree59
  · change encodedSearch all diff 19 choices state64 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree64
  · change encodedSearch all diff 19 choices state69 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree69
  · change encodedSearch all diff 19 choices state74 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree74
  · change encodedSearch all diff 19 choices state79 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree79
def state81 : MaskPartial ℕ := ⟨[(some (1, 1), 18), (some (1, 0), 16), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 1342215210, 100625364⟩
theorem tree81 : encodedSearch all diff 19 choices state81 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state81 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state82 : MaskPartial ℕ := ⟨[(some (1, 1), 22), (some (1, 0), 16), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 335582250, 1104636884⟩
theorem tree82 : encodedSearch all diff 19 choices state82 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state82 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state83 : MaskPartial ℕ := ⟨[(some (1, 1), 23), (some (1, 0), 16), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 402691114, 2181000148⟩
theorem tree83 : encodedSearch all diff 19 choices state83 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state83 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
end H5B44T4Defs
end E34C.High1x5

namespace E34C.High1x5
namespace H5B44T4Defs
def state84 : MaskPartial ℕ := ⟨[(some (1, 1), 25), (some (1, 0), 16), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 270570538, 1805085652⟩
theorem tree84 : encodedSearch all diff 19 choices state84 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state84 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state85 : MaskPartial ℕ := ⟨[(some (1, 0), 16), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 268473386, 26700756⟩
theorem tree85 : encodedSearch all diff 19 choices state85 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_local all diff 19 choices state85 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  rw [show encodedValidChoices all diff 19 choices state85 (some (1, 1)) = [18, 22, 23, 25] by decide]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state81 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree81
  · change encodedSearch all diff 19 choices state82 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree82
  · change encodedSearch all diff 19 choices state83 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree83
  · change encodedSearch all diff 19 choices state84 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree84
def state86 : MaskPartial ℕ := ⟨[(some (1, 1), 19), (some (1, 0), 17), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 2684392490, 184511444⟩
theorem tree86 : encodedSearch all diff 19 choices state86 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state86 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state87 : MaskPartial ℕ := ⟨[(some (1, 1), 22), (some (1, 0), 17), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 604017706, 1124035540⟩
theorem tree87 : encodedSearch all diff 19 choices state87 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state87 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state88 : MaskPartial ℕ := ⟨[(some (1, 1), 23), (some (1, 0), 17), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 671126570, 2196466644⟩
theorem tree88 : encodedSearch all diff 19 choices state88 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state88 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state89 : MaskPartial ℕ := ⟨[(some (1, 1), 24), (some (1, 0), 17), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 537957418, 2540399572⟩
theorem tree89 : encodedSearch all diff 19 choices state89 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state89 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state90 : MaskPartial ℕ := ⟨[(some (1, 0), 17), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 536908842, 40594388⟩
theorem tree90 : encodedSearch all diff 19 choices state90 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_local all diff 19 choices state90 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  rw [show encodedValidChoices all diff 19 choices state90 (some (1, 1)) = [19, 22, 23, 24] by decide]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state86 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree86
  · change encodedSearch all diff 19 choices state87 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree87
  · change encodedSearch all diff 19 choices state88 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree88
  · change encodedSearch all diff 19 choices state89 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree89
def state91 : MaskPartial ℕ := ⟨[(some (1, 1), 16), (some (1, 0), 18), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 1342215210, 100625364⟩
theorem tree91 : encodedSearch all diff 19 choices state91 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state91 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state92 : MaskPartial ℕ := ⟨[(some (1, 1), 20), (some (1, 0), 18), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 1090556970, 343763924⟩
theorem tree92 : encodedSearch all diff 19 choices state92 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state92 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state93 : MaskPartial ℕ := ⟨[(some (1, 1), 21), (some (1, 0), 18), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 1107334186, 620719060⟩
theorem tree93 : encodedSearch all diff 19 choices state93 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state93 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state94 : MaskPartial ℕ := ⟨[(some (1, 1), 27), (some (1, 0), 18), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 1082168362, 2657971156⟩
theorem tree94 : encodedSearch all diff 19 choices state94 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state94 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state95 : MaskPartial ℕ := ⟨[(some (1, 0), 18), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 1073779754, 74279892⟩
theorem tree95 : encodedSearch all diff 19 choices state95 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_local all diff 19 choices state95 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  rw [show encodedValidChoices all diff 19 choices state95 (some (1, 1)) = [16, 20, 21, 27] by decide]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state91 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree91
  · change encodedSearch all diff 19 choices state92 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree92
  · change encodedSearch all diff 19 choices state93 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree93
  · change encodedSearch all diff 19 choices state94 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree94
end H5B44T4Defs
end E34C.High1x5

namespace E34C.High1x5
namespace H5B44T4Defs
def state96 : MaskPartial ℕ := ⟨[(some (1, 1), 17), (some (1, 0), 19), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 2684392490, 184511444⟩
theorem tree96 : encodedSearch all diff 19 choices state96 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state96 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state97 : MaskPartial ℕ := ⟨[(some (1, 1), 20), (some (1, 0), 19), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 2164298794, 419392468⟩
theorem tree97 : encodedSearch all diff 19 choices state97 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state97 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state98 : MaskPartial ℕ := ⟨[(some (1, 1), 21), (some (1, 0), 19), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 2181076010, 683568084⟩
theorem tree98 : encodedSearch all diff 19 choices state98 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state98 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state99 : MaskPartial ℕ := ⟨[(some (1, 1), 26), (some (1, 0), 19), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 2151715882, 1839098836⟩
theorem tree99 : encodedSearch all diff 19 choices state99 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state99 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state100 : MaskPartial ℕ := ⟨[(some (1, 0), 19), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 2147521578, 144600020⟩
theorem tree100 : encodedSearch all diff 19 choices state100 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_local all diff 19 choices state100 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  rw [show encodedValidChoices all diff 19 choices state100 (some (1, 1)) = [17, 20, 21, 26] by decide]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state96 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree96
  · change encodedSearch all diff 19 choices state97 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree97
  · change encodedSearch all diff 19 choices state98 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree98
  · change encodedSearch all diff 19 choices state99 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree99
def state101 : MaskPartial ℕ := ⟨[(some (1, 1), 18), (some (1, 0), 20), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 1090556970, 343763924⟩
theorem tree101 : encodedSearch all diff 19 choices state101 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state101 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state102 : MaskPartial ℕ := ⟨[(some (1, 1), 19), (some (1, 0), 20), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 2164298794, 419392468⟩
theorem tree102 : encodedSearch all diff 19 choices state102 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state102 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state103 : MaskPartial ℕ := ⟨[(some (1, 1), 22), (some (1, 0), 20), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 83924010, 1358916564⟩
theorem tree103 : encodedSearch all diff 19 choices state103 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state103 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state104 : MaskPartial ℕ := ⟨[(some (1, 1), 29), (some (1, 0), 20), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 16946218, 3061410772⟩
theorem tree104 : encodedSearch all diff 19 choices state104 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state104 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state105 : MaskPartial ℕ := ⟨[(some (1, 0), 20), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 16815146, 276392916⟩
theorem tree105 : encodedSearch all diff 19 choices state105 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_local all diff 19 choices state105 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  rw [show encodedValidChoices all diff 19 choices state105 (some (1, 1)) = [18, 19, 22, 29] by decide]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state101 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree101
  · change encodedSearch all diff 19 choices state102 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree102
  · change encodedSearch all diff 19 choices state103 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree103
  · change encodedSearch all diff 19 choices state104 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree104
def state106 : MaskPartial ℕ := ⟨[(some (1, 1), 18), (some (1, 0), 21), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 1107334186, 620719060⟩
theorem tree106 : encodedSearch all diff 19 choices state106 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state106 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state107 : MaskPartial ℕ := ⟨[(some (1, 1), 19), (some (1, 0), 21), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 2181076010, 683568084⟩
theorem tree107 : encodedSearch all diff 19 choices state107 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state107 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
end H5B44T4Defs
end E34C.High1x5

namespace E34C.High1x5
namespace H5B44T4Defs
def state108 : MaskPartial ℕ := ⟨[(some (1, 1), 23), (some (1, 0), 21), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 167810090, 2701093844⟩
theorem tree108 : encodedSearch all diff 19 choices state108 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state108 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state109 : MaskPartial ℕ := ⟨[(some (1, 1), 28), (some (1, 0), 21), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 33657898, 2041998292⟩
theorem tree109 : encodedSearch all diff 19 choices state109 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state109 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state110 : MaskPartial ℕ := ⟨[(some (1, 0), 21), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 33592362, 548826068⟩
theorem tree110 : encodedSearch all diff 19 choices state110 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_local all diff 19 choices state110 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  rw [show encodedValidChoices all diff 19 choices state110 (some (1, 1)) = [18, 19, 23, 28] by decide]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state106 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree106
  · change encodedSearch all diff 19 choices state107 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree107
  · change encodedSearch all diff 19 choices state108 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree108
  · change encodedSearch all diff 19 choices state109 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree109
def state111 : MaskPartial ℕ := ⟨[(some (1, 1), 16), (some (1, 0), 22), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 335582250, 1104636884⟩
theorem tree111 : encodedSearch all diff 19 choices state111 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state111 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state112 : MaskPartial ℕ := ⟨[(some (1, 1), 17), (some (1, 0), 22), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 604017706, 1124035540⟩
theorem tree112 : encodedSearch all diff 19 choices state112 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state112 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state113 : MaskPartial ℕ := ⟨[(some (1, 1), 20), (some (1, 0), 22), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 83924010, 1358916564⟩
theorem tree113 : encodedSearch all diff 19 choices state113 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state113 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state114 : MaskPartial ℕ := ⟨[(some (1, 1), 31), (some (1, 0), 22), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 67671082, 3923143636⟩
theorem tree114 : encodedSearch all diff 19 choices state114 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state114 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state115 : MaskPartial ℕ := ⟨[(some (1, 0), 22), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 67146794, 1087794132⟩
theorem tree115 : encodedSearch all diff 19 choices state115 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_local all diff 19 choices state115 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  rw [show encodedValidChoices all diff 19 choices state115 (some (1, 1)) = [16, 17, 20, 31] by decide]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state111 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree111
  · change encodedSearch all diff 19 choices state112 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree112
  · change encodedSearch all diff 19 choices state113 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree113
  · change encodedSearch all diff 19 choices state114 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree114
def state116 : MaskPartial ℕ := ⟨[(some (1, 1), 16), (some (1, 0), 23), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 402691114, 2181000148⟩
theorem tree116 : encodedSearch all diff 19 choices state116 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state116 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state117 : MaskPartial ℕ := ⟨[(some (1, 1), 17), (some (1, 0), 23), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 671126570, 2196466644⟩
theorem tree117 : encodedSearch all diff 19 choices state117 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state117 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state118 : MaskPartial ℕ := ⟨[(some (1, 1), 21), (some (1, 0), 23), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 167810090, 2701093844⟩
theorem tree118 : encodedSearch all diff 19 choices state118 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state118 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state119 : MaskPartial ℕ := ⟨[(some (1, 1), 30), (some (1, 0), 23), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 134517802, 3605621716⟩
theorem tree119 : encodedSearch all diff 19 choices state119 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state119 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
end H5B44T4Defs
end E34C.High1x5

namespace E34C.High1x5
namespace H5B44T4Defs
def state120 : MaskPartial ℕ := ⟨[(some (1, 0), 23), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 134255658, 2162781140⟩
theorem tree120 : encodedSearch all diff 19 choices state120 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_local all diff 19 choices state120 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  rw [show encodedValidChoices all diff 19 choices state120 (some (1, 1)) = [16, 17, 21, 30] by decide]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state116 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree116
  · change encodedSearch all diff 19 choices state117 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree117
  · change encodedSearch all diff 19 choices state118 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree118
  · change encodedSearch all diff 19 choices state119 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree119
def state121 : MaskPartial ℕ := ⟨[(some (1, 1), 17), (some (1, 0), 24), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 537957418, 2540399572⟩
theorem tree121 : encodedSearch all diff 19 choices state121 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state121 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state122 : MaskPartial ℕ := ⟨[(some (1, 1), 26), (some (1, 0), 24), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 5280810, 4278545364⟩
theorem tree122 : encodedSearch all diff 19 choices state122 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state122 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state123 : MaskPartial ℕ := ⟨[(some (1, 1), 30), (some (1, 0), 24), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 1348650, 3611388884⟩
theorem tree123 : encodedSearch all diff 19 choices state123 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state123 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state124 : MaskPartial ℕ := ⟨[(some (1, 1), 31), (some (1, 0), 24), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 1610794, 4286671828⟩
theorem tree124 : encodedSearch all diff 19 choices state124 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state124 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state125 : MaskPartial ℕ := ⟨[(some (1, 0), 24), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 1086506, 2533452756⟩
theorem tree125 : encodedSearch all diff 19 choices state125 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_local all diff 19 choices state125 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  rw [show encodedValidChoices all diff 19 choices state125 (some (1, 1)) = [17, 26, 30, 31] by decide]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state121 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree121
  · change encodedSearch all diff 19 choices state122 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree122
  · change encodedSearch all diff 19 choices state123 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree123
  · change encodedSearch all diff 19 choices state124 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree124
def state126 : MaskPartial ℕ := ⟨[(some (1, 1), 16), (some (1, 0), 25), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 270570538, 1805085652⟩
theorem tree126 : encodedSearch all diff 19 choices state126 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state126 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state127 : MaskPartial ℕ := ⟨[(some (1, 1), 27), (some (1, 0), 25), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 10523690, 4278873044⟩
theorem tree127 : encodedSearch all diff 19 choices state127 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state127 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state128 : MaskPartial ℕ := ⟨[(some (1, 1), 30), (some (1, 0), 25), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 2397226, 4282543060⟩
theorem tree128 : encodedSearch all diff 19 choices state128 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state128 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state129 : MaskPartial ℕ := ⟨[(some (1, 1), 31), (some (1, 0), 25), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 2659370, 3951193044⟩
theorem tree129 : encodedSearch all diff 19 choices state129 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state129 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state130 : MaskPartial ℕ := ⟨[(some (1, 0), 25), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 2135082, 1795320788⟩
theorem tree130 : encodedSearch all diff 19 choices state130 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_local all diff 19 choices state130 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  rw [show encodedValidChoices all diff 19 choices state130 (some (1, 1)) = [16, 27, 30, 31] by decide]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state126 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree126
  · change encodedSearch all diff 19 choices state127 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree127
  · change encodedSearch all diff 19 choices state128 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree128
  · change encodedSearch all diff 19 choices state129 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree129
def state131 : MaskPartial ℕ := ⟨[(some (1, 1), 19), (some (1, 0), 26), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 2151715882, 1839098836⟩
theorem tree131 : encodedSearch all diff 19 choices state131 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state131 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
end H5B44T4Defs
end E34C.High1x5

namespace E34C.High1x5
namespace H5B44T4Defs
def state132 : MaskPartial ℕ := ⟨[(some (1, 1), 24), (some (1, 0), 26), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 5280810, 4278545364⟩
theorem tree132 : encodedSearch all diff 19 choices state132 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state132 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state133 : MaskPartial ℕ := ⟨[(some (1, 1), 28), (some (1, 0), 26), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 4297770, 2098490324⟩
theorem tree133 : encodedSearch all diff 19 choices state133 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state133 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state134 : MaskPartial ℕ := ⟨[(some (1, 1), 29), (some (1, 0), 26), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 4363306, 4280576980⟩
theorem tree134 : encodedSearch all diff 19 choices state134 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state134 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state135 : MaskPartial ℕ := ⟨[(some (1, 0), 26), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 4232234, 1829006292⟩
theorem tree135 : encodedSearch all diff 19 choices state135 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_local all diff 19 choices state135 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  rw [show encodedValidChoices all diff 19 choices state135 (some (1, 1)) = [19, 24, 28, 29] by decide]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state131 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree131
  · change encodedSearch all diff 19 choices state132 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree132
  · change encodedSearch all diff 19 choices state133 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree133
  · change encodedSearch all diff 19 choices state134 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree134
def state136 : MaskPartial ℕ := ⟨[(some (1, 1), 18), (some (1, 0), 27), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 1082168362, 2657971156⟩
theorem tree136 : encodedSearch all diff 19 choices state136 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state136 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state137 : MaskPartial ℕ := ⟨[(some (1, 1), 25), (some (1, 0), 27), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 10523690, 4278873044⟩
theorem tree137 : encodedSearch all diff 19 choices state137 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state137 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state138 : MaskPartial ℕ := ⟨[(some (1, 1), 28), (some (1, 0), 27), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 8492074, 4279790548⟩
theorem tree138 : encodedSearch all diff 19 choices state138 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state138 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state139 : MaskPartial ℕ := ⟨[(some (1, 1), 29), (some (1, 0), 27), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 8557610, 3190320084⟩
theorem tree139 : encodedSearch all diff 19 choices state139 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state139 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state140 : MaskPartial ℕ := ⟨[(some (1, 0), 27), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 8426538, 2651352020⟩
theorem tree140 : encodedSearch all diff 19 choices state140 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_local all diff 19 choices state140 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  rw [show encodedValidChoices all diff 19 choices state140 (some (1, 1)) = [18, 25, 28, 29] by decide]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state136 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree136
  · change encodedSearch all diff 19 choices state137 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree137
  · change encodedSearch all diff 19 choices state138 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree138
  · change encodedSearch all diff 19 choices state139 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree139
def state141 : MaskPartial ℕ := ⟨[(some (1, 1), 21), (some (1, 0), 28), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 33657898, 2041998292⟩
theorem tree141 : encodedSearch all diff 19 choices state141 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state141 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state142 : MaskPartial ℕ := ⟨[(some (1, 1), 26), (some (1, 0), 28), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 4297770, 2098490324⟩
theorem tree142 : encodedSearch all diff 19 choices state142 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state142 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state143 : MaskPartial ℕ := ⟨[(some (1, 1), 27), (some (1, 0), 28), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 8492074, 4279790548⟩
theorem tree143 : encodedSearch all diff 19 choices state143 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state143 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
end H5B44T4Defs
end E34C.High1x5
