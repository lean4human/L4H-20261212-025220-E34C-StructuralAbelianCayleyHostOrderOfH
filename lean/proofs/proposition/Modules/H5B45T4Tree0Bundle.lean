import H5B45T4Defs

namespace E34C.High1x5
namespace H5B45T4Defs
def state0 : MaskPartial ℕ := ⟨[(some (1, 1), 20), (some (1, 0), 16), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 1140888618, 301951956⟩
theorem tree0 : encodedSearch all diff 19 choices state0 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state0 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state1 : MaskPartial ℕ := ⟨[(some (1, 1), 22), (some (1, 0), 16), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 335582250, 1104636884⟩
theorem tree1 : encodedSearch all diff 19 choices state1 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state1 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state2 : MaskPartial ℕ := ⟨[(some (1, 1), 23), (some (1, 0), 16), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 604017706, 2181000148⟩
theorem tree2 : encodedSearch all diff 19 choices state2 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state2 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state3 : MaskPartial ℕ := ⟨[(some (1, 1), 25), (some (1, 0), 16), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 67671082, 1805085652⟩
theorem tree3 : encodedSearch all diff 19 choices state3 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state3 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state4 : MaskPartial ℕ := ⟨[(some (1, 0), 16), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 67146794, 26700756⟩
theorem tree4 : encodedSearch all diff 19 choices state4 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_local all diff 19 choices state4 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  rw [show encodedValidChoices all diff 19 choices state4 (some (1, 1)) = [20, 22, 23, 25] by decide]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state0 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree0
  · change encodedSearch all diff 19 choices state1 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1
  · change encodedSearch all diff 19 choices state2 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2
  · change encodedSearch all diff 19 choices state3 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree3
def state5 : MaskPartial ℕ := ⟨[(some (1, 1), 21), (some (1, 0), 17), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 2281739306, 587164628⟩
theorem tree5 : encodedSearch all diff 19 choices state5 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state5 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state6 : MaskPartial ℕ := ⟨[(some (1, 1), 22), (some (1, 0), 17), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 402691114, 1124035540⟩
theorem tree6 : encodedSearch all diff 19 choices state6 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state6 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state7 : MaskPartial ℕ := ⟨[(some (1, 1), 23), (some (1, 0), 17), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 671126570, 2196466644⟩
theorem tree7 : encodedSearch all diff 19 choices state7 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state7 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state8 : MaskPartial ℕ := ⟨[(some (1, 1), 24), (some (1, 0), 17), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 134517802, 2540399572⟩
theorem tree8 : encodedSearch all diff 19 choices state8 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state8 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state9 : MaskPartial ℕ := ⟨[(some (1, 0), 17), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 134255658, 40594388⟩
theorem tree9 : encodedSearch all diff 19 choices state9 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_local all diff 19 choices state9 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  rw [show encodedValidChoices all diff 19 choices state9 (some (1, 1)) = [21, 22, 23, 24] by decide]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state5 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree5
  · change encodedSearch all diff 19 choices state6 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree6
  · change encodedSearch all diff 19 choices state7 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree7
  · change encodedSearch all diff 19 choices state8 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree8
def state10 : MaskPartial ℕ := ⟨[(some (1, 1), 20), (some (1, 0), 18), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 1090556970, 343763924⟩
theorem tree10 : encodedSearch all diff 19 choices state10 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state10 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state11 : MaskPartial ℕ := ⟨[(some (1, 1), 21), (some (1, 0), 18), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 2164298794, 620719060⟩
theorem tree11 : encodedSearch all diff 19 choices state11 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state11 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
end H5B45T4Defs
end E34C.High1x5

namespace E34C.High1x5
namespace H5B45T4Defs
def state12 : MaskPartial ℕ := ⟨[(some (1, 1), 22), (some (1, 0), 18), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 285250602, 1157589972⟩
theorem tree12 : encodedSearch all diff 19 choices state12 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state12 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state13 : MaskPartial ℕ := ⟨[(some (1, 1), 27), (some (1, 0), 18), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 16946218, 2657971156⟩
theorem tree13 : encodedSearch all diff 19 choices state13 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state13 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state14 : MaskPartial ℕ := ⟨[(some (1, 0), 18), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 16815146, 74279892⟩
theorem tree14 : encodedSearch all diff 19 choices state14 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_local all diff 19 choices state14 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  rw [show encodedValidChoices all diff 19 choices state14 (some (1, 1)) = [20, 21, 22, 27] by decide]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state10 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree10
  · change encodedSearch all diff 19 choices state11 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree11
  · change encodedSearch all diff 19 choices state12 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree12
  · change encodedSearch all diff 19 choices state13 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree13
def state15 : MaskPartial ℕ := ⟨[(some (1, 1), 20), (some (1, 0), 19), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 1107334186, 419392468⟩
theorem tree15 : encodedSearch all diff 19 choices state15 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state15 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state16 : MaskPartial ℕ := ⟨[(some (1, 1), 21), (some (1, 0), 19), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 2181076010, 683568084⟩
theorem tree16 : encodedSearch all diff 19 choices state16 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state16 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state17 : MaskPartial ℕ := ⟨[(some (1, 1), 23), (some (1, 0), 19), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 570463274, 2298440660⟩
theorem tree17 : encodedSearch all diff 19 choices state17 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state17 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state18 : MaskPartial ℕ := ⟨[(some (1, 1), 26), (some (1, 0), 19), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 33657898, 1839098836⟩
theorem tree18 : encodedSearch all diff 19 choices state18 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state18 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state19 : MaskPartial ℕ := ⟨[(some (1, 0), 19), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 33592362, 144600020⟩
theorem tree19 : encodedSearch all diff 19 choices state19 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_local all diff 19 choices state19 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  rw [show encodedValidChoices all diff 19 choices state19 (some (1, 1)) = [20, 21, 23, 26] by decide]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state15 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree15
  · change encodedSearch all diff 19 choices state16 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree16
  · change encodedSearch all diff 19 choices state17 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree17
  · change encodedSearch all diff 19 choices state18 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree18
def state20 : MaskPartial ℕ := ⟨[(some (1, 1), 16), (some (1, 0), 20), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 1140888618, 301951956⟩
theorem tree20 : encodedSearch all diff 19 choices state20 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state20 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state21 : MaskPartial ℕ := ⟨[(some (1, 1), 18), (some (1, 0), 20), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 1090556970, 343763924⟩
theorem tree21 : encodedSearch all diff 19 choices state21 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state21 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state22 : MaskPartial ℕ := ⟨[(some (1, 1), 19), (some (1, 0), 20), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 1107334186, 419392468⟩
theorem tree22 : encodedSearch all diff 19 choices state22 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state22 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state23 : MaskPartial ℕ := ⟨[(some (1, 1), 29), (some (1, 0), 20), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 1082168362, 3061410772⟩
theorem tree23 : encodedSearch all diff 19 choices state23 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state23 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
end H5B45T4Defs
end E34C.High1x5

namespace E34C.High1x5
namespace H5B45T4Defs
def state24 : MaskPartial ℕ := ⟨[(some (1, 0), 20), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 1073779754, 276392916⟩
theorem tree24 : encodedSearch all diff 19 choices state24 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_local all diff 19 choices state24 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  rw [show encodedValidChoices all diff 19 choices state24 (some (1, 1)) = [16, 18, 19, 29] by decide]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state20 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree20
  · change encodedSearch all diff 19 choices state21 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree21
  · change encodedSearch all diff 19 choices state22 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree22
  · change encodedSearch all diff 19 choices state23 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree23
def state25 : MaskPartial ℕ := ⟨[(some (1, 1), 17), (some (1, 0), 21), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 2281739306, 587164628⟩
theorem tree25 : encodedSearch all diff 19 choices state25 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state25 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state26 : MaskPartial ℕ := ⟨[(some (1, 1), 18), (some (1, 0), 21), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 2164298794, 620719060⟩
theorem tree26 : encodedSearch all diff 19 choices state26 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state26 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state27 : MaskPartial ℕ := ⟨[(some (1, 1), 19), (some (1, 0), 21), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 2181076010, 683568084⟩
theorem tree27 : encodedSearch all diff 19 choices state27 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state27 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state28 : MaskPartial ℕ := ⟨[(some (1, 1), 28), (some (1, 0), 21), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 2151715882, 2041998292⟩
theorem tree28 : encodedSearch all diff 19 choices state28 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state28 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state29 : MaskPartial ℕ := ⟨[(some (1, 0), 21), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 2147521578, 548826068⟩
theorem tree29 : encodedSearch all diff 19 choices state29 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_local all diff 19 choices state29 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  rw [show encodedValidChoices all diff 19 choices state29 (some (1, 1)) = [17, 18, 19, 28] by decide]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state25 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree25
  · change encodedSearch all diff 19 choices state26 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree26
  · change encodedSearch all diff 19 choices state27 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree27
  · change encodedSearch all diff 19 choices state28 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree28
def state30 : MaskPartial ℕ := ⟨[(some (1, 1), 16), (some (1, 0), 22), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 335582250, 1104636884⟩
theorem tree30 : encodedSearch all diff 19 choices state30 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state30 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state31 : MaskPartial ℕ := ⟨[(some (1, 1), 17), (some (1, 0), 22), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 402691114, 1124035540⟩
theorem tree31 : encodedSearch all diff 19 choices state31 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state31 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state32 : MaskPartial ℕ := ⟨[(some (1, 1), 18), (some (1, 0), 22), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 285250602, 1157589972⟩
theorem tree32 : encodedSearch all diff 19 choices state32 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state32 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state33 : MaskPartial ℕ := ⟨[(some (1, 1), 31), (some (1, 0), 22), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 270570538, 3923143636⟩
theorem tree33 : encodedSearch all diff 19 choices state33 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state33 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state34 : MaskPartial ℕ := ⟨[(some (1, 0), 22), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 268473386, 1087794132⟩
theorem tree34 : encodedSearch all diff 19 choices state34 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_local all diff 19 choices state34 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  rw [show encodedValidChoices all diff 19 choices state34 (some (1, 1)) = [16, 17, 18, 31] by decide]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state30 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree30
  · change encodedSearch all diff 19 choices state31 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree31
  · change encodedSearch all diff 19 choices state32 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree32
  · change encodedSearch all diff 19 choices state33 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree33
def state35 : MaskPartial ℕ := ⟨[(some (1, 1), 16), (some (1, 0), 23), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 604017706, 2181000148⟩
theorem tree35 : encodedSearch all diff 19 choices state35 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state35 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
end H5B45T4Defs
end E34C.High1x5

namespace E34C.High1x5
namespace H5B45T4Defs
def state36 : MaskPartial ℕ := ⟨[(some (1, 1), 17), (some (1, 0), 23), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 671126570, 2196466644⟩
theorem tree36 : encodedSearch all diff 19 choices state36 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state36 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state37 : MaskPartial ℕ := ⟨[(some (1, 1), 19), (some (1, 0), 23), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 570463274, 2298440660⟩
theorem tree37 : encodedSearch all diff 19 choices state37 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state37 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state38 : MaskPartial ℕ := ⟨[(some (1, 1), 30), (some (1, 0), 23), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 537957418, 3605621716⟩
theorem tree38 : encodedSearch all diff 19 choices state38 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state38 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state39 : MaskPartial ℕ := ⟨[(some (1, 0), 23), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 536908842, 2162781140⟩
theorem tree39 : encodedSearch all diff 19 choices state39 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_local all diff 19 choices state39 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  rw [show encodedValidChoices all diff 19 choices state39 (some (1, 1)) = [16, 17, 19, 30] by decide]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state35 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree35
  · change encodedSearch all diff 19 choices state36 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree36
  · change encodedSearch all diff 19 choices state37 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree37
  · change encodedSearch all diff 19 choices state38 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree38
def state40 : MaskPartial ℕ := ⟨[(some (1, 1), 17), (some (1, 0), 24), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 134517802, 2540399572⟩
theorem tree40 : encodedSearch all diff 19 choices state40 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state40 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state41 : MaskPartial ℕ := ⟨[(some (1, 1), 28), (some (1, 0), 24), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 4494378, 4279331796⟩
theorem tree41 : encodedSearch all diff 19 choices state41 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state41 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state42 : MaskPartial ℕ := ⟨[(some (1, 1), 30), (some (1, 0), 24), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 1348650, 3611388884⟩
theorem tree42 : encodedSearch all diff 19 choices state42 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state42 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state43 : MaskPartial ℕ := ⟨[(some (1, 1), 31), (some (1, 0), 24), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 2397226, 4286671828⟩
theorem tree43 : encodedSearch all diff 19 choices state43 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state43 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state44 : MaskPartial ℕ := ⟨[(some (1, 0), 24), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 300074, 2533452756⟩
theorem tree44 : encodedSearch all diff 19 choices state44 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_local all diff 19 choices state44 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  rw [show encodedValidChoices all diff 19 choices state44 (some (1, 1)) = [17, 28, 30, 31] by decide]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state40 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree40
  · change encodedSearch all diff 19 choices state41 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree41
  · change encodedSearch all diff 19 choices state42 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree42
  · change encodedSearch all diff 19 choices state43 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree43
def state45 : MaskPartial ℕ := ⟨[(some (1, 1), 16), (some (1, 0), 25), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 67671082, 1805085652⟩
theorem tree45 : encodedSearch all diff 19 choices state45 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state45 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state46 : MaskPartial ℕ := ⟨[(some (1, 1), 29), (some (1, 0), 25), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 8950826, 4280445908⟩
theorem tree46 : encodedSearch all diff 19 choices state46 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state46 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state47 : MaskPartial ℕ := ⟨[(some (1, 1), 30), (some (1, 0), 25), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 1610794, 4282543060⟩
theorem tree47 : encodedSearch all diff 19 choices state47 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state47 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
end H5B45T4Defs
end E34C.High1x5

namespace E34C.High1x5
namespace H5B45T4Defs
def state48 : MaskPartial ℕ := ⟨[(some (1, 1), 31), (some (1, 0), 25), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 2659370, 3951193044⟩
theorem tree48 : encodedSearch all diff 19 choices state48 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state48 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state49 : MaskPartial ℕ := ⟨[(some (1, 0), 25), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 562218, 1795320788⟩
theorem tree49 : encodedSearch all diff 19 choices state49 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_local all diff 19 choices state49 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  rw [show encodedValidChoices all diff 19 choices state49 (some (1, 1)) = [16, 29, 30, 31] by decide]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state45 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree45
  · change encodedSearch all diff 19 choices state46 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree46
  · change encodedSearch all diff 19 choices state47 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree47
  · change encodedSearch all diff 19 choices state48 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree48
def state50 : MaskPartial ℕ := ⟨[(some (1, 1), 19), (some (1, 0), 26), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 33657898, 1839098836⟩
theorem tree50 : encodedSearch all diff 19 choices state50 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state50 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state51 : MaskPartial ℕ := ⟨[(some (1, 1), 28), (some (1, 0), 26), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 4297770, 2098490324⟩
theorem tree51 : encodedSearch all diff 19 choices state51 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state51 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state52 : MaskPartial ℕ := ⟨[(some (1, 1), 29), (some (1, 0), 26), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 8492074, 4280576980⟩
theorem tree52 : encodedSearch all diff 19 choices state52 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state52 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state53 : MaskPartial ℕ := ⟨[(some (1, 1), 30), (some (1, 0), 26), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 1152042, 4282674132⟩
theorem tree53 : encodedSearch all diff 19 choices state53 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state53 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state54 : MaskPartial ℕ := ⟨[(some (1, 0), 26), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 103466, 1829006292⟩
theorem tree54 : encodedSearch all diff 19 choices state54 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_local all diff 19 choices state54 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  rw [show encodedValidChoices all diff 19 choices state54 (some (1, 1)) = [19, 28, 29, 30] by decide]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state50 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree50
  · change encodedSearch all diff 19 choices state51 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree51
  · change encodedSearch all diff 19 choices state52 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree52
  · change encodedSearch all diff 19 choices state53 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree53
def state55 : MaskPartial ℕ := ⟨[(some (1, 1), 18), (some (1, 0), 27), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 16946218, 2657971156⟩
theorem tree55 : encodedSearch all diff 19 choices state55 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state55 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state56 : MaskPartial ℕ := ⟨[(some (1, 1), 28), (some (1, 0), 27), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 4363306, 4279790548⟩
theorem tree56 : encodedSearch all diff 19 choices state56 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state56 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state57 : MaskPartial ℕ := ⟨[(some (1, 1), 29), (some (1, 0), 27), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 8557610, 3190320084⟩
theorem tree57 : encodedSearch all diff 19 choices state57 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state57 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state58 : MaskPartial ℕ := ⟨[(some (1, 1), 31), (some (1, 0), 27), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 2266154, 4287130580⟩
theorem tree58 : encodedSearch all diff 19 choices state58 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state58 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state59 : MaskPartial ℕ := ⟨[(some (1, 0), 27), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 169002, 2651352020⟩
theorem tree59 : encodedSearch all diff 19 choices state59 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_local all diff 19 choices state59 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  rw [show encodedValidChoices all diff 19 choices state59 (some (1, 1)) = [18, 28, 29, 31] by decide]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state55 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree55
  · change encodedSearch all diff 19 choices state56 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree56
  · change encodedSearch all diff 19 choices state57 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree57
  · change encodedSearch all diff 19 choices state58 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree58
end H5B45T4Defs
end E34C.High1x5

namespace E34C.High1x5
namespace H5B45T4Defs
def state60 : MaskPartial ℕ := ⟨[(some (1, 1), 21), (some (1, 0), 28), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 2151715882, 2041998292⟩
theorem tree60 : encodedSearch all diff 19 choices state60 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state60 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state61 : MaskPartial ℕ := ⟨[(some (1, 1), 24), (some (1, 0), 28), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 4494378, 4279331796⟩
theorem tree61 : encodedSearch all diff 19 choices state61 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state61 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state62 : MaskPartial ℕ := ⟨[(some (1, 1), 26), (some (1, 0), 28), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 4297770, 2098490324⟩
theorem tree62 : encodedSearch all diff 19 choices state62 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state62 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state63 : MaskPartial ℕ := ⟨[(some (1, 1), 27), (some (1, 0), 28), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 4363306, 4279790548⟩
theorem tree63 : encodedSearch all diff 19 choices state63 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state63 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state64 : MaskPartial ℕ := ⟨[(some (1, 0), 28), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 4232234, 2031119316⟩
theorem tree64 : encodedSearch all diff 19 choices state64 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_local all diff 19 choices state64 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  rw [show encodedValidChoices all diff 19 choices state64 (some (1, 1)) = [21, 24, 26, 27] by decide]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state60 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree60
  · change encodedSearch all diff 19 choices state61 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree61
  · change encodedSearch all diff 19 choices state62 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree62
  · change encodedSearch all diff 19 choices state63 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree63
def state65 : MaskPartial ℕ := ⟨[(some (1, 1), 20), (some (1, 0), 29), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 1082168362, 3061410772⟩
theorem tree65 : encodedSearch all diff 19 choices state65 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state65 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state66 : MaskPartial ℕ := ⟨[(some (1, 1), 25), (some (1, 0), 29), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 8950826, 4280445908⟩
theorem tree66 : encodedSearch all diff 19 choices state66 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state66 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state67 : MaskPartial ℕ := ⟨[(some (1, 1), 26), (some (1, 0), 29), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 8492074, 4280576980⟩
theorem tree67 : encodedSearch all diff 19 choices state67 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state67 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state68 : MaskPartial ℕ := ⟨[(some (1, 1), 27), (some (1, 0), 29), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 8557610, 3190320084⟩
theorem tree68 : encodedSearch all diff 19 choices state68 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state68 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state69 : MaskPartial ℕ := ⟨[(some (1, 0), 29), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 8426538, 3055578068⟩
theorem tree69 : encodedSearch all diff 19 choices state69 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_local all diff 19 choices state69 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  rw [show encodedValidChoices all diff 19 choices state69 (some (1, 1)) = [20, 25, 26, 27] by decide]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state65 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree65
  · change encodedSearch all diff 19 choices state66 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree66
  · change encodedSearch all diff 19 choices state67 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree67
  · change encodedSearch all diff 19 choices state68 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree68
def state70 : MaskPartial ℕ := ⟨[(some (1, 1), 23), (some (1, 0), 30), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 537957418, 3605621716⟩
theorem tree70 : encodedSearch all diff 19 choices state70 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state70 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state71 : MaskPartial ℕ := ⟨[(some (1, 1), 24), (some (1, 0), 30), (some (1, 4), 10), (some (0, 3), 7), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 1348650, 3611388884⟩
theorem tree71 : encodedSearch all diff 19 choices state71 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state71 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
end H5B45T4Defs
end E34C.High1x5
