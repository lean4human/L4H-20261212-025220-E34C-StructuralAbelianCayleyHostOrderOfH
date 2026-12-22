import H5B44T4Tree6Bundle

namespace E34C.High1x5
namespace H5B44T4Defs
def state144 : MaskPartial ℕ := ⟨[(some (1, 1), 30), (some (1, 0), 28), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 365610, 4283460564⟩
theorem tree144 : encodedSearch all diff 19 choices state144 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state144 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state145 : MaskPartial ℕ := ⟨[(some (1, 0), 28), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 103466, 2031119316⟩
theorem tree145 : encodedSearch all diff 19 choices state145 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_local all diff 19 choices state145 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  rw [show encodedValidChoices all diff 19 choices state145 (some (1, 1)) = [21, 26, 27, 30] by decide]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state141 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree141
  · change encodedSearch all diff 19 choices state142 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree142
  · change encodedSearch all diff 19 choices state143 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree143
  · change encodedSearch all diff 19 choices state144 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree144
def state146 : MaskPartial ℕ := ⟨[(some (1, 1), 20), (some (1, 0), 29), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 16946218, 3061410772⟩
theorem tree146 : encodedSearch all diff 19 choices state146 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state146 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state147 : MaskPartial ℕ := ⟨[(some (1, 1), 26), (some (1, 0), 29), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 4363306, 4280576980⟩
theorem tree147 : encodedSearch all diff 19 choices state147 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state147 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state148 : MaskPartial ℕ := ⟨[(some (1, 1), 27), (some (1, 0), 29), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 8557610, 3190320084⟩
theorem tree148 : encodedSearch all diff 19 choices state148 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state148 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state149 : MaskPartial ℕ := ⟨[(some (1, 1), 31), (some (1, 0), 29), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 693290, 4288703444⟩
theorem tree149 : encodedSearch all diff 19 choices state149 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state149 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state150 : MaskPartial ℕ := ⟨[(some (1, 0), 29), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 169002, 3055578068⟩
theorem tree150 : encodedSearch all diff 19 choices state150 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_local all diff 19 choices state150 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  rw [show encodedValidChoices all diff 19 choices state150 (some (1, 1)) = [20, 26, 27, 31] by decide]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state146 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree146
  · change encodedSearch all diff 19 choices state147 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree147
  · change encodedSearch all diff 19 choices state148 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree148
  · change encodedSearch all diff 19 choices state149 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree149
def state151 : MaskPartial ℕ := ⟨[(some (1, 1), 23), (some (1, 0), 30), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 134517802, 3605621716⟩
theorem tree151 : encodedSearch all diff 19 choices state151 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state151 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state152 : MaskPartial ℕ := ⟨[(some (1, 1), 24), (some (1, 0), 30), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 1348650, 3611388884⟩
theorem tree152 : encodedSearch all diff 19 choices state152 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state152 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state153 : MaskPartial ℕ := ⟨[(some (1, 1), 25), (some (1, 0), 30), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 2397226, 4282543060⟩
theorem tree153 : encodedSearch all diff 19 choices state153 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state153 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state154 : MaskPartial ℕ := ⟨[(some (1, 1), 28), (some (1, 0), 30), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 365610, 4283460564⟩
theorem tree154 : encodedSearch all diff 19 choices state154 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state154 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state155 : MaskPartial ℕ := ⟨[(some (1, 0), 30), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 300074, 3594546132⟩
theorem tree155 : encodedSearch all diff 19 choices state155 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_local all diff 19 choices state155 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  rw [show encodedValidChoices all diff 19 choices state155 (some (1, 1)) = [23, 24, 25, 28] by decide]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state151 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree151
  · change encodedSearch all diff 19 choices state152 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree152
  · change encodedSearch all diff 19 choices state153 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree153
  · change encodedSearch all diff 19 choices state154 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree154
end H5B44T4Defs
end E34C.High1x5

namespace E34C.High1x5
namespace H5B44T4Defs
def state156 : MaskPartial ℕ := ⟨[(some (1, 1), 22), (some (1, 0), 31), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 67671082, 3923143636⟩
theorem tree156 : encodedSearch all diff 19 choices state156 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state156 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state157 : MaskPartial ℕ := ⟨[(some (1, 1), 24), (some (1, 0), 31), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 1610794, 4286671828⟩
theorem tree157 : encodedSearch all diff 19 choices state157 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state157 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state158 : MaskPartial ℕ := ⟨[(some (1, 1), 25), (some (1, 0), 31), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 2659370, 3951193044⟩
theorem tree158 : encodedSearch all diff 19 choices state158 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state158 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state159 : MaskPartial ℕ := ⟨[(some (1, 1), 29), (some (1, 0), 31), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 693290, 4288703444⟩
theorem tree159 : encodedSearch all diff 19 choices state159 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state159 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state160 : MaskPartial ℕ := ⟨[(some (1, 0), 31), (some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 562218, 3917507540⟩
theorem tree160 : encodedSearch all diff 19 choices state160 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_local all diff 19 choices state160 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  rw [show encodedValidChoices all diff 19 choices state160 (some (1, 1)) = [22, 24, 25, 29] by decide]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state156 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree156
  · change encodedSearch all diff 19 choices state157 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree157
  · change encodedSearch all diff 19 choices state158 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree158
  · change encodedSearch all diff 19 choices state159 [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree159
def state161 : MaskPartial ℕ := ⟨[(some (1, 4), 12), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 37930, 27604⟩
theorem tree161 : encodedSearch all diff 19 choices state161 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_local all diff 19 choices state161 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  rw [show encodedValidChoices all diff 19 choices state161 (some (1, 0)) = [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] by decide]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state85 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree85
  · change encodedSearch all diff 19 choices state90 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree90
  · change encodedSearch all diff 19 choices state95 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree95
  · change encodedSearch all diff 19 choices state100 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree100
  · change encodedSearch all diff 19 choices state105 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree105
  · change encodedSearch all diff 19 choices state110 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree110
  · change encodedSearch all diff 19 choices state115 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree115
  · change encodedSearch all diff 19 choices state120 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree120
  · change encodedSearch all diff 19 choices state125 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree125
  · change encodedSearch all diff 19 choices state130 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree130
  · change encodedSearch all diff 19 choices state135 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree135
  · change encodedSearch all diff 19 choices state140 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree140
  · change encodedSearch all diff 19 choices state145 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree145
  · change encodedSearch all diff 19 choices state150 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree150
  · change encodedSearch all diff 19 choices state155 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree155
  · change encodedSearch all diff 19 choices state160 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree160
def state162 : MaskPartial ℕ := ⟨[(some (1, 0), 16), (some (1, 4), 15), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 2147521578, 26700756⟩
theorem tree162 : encodedSearch all diff 19 choices state162 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state162 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state163 : MaskPartial ℕ := ⟨[(some (1, 0), 17), (some (1, 4), 15), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 1073779754, 40594388⟩
theorem tree163 : encodedSearch all diff 19 choices state163 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state163 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state164 : MaskPartial ℕ := ⟨[(some (1, 0), 18), (some (1, 4), 15), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 536908842, 74279892⟩
theorem tree164 : encodedSearch all diff 19 choices state164 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state164 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state165 : MaskPartial ℕ := ⟨[(some (1, 0), 19), (some (1, 4), 15), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 268473386, 144600020⟩
theorem tree165 : encodedSearch all diff 19 choices state165 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state165 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state166 : MaskPartial ℕ := ⟨[(some (1, 0), 20), (some (1, 4), 15), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 134255658, 276392916⟩
theorem tree166 : encodedSearch all diff 19 choices state166 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state166 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state167 : MaskPartial ℕ := ⟨[(some (1, 0), 21), (some (1, 4), 15), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 67146794, 548826068⟩
theorem tree167 : encodedSearch all diff 19 choices state167 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state167 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
end H5B44T4Defs
end E34C.High1x5

namespace E34C.High1x5
namespace H5B44T4Defs
def state168 : MaskPartial ℕ := ⟨[(some (1, 0), 22), (some (1, 4), 15), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 33592362, 1087794132⟩
theorem tree168 : encodedSearch all diff 19 choices state168 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state168 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state169 : MaskPartial ℕ := ⟨[(some (1, 0), 23), (some (1, 4), 15), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 16815146, 2162781140⟩
theorem tree169 : encodedSearch all diff 19 choices state169 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state169 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state170 : MaskPartial ℕ := ⟨[(some (1, 0), 24), (some (1, 4), 15), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 8426538, 2533452756⟩
theorem tree170 : encodedSearch all diff 19 choices state170 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state170 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state171 : MaskPartial ℕ := ⟨[(some (1, 0), 25), (some (1, 4), 15), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 4232234, 1795320788⟩
theorem tree171 : encodedSearch all diff 19 choices state171 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state171 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state172 : MaskPartial ℕ := ⟨[(some (1, 0), 26), (some (1, 4), 15), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 2135082, 1829006292⟩
theorem tree172 : encodedSearch all diff 19 choices state172 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state172 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state173 : MaskPartial ℕ := ⟨[(some (1, 0), 27), (some (1, 4), 15), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 1086506, 2651352020⟩
theorem tree173 : encodedSearch all diff 19 choices state173 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state173 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state174 : MaskPartial ℕ := ⟨[(some (1, 0), 28), (some (1, 4), 15), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 562218, 2031119316⟩
theorem tree174 : encodedSearch all diff 19 choices state174 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state174 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state175 : MaskPartial ℕ := ⟨[(some (1, 0), 29), (some (1, 4), 15), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 300074, 3055578068⟩
theorem tree175 : encodedSearch all diff 19 choices state175 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state175 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state176 : MaskPartial ℕ := ⟨[(some (1, 0), 30), (some (1, 4), 15), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 169002, 3594546132⟩
theorem tree176 : encodedSearch all diff 19 choices state176 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state176 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state177 : MaskPartial ℕ := ⟨[(some (1, 0), 31), (some (1, 4), 15), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 103466, 3917507540⟩
theorem tree177 : encodedSearch all diff 19 choices state177 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state177 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state178 : MaskPartial ℕ := ⟨[(some (1, 4), 15), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 37930, 27604⟩
theorem tree178 : encodedSearch all diff 19 choices state178 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_local all diff 19 choices state178 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  rw [show encodedValidChoices all diff 19 choices state178 (some (1, 0)) = [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] by decide]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state162 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree162
  · change encodedSearch all diff 19 choices state163 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree163
  · change encodedSearch all diff 19 choices state164 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree164
  · change encodedSearch all diff 19 choices state165 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree165
  · change encodedSearch all diff 19 choices state166 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree166
  · change encodedSearch all diff 19 choices state167 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree167
  · change encodedSearch all diff 19 choices state168 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree168
  · change encodedSearch all diff 19 choices state169 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree169
  · change encodedSearch all diff 19 choices state170 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree170
  · change encodedSearch all diff 19 choices state171 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree171
  · change encodedSearch all diff 19 choices state172 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree172
  · change encodedSearch all diff 19 choices state173 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree173
  · change encodedSearch all diff 19 choices state174 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree174
  · change encodedSearch all diff 19 choices state175 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree175
  · change encodedSearch all diff 19 choices state176 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree176
  · change encodedSearch all diff 19 choices state177 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree177
def state179 : MaskPartial ℕ := ⟨[(some (1, 4), 16), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 103466, 26608596⟩
theorem tree179 : encodedSearch all diff 19 choices state179 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state179 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
end H5B44T4Defs
end E34C.High1x5

namespace E34C.High1x5
namespace H5B44T4Defs
def state180 : MaskPartial ℕ := ⟨[(some (1, 4), 17), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 169002, 40436692⟩
theorem tree180 : encodedSearch all diff 19 choices state180 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state180 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state181 : MaskPartial ℕ := ⟨[(some (1, 4), 18), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 300074, 73991124⟩
theorem tree181 : encodedSearch all diff 19 choices state181 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state181 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state182 : MaskPartial ℕ := ⟨[(some (1, 4), 19), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 562218, 144049108⟩
theorem tree182 : encodedSearch all diff 19 choices state182 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state182 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state183 : MaskPartial ℕ := ⟨[(some (1, 4), 20), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 1086506, 275317716⟩
theorem tree183 : encodedSearch all diff 19 choices state183 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state183 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state184 : MaskPartial ℕ := ⟨[(some (1, 4), 21), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 2135082, 546702292⟩
theorem tree184 : encodedSearch all diff 19 choices state184 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state184 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state185 : MaskPartial ℕ := ⟨[(some (1, 4), 22), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 4232234, 1083573204⟩
theorem tree185 : encodedSearch all diff 19 choices state185 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state185 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state186 : MaskPartial ℕ := ⟨[(some (1, 4), 23), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 8426538, 2154365908⟩
theorem tree186 : encodedSearch all diff 19 choices state186 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state186 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state187 : MaskPartial ℕ := ⟨[(some (1, 4), 24), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 16815146, 2516648916⟩
theorem tree187 : encodedSearch all diff 19 choices state187 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state187 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state188 : MaskPartial ℕ := ⟨[(some (1, 4), 25), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 33592362, 1761739732⟩
theorem tree188 : encodedSearch all diff 19 choices state188 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state188 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state189 : MaskPartial ℕ := ⟨[(some (1, 4), 26), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 67146794, 1761870804⟩
theorem tree189 : encodedSearch all diff 19 choices state189 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state189 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state190 : MaskPartial ℕ := ⟨[(some (1, 4), 27), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 134255658, 2517107668⟩
theorem tree190 : encodedSearch all diff 19 choices state190 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state190 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state191 : MaskPartial ℕ := ⟨[(some (1, 4), 28), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 268473386, 1762657236⟩
theorem tree191 : encodedSearch all diff 19 choices state191 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state191 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
end H5B44T4Defs
end E34C.High1x5

namespace E34C.High1x5
namespace H5B44T4Defs
def state192 : MaskPartial ℕ := ⟨[(some (1, 4), 29), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 536908842, 2518680532⟩
theorem tree192 : encodedSearch all diff 19 choices state192 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state192 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state193 : MaskPartial ℕ := ⟨[(some (1, 4), 30), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 1073779754, 2520777684⟩
theorem tree193 : encodedSearch all diff 19 choices state193 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state193 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state194 : MaskPartial ℕ := ⟨[(some (1, 4), 31), (some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 2147521578, 1769997268⟩
theorem tree194 : encodedSearch all diff 19 choices state194 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  rw [encodedSearch_cons_eq]
  rw [show encodedCrossPrune all diff state194 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false by decide]
  rfl
def state195 : MaskPartial ℕ := ⟨[(some (0, 3), 8), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 37930, 980⟩
theorem tree195 : encodedSearch all diff 19 choices state195 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_local all diff 19 choices state195 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  rw [show encodedValidChoices all diff 19 choices state195 (some (1, 4)) = [10, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] by decide]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state80 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree80
  · change encodedSearch all diff 19 choices state161 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree161
  · change encodedSearch all diff 19 choices state178 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree178
  · change encodedSearch all diff 19 choices state179 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree179
  · change encodedSearch all diff 19 choices state180 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree180
  · change encodedSearch all diff 19 choices state181 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree181
  · change encodedSearch all diff 19 choices state182 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree182
  · change encodedSearch all diff 19 choices state183 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree183
  · change encodedSearch all diff 19 choices state184 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree184
  · change encodedSearch all diff 19 choices state185 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree185
  · change encodedSearch all diff 19 choices state186 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree186
  · change encodedSearch all diff 19 choices state187 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree187
  · change encodedSearch all diff 19 choices state188 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree188
  · change encodedSearch all diff 19 choices state189 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree189
  · change encodedSearch all diff 19 choices state190 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree190
  · change encodedSearch all diff 19 choices state191 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree191
  · change encodedSearch all diff 19 choices state192 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree192
  · change encodedSearch all diff 19 choices state193 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree193
  · change encodedSearch all diff 19 choices state194 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree194
end H5B44T4Defs
end E34C.High1x5
