import High4AutoBase

namespace E34C.High4Auto
def state1 : MaskPartial ℕ := ⟨[(some (1, 4), 18), (some (0, 3), 16), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 9699370, 7012564⟩
theorem tree1 : encodedSearch all diff 19 choices state1 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1 (some (1, 0)) = [] by decide]
    decide
  rw [hactive]
  simp
def state2 : MaskPartial ℕ := ⟨[(some (1, 4), 20), (some (0, 3), 16), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 9699370, 7012564⟩
theorem tree2 : encodedSearch all diff 19 choices state2 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2 (some (1, 0)) = [] by decide]
    decide
  rw [hactive]
  simp
def state3 : MaskPartial ℕ := ⟨[(some (1, 4), 23), (some (0, 3), 16), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 9699370, 7012564⟩
theorem tree3 : encodedSearch all diff 19 choices state3 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state3 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state3 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state3 (some (1, 0)) = [] by decide]
    decide
  rw [hactive]
  simp
def state4 : MaskPartial ℕ := ⟨[(some (0, 3), 16), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 9699370, 196820⟩
theorem tree4 : encodedSearch all diff 19 choices state4 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state4 (some (1, 4)) (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state4 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [18, 20, 23] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state4 (some (1, 4)) = [18, 20, 23] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state1 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1
  · change encodedSearch all diff 19 choices state2 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2
  · change encodedSearch all diff 19 choices state3 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree3
def state29 : MaskPartial ℕ := ⟨[(some (1, 4), 19), (some (0, 3), 17), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 6815786, 9896148⟩
theorem tree29 : encodedSearch all diff 19 choices state29 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state29 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state29 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state29 (some (1, 0)) = [8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31] by decide]
    have hc0 : ([8, 9, 10, 11] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state29 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state29 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([24, 25, 26, 27] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state29 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state29 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([8, 9, 10, 11] ++ [12, 13, 14, 15] ++ [24, 25, 26, 27] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state29 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  simp
def state46 : MaskPartial ℕ := ⟨[(some (1, 4), 21), (some (0, 3), 17), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 6815786, 9896148⟩
theorem tree46 : encodedSearch all diff 19 choices state46 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state46 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state46 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state46 (some (1, 0)) = [8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31] by decide]
    have hc0 : ([8, 9, 10, 11] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state46 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state46 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([24, 25, 26, 27] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state46 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state46 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([8, 9, 10, 11] ++ [12, 13, 14, 15] ++ [24, 25, 26, 27] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state46 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  simp
def state63 : MaskPartial ℕ := ⟨[(some (1, 4), 22), (some (0, 3), 17), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 6815786, 9896148⟩
theorem tree63 : encodedSearch all diff 19 choices state63 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state63 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state63 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state63 (some (1, 0)) = [8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31] by decide]
    have hc0 : ([8, 9, 10, 11] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state63 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state63 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([24, 25, 26, 27] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state63 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state63 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([8, 9, 10, 11] ++ [12, 13, 14, 15] ++ [24, 25, 26, 27] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state63 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  simp
def state72 : MaskPartial ℕ := ⟨[(some (0, 3), 17), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 6815786, 196820⟩
theorem tree72 : encodedSearch all diff 19 choices state72 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state72 (some (1, 4)) (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state72 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [19, 21, 22] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state72 (some (1, 4)) = [8, 9, 10, 11, 12, 13, 14, 15, 19, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31] by decide]
    have hc0 : ([8, 9, 10, 11] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state72 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state72 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([19, 21, 22, 24] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state72 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [19, 21, 22] := by decide
    have hc3 : ([25, 26, 27, 28] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state72 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc4 : ([29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state72 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([8, 9, 10, 11] ++ [12, 13, 14, 15] ++ [19, 21, 22, 24] ++ [25, 26, 27, 28] ++ [29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state72 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [19, 21, 22]
    simp only [List.filter_append, hc0, hc1, hc2, hc3, hc4]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state29 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree29
  · change encodedSearch all diff 19 choices state46 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree46
  · change encodedSearch all diff 19 choices state63 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree63
end E34C.High4Auto

namespace E34C.High4Auto
def state81 : MaskPartial ℕ := ⟨[(some (1, 4), 16), (some (0, 3), 18), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 6357034, 10354900⟩
theorem tree81 : encodedSearch all diff 19 choices state81 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state81 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state81 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state81 (some (1, 0)) = [] by decide]
    decide
  rw [hactive]
  simp
def state98 : MaskPartial ℕ := ⟨[(some (1, 4), 21), (some (0, 3), 18), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 6357034, 10354900⟩
theorem tree98 : encodedSearch all diff 19 choices state98 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state98 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state98 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state98 (some (1, 0)) = [8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31] by decide]
    have hc0 : ([8, 9, 10, 11] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state98 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state98 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([24, 25, 26, 27] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state98 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state98 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([8, 9, 10, 11] ++ [12, 13, 14, 15] ++ [24, 25, 26, 27] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state98 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  simp
def state115 : MaskPartial ℕ := ⟨[(some (1, 4), 22), (some (0, 3), 18), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 6357034, 10354900⟩
theorem tree115 : encodedSearch all diff 19 choices state115 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state115 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state115 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state115 (some (1, 0)) = [8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31] by decide]
    have hc0 : ([8, 9, 10, 11] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state115 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state115 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([24, 25, 26, 27] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state115 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state115 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([8, 9, 10, 11] ++ [12, 13, 14, 15] ++ [24, 25, 26, 27] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state115 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  simp
def state124 : MaskPartial ℕ := ⟨[(some (0, 3), 18), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 6357034, 786644⟩
theorem tree124 : encodedSearch all diff 19 choices state124 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state124 (some (1, 4)) (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state124 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [16, 21, 22] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state124 (some (1, 4)) = [8, 9, 10, 11, 12, 13, 14, 15, 16, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31] by decide]
    have hc0 : ([8, 9, 10, 11] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state124 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state124 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([16, 21, 22, 24] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state124 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [16, 21, 22] := by decide
    have hc3 : ([25, 26, 27, 28] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state124 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc4 : ([29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state124 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([8, 9, 10, 11] ++ [12, 13, 14, 15] ++ [16, 21, 22, 24] ++ [25, 26, 27, 28] ++ [29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state124 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [16, 21, 22]
    simp only [List.filter_append, hc0, hc1, hc2, hc3, hc4]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state81 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree81
  · change encodedSearch all diff 19 choices state98 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree98
  · change encodedSearch all diff 19 choices state115 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree115
def state133 : MaskPartial ℕ := ⟨[(some (1, 4), 17), (some (0, 3), 19), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 9568298, 7143636⟩
theorem tree133 : encodedSearch all diff 19 choices state133 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state133 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state133 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state133 (some (1, 0)) = [] by decide]
    decide
  rw [hactive]
  simp
def state134 : MaskPartial ℕ := ⟨[(some (1, 4), 20), (some (0, 3), 19), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 9568298, 7143636⟩
theorem tree134 : encodedSearch all diff 19 choices state134 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state134 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state134 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state134 (some (1, 0)) = [] by decide]
    decide
  rw [hactive]
  simp
def state135 : MaskPartial ℕ := ⟨[(some (1, 4), 23), (some (0, 3), 19), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 9568298, 7143636⟩
theorem tree135 : encodedSearch all diff 19 choices state135 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state135 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state135 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state135 (some (1, 0)) = [] by decide]
    decide
  rw [hactive]
  simp
def state144 : MaskPartial ℕ := ⟨[(some (0, 3), 19), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 9568298, 786644⟩
theorem tree144 : encodedSearch all diff 19 choices state144 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state144 (some (1, 4)) (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state144 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [17, 20, 23] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state144 (some (1, 4)) = [8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 23, 24, 25, 26, 27, 28, 29, 30, 31] by decide]
    have hc0 : ([8, 9, 10, 11] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state144 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state144 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([17, 20, 23, 24] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state144 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [17, 20, 23] := by decide
    have hc3 : ([25, 26, 27, 28] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state144 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc4 : ([29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state144 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([8, 9, 10, 11] ++ [12, 13, 14, 15] ++ [17, 20, 23, 24] ++ [25, 26, 27, 28] ++ [29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state144 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [17, 20, 23]
    simp only [List.filter_append, hc0, hc1, hc2, hc3, hc4]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state133 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree133
  · change encodedSearch all diff 19 choices state134 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree134
  · change encodedSearch all diff 19 choices state135 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree135
end E34C.High4Auto

namespace E34C.High4Auto
def state153 : MaskPartial ℕ := ⟨[(some (1, 4), 16), (some (0, 3), 20), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 4784170, 11927764⟩
theorem tree153 : encodedSearch all diff 19 choices state153 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state153 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state153 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state153 (some (1, 0)) = [] by decide]
    decide
  rw [hactive]
  simp
def state170 : MaskPartial ℕ := ⟨[(some (1, 4), 19), (some (0, 3), 20), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 4784170, 11927764⟩
theorem tree170 : encodedSearch all diff 19 choices state170 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state170 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state170 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state170 (some (1, 0)) = [8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31] by decide]
    have hc0 : ([8, 9, 10, 11] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state170 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state170 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([24, 25, 26, 27] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state170 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state170 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([8, 9, 10, 11] ++ [12, 13, 14, 15] ++ [24, 25, 26, 27] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state170 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  simp
def state187 : MaskPartial ℕ := ⟨[(some (1, 4), 22), (some (0, 3), 20), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 4784170, 11927764⟩
theorem tree187 : encodedSearch all diff 19 choices state187 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state187 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state187 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state187 (some (1, 0)) = [8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31] by decide]
    have hc0 : ([8, 9, 10, 11] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state187 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state187 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([24, 25, 26, 27] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state187 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state187 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([8, 9, 10, 11] ++ [12, 13, 14, 15] ++ [24, 25, 26, 27] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state187 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  simp
def state196 : MaskPartial ℕ := ⟨[(some (0, 3), 20), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 4784170, 3145940⟩
theorem tree196 : encodedSearch all diff 19 choices state196 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state196 (some (1, 4)) (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state196 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [16, 19, 22] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state196 (some (1, 4)) = [8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 22, 24, 25, 26, 27, 28, 29, 30, 31] by decide]
    have hc0 : ([8, 9, 10, 11] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state196 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state196 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([16, 19, 22, 24] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state196 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [16, 19, 22] := by decide
    have hc3 : ([25, 26, 27, 28] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state196 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc4 : ([29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state196 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([8, 9, 10, 11] ++ [12, 13, 14, 15] ++ [16, 19, 22, 24] ++ [25, 26, 27, 28] ++ [29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state196 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [16, 19, 22]
    simp only [List.filter_append, hc0, hc1, hc2, hc3, hc4]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state153 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree153
  · change encodedSearch all diff 19 choices state170 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree170
  · change encodedSearch all diff 19 choices state187 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree187
def state205 : MaskPartial ℕ := ⟨[(some (1, 4), 17), (some (0, 3), 21), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 8781866, 7930068⟩
theorem tree205 : encodedSearch all diff 19 choices state205 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state205 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state205 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state205 (some (1, 0)) = [] by decide]
    decide
  rw [hactive]
  simp
def state206 : MaskPartial ℕ := ⟨[(some (1, 4), 18), (some (0, 3), 21), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 8781866, 7930068⟩
theorem tree206 : encodedSearch all diff 19 choices state206 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state206 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state206 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state206 (some (1, 0)) = [] by decide]
    decide
  rw [hactive]
  simp
def state207 : MaskPartial ℕ := ⟨[(some (1, 4), 23), (some (0, 3), 21), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 8781866, 7930068⟩
theorem tree207 : encodedSearch all diff 19 choices state207 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state207 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state207 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state207 (some (1, 0)) = [] by decide]
    decide
  rw [hactive]
  simp
def state216 : MaskPartial ℕ := ⟨[(some (0, 3), 21), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 8781866, 3145940⟩
theorem tree216 : encodedSearch all diff 19 choices state216 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state216 (some (1, 4)) (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state216 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [17, 18, 23] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state216 (some (1, 4)) = [8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 23, 24, 25, 26, 27, 28, 29, 30, 31] by decide]
    have hc0 : ([8, 9, 10, 11] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state216 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state216 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([17, 18, 23, 24] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state216 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [17, 18, 23] := by decide
    have hc3 : ([25, 26, 27, 28] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state216 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc4 : ([29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state216 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([8, 9, 10, 11] ++ [12, 13, 14, 15] ++ [17, 18, 23, 24] ++ [25, 26, 27, 28] ++ [29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state216 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [17, 18, 23]
    simp only [List.filter_append, hc0, hc1, hc2, hc3, hc4]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state205 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree205
  · change encodedSearch all diff 19 choices state206 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree206
  · change encodedSearch all diff 19 choices state207 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree207
end E34C.High4Auto

namespace E34C.High4Auto
def state225 : MaskPartial ℕ := ⟨[(some (1, 4), 17), (some (0, 3), 22), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 1441834, 15270100⟩
theorem tree225 : encodedSearch all diff 19 choices state225 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state225 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state225 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state225 (some (1, 0)) = [] by decide]
    decide
  rw [hactive]
  simp
def state226 : MaskPartial ℕ := ⟨[(some (1, 4), 18), (some (0, 3), 22), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 1441834, 15270100⟩
theorem tree226 : encodedSearch all diff 19 choices state226 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state226 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state226 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state226 (some (1, 0)) = [] by decide]
    decide
  rw [hactive]
  simp
def state227 : MaskPartial ℕ := ⟨[(some (1, 4), 20), (some (0, 3), 22), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 1441834, 15270100⟩
theorem tree227 : encodedSearch all diff 19 choices state227 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state227 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state227 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state227 (some (1, 0)) = [] by decide]
    decide
  rw [hactive]
  simp
def state236 : MaskPartial ℕ := ⟨[(some (0, 3), 22), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 1441834, 12583124⟩
theorem tree236 : encodedSearch all diff 19 choices state236 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state236 (some (1, 4)) (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state236 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [17, 18, 20] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state236 (some (1, 4)) = [8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 24, 25, 26, 27, 28, 29, 30, 31] by decide]
    have hc0 : ([8, 9, 10, 11] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state236 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state236 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([17, 18, 20, 24] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state236 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [17, 18, 20] := by decide
    have hc3 : ([25, 26, 27, 28] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state236 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc4 : ([29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state236 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([8, 9, 10, 11] ++ [12, 13, 14, 15] ++ [17, 18, 20, 24] ++ [25, 26, 27, 28] ++ [29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state236 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [17, 18, 20]
    simp only [List.filter_append, hc0, hc1, hc2, hc3, hc4]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state225 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree225
  · change encodedSearch all diff 19 choices state226 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree226
  · change encodedSearch all diff 19 choices state227 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree227
def state245 : MaskPartial ℕ := ⟨[(some (1, 4), 16), (some (0, 3), 23), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 2687018, 14024916⟩
theorem tree245 : encodedSearch all diff 19 choices state245 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state245 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state245 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state245 (some (1, 0)) = [] by decide]
    decide
  rw [hactive]
  simp
def state262 : MaskPartial ℕ := ⟨[(some (1, 4), 19), (some (0, 3), 23), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 2687018, 14024916⟩
theorem tree262 : encodedSearch all diff 19 choices state262 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state262 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state262 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state262 (some (1, 0)) = [8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31] by decide]
    have hc0 : ([8, 9, 10, 11] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state262 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state262 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([24, 25, 26, 27] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state262 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state262 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([8, 9, 10, 11] ++ [12, 13, 14, 15] ++ [24, 25, 26, 27] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state262 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  simp
def state279 : MaskPartial ℕ := ⟨[(some (1, 4), 21), (some (0, 3), 23), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 2687018, 14024916⟩
theorem tree279 : encodedSearch all diff 19 choices state279 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state279 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state279 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state279 (some (1, 0)) = [8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31] by decide]
    have hc0 : ([8, 9, 10, 11] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state279 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state279 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([24, 25, 26, 27] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state279 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state279 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([8, 9, 10, 11] ++ [12, 13, 14, 15] ++ [24, 25, 26, 27] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state279 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  simp
def state288 : MaskPartial ℕ := ⟨[(some (0, 3), 23), (some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 2687018, 12583124⟩
theorem tree288 : encodedSearch all diff 19 choices state288 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state288 (some (1, 4)) (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state288 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [16, 19, 21] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state288 (some (1, 4)) = [8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 21, 24, 25, 26, 27, 28, 29, 30, 31] by decide]
    have hc0 : ([8, 9, 10, 11] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state288 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state288 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([16, 19, 21, 24] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state288 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [16, 19, 21] := by decide
    have hc3 : ([25, 26, 27, 28] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state288 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc4 : ([29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state288 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([8, 9, 10, 11] ++ [12, 13, 14, 15] ++ [16, 19, 21, 24] ++ [25, 26, 27, 28] ++ [29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state288 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [16, 19, 21]
    simp only [List.filter_append, hc0, hc1, hc2, hc3, hc4]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state245 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree245
  · change encodedSearch all diff 19 choices state262 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree262
  · change encodedSearch all diff 19 choices state279 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree279
end E34C.High4Auto

namespace E34C.High4Auto
def state289 : MaskPartial ℕ := ⟨[(some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 42, 212⟩
theorem tree289 : encodedSearch all diff 19 choices state289 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state289 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state289 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [16, 17, 18, 19, 20, 21, 22, 23] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state289 (some (0, 3)) = [8, 16, 17, 18, 19, 20, 21, 22, 23] by decide]
    have hc0 : ([8, 16, 17, 18] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state289 (some (0, 3)) a) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [16, 17, 18] := by decide
    have hc1 : ([19, 20, 21, 22] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state289 (some (0, 3)) a) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [19, 20, 21, 22] := by decide
    have hc2 : ([23] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state289 (some (0, 3)) a) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [23] := by decide
    change ([8, 16, 17, 18] ++ [19, 20, 21, 22] ++ [23]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state289 (some (0, 3)) a) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [16, 17, 18, 19, 20, 21, 22, 23]
    simp only [List.filter_append, hc0, hc1, hc2]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state4 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree4
  · change encodedSearch all diff 19 choices state72 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree72
  · change encodedSearch all diff 19 choices state124 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree124
  · change encodedSearch all diff 19 choices state144 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree144
  · change encodedSearch all diff 19 choices state196 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree196
  · change encodedSearch all diff 19 choices state216 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree216
  · change encodedSearch all diff 19 choices state236 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree236
  · change encodedSearch all diff 19 choices state288 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree288
def state303 : MaskPartial ℕ := ⟨[(some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 335549482, 50332500⟩
theorem tree303 : encodedSearch all diff 19 choices state303 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state303 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state303 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state303 (some (0, 3)) = [7, 9, 15, 18, 19, 20, 21, 22, 23, 24, 25, 30, 31] by decide]
    have hc0 : ([7, 9, 15, 18] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state303 (some (0, 3)) a) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([19, 20, 21, 22] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state303 (some (0, 3)) a) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([23, 24, 25, 30] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state303 (some (0, 3)) a) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state303 (some (0, 3)) a) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([7, 9, 15, 18] ++ [19, 20, 21, 22] ++ [23, 24, 25, 30] ++ [31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state303 (some (0, 3)) a) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  simp
def state304 : MaskPartial ℕ := ⟨[(some (1, 4), 18), (some (0, 3), 7), (some (0, 2), 16), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 9699370, 7012564⟩
theorem tree304 : encodedSearch all diff 19 choices state304 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state304 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state304 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state304 (some (1, 0)) = [] by decide]
    decide
  rw [hactive]
  simp
def state305 : MaskPartial ℕ := ⟨[(some (1, 4), 20), (some (0, 3), 7), (some (0, 2), 16), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 9699370, 7012564⟩
theorem tree305 : encodedSearch all diff 19 choices state305 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state305 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state305 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state305 (some (1, 0)) = [] by decide]
    decide
  rw [hactive]
  simp
def state306 : MaskPartial ℕ := ⟨[(some (1, 4), 23), (some (0, 3), 7), (some (0, 2), 16), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 9699370, 7012564⟩
theorem tree306 : encodedSearch all diff 19 choices state306 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state306 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state306 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state306 (some (1, 0)) = [] by decide]
    decide
  rw [hactive]
  simp
def state307 : MaskPartial ℕ := ⟨[(some (0, 3), 7), (some (0, 2), 16), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 9699370, 196820⟩
theorem tree307 : encodedSearch all diff 19 choices state307 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state307 (some (1, 4)) (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state307 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [18, 20, 23] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state307 (some (1, 4)) = [18, 20, 23] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state304 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree304
  · change encodedSearch all diff 19 choices state305 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree305
  · change encodedSearch all diff 19 choices state306 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree306
def state308 : MaskPartial ℕ := ⟨[(some (0, 3), 17), (some (0, 2), 16), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 3932202, 196692⟩
theorem tree308 : encodedSearch all diff 19 choices state308 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state308 (some (1, 4)) (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state308 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state308 (some (1, 4)) = [] by decide]
    decide
  rw [hactive]
  simp
def state309 : MaskPartial ℕ := ⟨[(some (0, 3), 23), (some (0, 2), 16), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 3932330, 12779604⟩
theorem tree309 : encodedSearch all diff 19 choices state309 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state309 (some (1, 4)) (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state309 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state309 (some (1, 4)) = [] by decide]
    decide
  rw [hactive]
  simp
end E34C.High4Auto
