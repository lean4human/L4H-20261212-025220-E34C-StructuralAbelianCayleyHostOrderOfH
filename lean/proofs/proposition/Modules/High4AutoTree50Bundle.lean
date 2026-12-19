import High4AutoTree45Bundle

namespace E34C.High4Auto
def state2826 : MaskPartial ℕ := ⟨[(some (1, 4), 21), (some (0, 3), 18), (some (0, 2), 4), (some (0, 1), 2), (some (0, 0), 17), (some (0, 4), 1), (none, 0)], 6357066, 10354868⟩
theorem tree2826 : encodedSearch all diff 19 choices state2826 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2826 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2826 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2826 (some (1, 0)) = [8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31] by decide]
    have hc0 : ([8, 9, 10, 11] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2826 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2826 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([24, 25, 26, 27] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2826 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2826 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([8, 9, 10, 11] ++ [12, 13, 14, 15] ++ [24, 25, 26, 27] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2826 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  simp
def state2843 : MaskPartial ℕ := ⟨[(some (1, 4), 22), (some (0, 3), 18), (some (0, 2), 4), (some (0, 1), 2), (some (0, 0), 17), (some (0, 4), 1), (none, 0)], 6357066, 10354868⟩
theorem tree2843 : encodedSearch all diff 19 choices state2843 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2843 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2843 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2843 (some (1, 0)) = [8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31] by decide]
    have hc0 : ([8, 9, 10, 11] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2843 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2843 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([24, 25, 26, 27] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2843 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2843 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([8, 9, 10, 11] ++ [12, 13, 14, 15] ++ [24, 25, 26, 27] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2843 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  simp
def state2852 : MaskPartial ℕ := ⟨[(some (0, 3), 18), (some (0, 2), 4), (some (0, 1), 2), (some (0, 0), 17), (some (0, 4), 1), (none, 0)], 6357066, 917556⟩
theorem tree2852 : encodedSearch all diff 19 choices state2852 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2852 (some (1, 4)) (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2852 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [6, 21, 22] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2852 (some (1, 4)) = [6, 8, 9, 10, 11, 12, 13, 14, 15, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31] by decide]
    have hc0 : ([6, 8, 9, 10] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2852 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [6] := by decide
    have hc1 : ([11, 12, 13, 14] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2852 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([15, 21, 22, 24] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2852 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [21, 22] := by decide
    have hc3 : ([25, 26, 27, 28] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2852 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc4 : ([29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2852 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([6, 8, 9, 10] ++ [11, 12, 13, 14] ++ [15, 21, 22, 24] ++ [25, 26, 27, 28] ++ [29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2852 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [6, 21, 22]
    simp only [List.filter_append, hc0, hc1, hc2, hc3, hc4]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state2801 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2801
  · change encodedSearch all diff 19 choices state2826 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2826
  · change encodedSearch all diff 19 choices state2843 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2843
def state2869 : MaskPartial ℕ := ⟨[(some (0, 3), 22), (some (0, 2), 4), (some (0, 1), 2), (some (0, 0), 17), (some (0, 4), 1), (none, 0)], 3473610, 13238324⟩
theorem tree2869 : encodedSearch all diff 19 choices state2869 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2869 (some (1, 4)) (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2869 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2869 (some (1, 4)) = [8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31] by decide]
    have hc0 : ([8, 9, 10, 11] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2869 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2869 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([24, 25, 26, 27] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2869 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2869 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([8, 9, 10, 11] ++ [12, 13, 14, 15] ++ [24, 25, 26, 27] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2869 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  simp
def state2870 : MaskPartial ℕ := ⟨[(some (0, 2), 4), (some (0, 1), 2), (some (0, 0), 17), (some (0, 4), 1), (none, 0)], 2162762, 655412⟩
theorem tree2870 : encodedSearch all diff 19 choices state2870 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2870 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2870 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [5, 18, 22] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2870 (some (0, 3)) = [5, 18, 22] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state2784 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2784
  · change encodedSearch all diff 19 choices state2852 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2852
  · change encodedSearch all diff 19 choices state2869 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2869
def state2887 : MaskPartial ℕ := ⟨[(some (1, 4), 6), (some (0, 3), 4), (some (0, 2), 18), (some (0, 1), 2), (some (0, 0), 17), (some (0, 4), 1), (none, 0)], 6357066, 10354868⟩
theorem tree2887 : encodedSearch all diff 19 choices state2887 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2887 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2887 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2887 (some (1, 0)) = [8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31] by decide]
    have hc0 : ([8, 9, 10, 11] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2887 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2887 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([24, 25, 26, 27] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2887 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2887 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([8, 9, 10, 11] ++ [12, 13, 14, 15] ++ [24, 25, 26, 27] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2887 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  simp
def state2912 : MaskPartial ℕ := ⟨[(some (1, 4), 21), (some (0, 3), 4), (some (0, 2), 18), (some (0, 1), 2), (some (0, 0), 17), (some (0, 4), 1), (none, 0)], 6357066, 10354868⟩
theorem tree2912 : encodedSearch all diff 19 choices state2912 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2912 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2912 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2912 (some (1, 0)) = [8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31] by decide]
    have hc0 : ([8, 9, 10, 11] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2912 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2912 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([24, 25, 26, 27] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2912 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2912 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([8, 9, 10, 11] ++ [12, 13, 14, 15] ++ [24, 25, 26, 27] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2912 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  simp
def state2929 : MaskPartial ℕ := ⟨[(some (1, 4), 22), (some (0, 3), 4), (some (0, 2), 18), (some (0, 1), 2), (some (0, 0), 17), (some (0, 4), 1), (none, 0)], 6357066, 10354868⟩
theorem tree2929 : encodedSearch all diff 19 choices state2929 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2929 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2929 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2929 (some (1, 0)) = [8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31] by decide]
    have hc0 : ([8, 9, 10, 11] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2929 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2929 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([24, 25, 26, 27] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2929 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2929 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([8, 9, 10, 11] ++ [12, 13, 14, 15] ++ [24, 25, 26, 27] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2929 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  simp
end E34C.High4Auto

namespace E34C.High4Auto
def state2938 : MaskPartial ℕ := ⟨[(some (0, 3), 4), (some (0, 2), 18), (some (0, 1), 2), (some (0, 0), 17), (some (0, 4), 1), (none, 0)], 6357066, 917556⟩
theorem tree2938 : encodedSearch all diff 19 choices state2938 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2938 (some (1, 4)) (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2938 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [6, 21, 22] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2938 (some (1, 4)) = [6, 8, 9, 10, 11, 12, 13, 14, 15, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31] by decide]
    have hc0 : ([6, 8, 9, 10] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2938 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [6] := by decide
    have hc1 : ([11, 12, 13, 14] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2938 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([15, 21, 22, 24] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2938 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [21, 22] := by decide
    have hc3 : ([25, 26, 27, 28] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2938 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc4 : ([29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2938 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([6, 8, 9, 10] ++ [11, 12, 13, 14] ++ [15, 21, 22, 24] ++ [25, 26, 27, 28] ++ [29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2938 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [6, 21, 22]
    simp only [List.filter_append, hc0, hc1, hc2, hc3, hc4]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state2887 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2887
  · change encodedSearch all diff 19 choices state2912 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2912
  · change encodedSearch all diff 19 choices state2929 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2929
def state2939 : MaskPartial ℕ := ⟨[(some (0, 2), 18), (some (0, 1), 2), (some (0, 0), 17), (some (0, 4), 1), (none, 0)], 65546, 917508⟩
theorem tree2939 : encodedSearch all diff 19 choices state2939 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2939 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2939 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [4] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2939 (some (0, 3)) = [4] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 19 choices state2938 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree2938
def state2940 : MaskPartial ℕ := ⟨[(some (0, 1), 2), (some (0, 0), 17), (some (0, 4), 1), (none, 0)], 65546, 655364⟩
theorem tree2940 : encodedSearch all diff 19 choices state2940 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2940 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2940 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [4, 18] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2940 (some (0, 2)) = [4, 18] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl
  · change encodedSearch all diff 19 choices state2870 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2870
  · change encodedSearch all diff 19 choices state2939 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2939
def state2941 : MaskPartial ℕ := ⟨[(some (0, 0), 17), (some (0, 4), 1), (none, 0)], 65538, 131072⟩
theorem tree2941 : encodedSearch all diff 19 choices state2941 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2941 (some (0, 1)) (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2941 (some (0, 1)) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [2] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2941 (some (0, 1)) = [2] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 19 choices state2940 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree2940
def state2942 : MaskPartial ℕ := ⟨[(some (0, 4), 1), (none, 0)], 2, 0⟩
theorem tree2942 : encodedSearch all diff 19 choices state2942 [some (0, 0), some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2942 (some (0, 0)) (some (0, 1)) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2942 (some (0, 0)) [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [2, 8, 16, 17] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2942 (some (0, 0)) = [2, 8, 16, 17] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state1656 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1656
  · change encodedSearch all diff 19 choices state2677 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2677
  · change encodedSearch all diff 19 choices state2767 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2767
  · change encodedSearch all diff 19 choices state2941 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2941
def state2954 : MaskPartial ℕ := ⟨[(some (0, 2), 4), (some (0, 1), 2), (some (0, 0), 1), (some (0, 4), 8), (none, 0)], 117442400, 268439582⟩
theorem tree2954 : encodedSearch all diff 19 choices state2954 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2954 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2954 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2954 (some (0, 3)) = [11, 12, 15, 19, 20, 21, 22, 23, 27, 28, 31] by decide]
    have hc0 : ([11, 12, 15, 19] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2954 (some (0, 3)) a) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([20, 21, 22, 23] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2954 (some (0, 3)) a) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([27, 28, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2954 (some (0, 3)) a) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([11, 12, 15, 19] ++ [20, 21, 22, 23] ++ [27, 28, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2954 (some (0, 3)) a) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1, hc2]
    rfl
  rw [hactive]
  simp
def state2973 : MaskPartial ℕ := ⟨[(some (0, 3), 19), (some (0, 2), 11), (some (0, 1), 2), (some (0, 0), 1), (some (0, 4), 8), (none, 0)], 117835520, 134744078⟩
theorem tree2973 : encodedSearch all diff 19 choices state2973 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2973 (some (1, 4)) (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2973 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2973 (some (1, 4)) = [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31] by decide]
    have hc0 : ([4, 5, 6, 7] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2973 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2973 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([20, 21, 22, 23] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2973 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2973 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([4, 5, 6, 7] ++ [12, 13, 14, 15] ++ [20, 21, 22, 23] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2973 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  simp
def state2990 : MaskPartial ℕ := ⟨[(some (0, 3), 27), (some (0, 2), 11), (some (0, 1), 2), (some (0, 0), 1), (some (0, 4), 8), (none, 0)], 117507840, 134744078⟩
theorem tree2990 : encodedSearch all diff 19 choices state2990 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2990 (some (1, 4)) (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2990 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2990 (some (1, 4)) = [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31] by decide]
    have hc0 : ([4, 5, 6, 7] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2990 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2990 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([20, 21, 22, 23] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2990 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2990 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([4, 5, 6, 7] ++ [12, 13, 14, 15] ++ [20, 21, 22, 23] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2990 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  simp
end E34C.High4Auto

namespace E34C.High4Auto
def state2991 : MaskPartial ℕ := ⟨[(some (0, 2), 11), (some (0, 1), 2), (some (0, 0), 1), (some (0, 4), 8), (none, 0)], 117442304, 134219790⟩
theorem tree2991 : encodedSearch all diff 19 choices state2991 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2991 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2991 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [19, 27] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2991 (some (0, 3)) = [4, 12, 19, 27] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl
  · change encodedSearch all diff 19 choices state2973 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2973
  · change encodedSearch all diff 19 choices state2990 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2990
def state3010 : MaskPartial ℕ := ⟨[(some (0, 3), 11), (some (0, 2), 19), (some (0, 1), 2), (some (0, 0), 1), (some (0, 4), 8), (none, 0)], 117835520, 134744078⟩
theorem tree3010 : encodedSearch all diff 19 choices state3010 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state3010 (some (1, 4)) (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state3010 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state3010 (some (1, 4)) = [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31] by decide]
    have hc0 : ([4, 5, 6, 7] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3010 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3010 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([20, 21, 22, 23] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3010 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3010 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([4, 5, 6, 7] ++ [12, 13, 14, 15] ++ [20, 21, 22, 23] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3010 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  simp
def state3028 : MaskPartial ℕ := ⟨[(some (0, 3), 27), (some (0, 2), 19), (some (0, 1), 2), (some (0, 0), 1), (some (0, 4), 8), (none, 0)], 117835520, 134744078⟩
theorem tree3028 : encodedSearch all diff 19 choices state3028 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state3028 (some (1, 4)) (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state3028 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state3028 (some (1, 4)) = [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31] by decide]
    have hc0 : ([4, 5, 6, 7] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3028 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3028 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([20, 21, 22, 23] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3028 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3028 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([4, 5, 6, 7] ++ [12, 13, 14, 15] ++ [20, 21, 22, 23] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3028 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  simp
def state3029 : MaskPartial ℕ := ⟨[(some (0, 2), 19), (some (0, 1), 2), (some (0, 0), 1), (some (0, 4), 8), (none, 0)], 117835520, 134744078⟩
theorem tree3029 : encodedSearch all diff 19 choices state3029 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state3029 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state3029 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [11, 27] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state3029 (some (0, 3)) = [4, 11, 12, 27] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl
  · change encodedSearch all diff 19 choices state3010 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree3010
  · change encodedSearch all diff 19 choices state3028 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree3028
def state3047 : MaskPartial ℕ := ⟨[(some (0, 3), 11), (some (0, 2), 27), (some (0, 1), 2), (some (0, 0), 1), (some (0, 4), 8), (none, 0)], 117507840, 134744078⟩
theorem tree3047 : encodedSearch all diff 19 choices state3047 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state3047 (some (1, 4)) (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state3047 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state3047 (some (1, 4)) = [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31] by decide]
    have hc0 : ([4, 5, 6, 7] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3047 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3047 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([20, 21, 22, 23] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3047 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3047 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([4, 5, 6, 7] ++ [12, 13, 14, 15] ++ [20, 21, 22, 23] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3047 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  simp
def state3065 : MaskPartial ℕ := ⟨[(some (0, 3), 19), (some (0, 2), 27), (some (0, 1), 2), (some (0, 0), 1), (some (0, 4), 8), (none, 0)], 117835520, 134744078⟩
theorem tree3065 : encodedSearch all diff 19 choices state3065 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state3065 (some (1, 4)) (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state3065 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state3065 (some (1, 4)) = [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31] by decide]
    have hc0 : ([4, 5, 6, 7] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3065 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3065 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([20, 21, 22, 23] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3065 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3065 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([4, 5, 6, 7] ++ [12, 13, 14, 15] ++ [20, 21, 22, 23] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3065 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  simp
def state3066 : MaskPartial ℕ := ⟨[(some (0, 2), 27), (some (0, 1), 2), (some (0, 0), 1), (some (0, 4), 8), (none, 0)], 117442304, 134744078⟩
theorem tree3066 : encodedSearch all diff 19 choices state3066 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state3066 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state3066 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [11, 19] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state3066 (some (0, 3)) = [4, 11, 12, 19] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl
  · change encodedSearch all diff 19 choices state3047 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree3047
  · change encodedSearch all diff 19 choices state3065 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree3065
def state3067 : MaskPartial ℕ := ⟨[(some (0, 1), 2), (some (0, 0), 1), (some (0, 4), 8), (none, 0)], 117442304, 14⟩
theorem tree3067 : encodedSearch all diff 19 choices state3067 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state3067 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state3067 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [4, 11, 19, 27] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state3067 (some (0, 2)) = [4, 11, 12, 19, 27] by decide]
    have hc0 : ([4, 11, 12, 19] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3067 (some (0, 2)) a) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [4, 11, 19] := by decide
    have hc1 : ([27] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3067 (some (0, 2)) a) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [27] := by decide
    change ([4, 11, 12, 19] ++ [27]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3067 (some (0, 2)) a) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [4, 11, 19, 27]
    simp only [List.filter_append, hc0, hc1]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state2954 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2954
  · change encodedSearch all diff 19 choices state2991 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2991
  · change encodedSearch all diff 19 choices state3029 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree3029
  · change encodedSearch all diff 19 choices state3066 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree3066
end E34C.High4Auto

namespace E34C.High4Auto
def state3086 : MaskPartial ℕ := ⟨[(some (0, 3), 18), (some (0, 2), 3), (some (0, 1), 10), (some (0, 0), 1), (some (0, 4), 8), (none, 0)], 50987780, 201591818⟩
theorem tree3086 : encodedSearch all diff 19 choices state3086 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state3086 (some (1, 4)) (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state3086 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state3086 (some (1, 4)) = [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31] by decide]
    have hc0 : ([4, 5, 6, 7] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3086 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3086 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([20, 21, 22, 23] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3086 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3086 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([4, 5, 6, 7] ++ [12, 13, 14, 15] ++ [20, 21, 22, 23] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3086 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  simp
def state3103 : MaskPartial ℕ := ⟨[(some (0, 3), 19), (some (0, 2), 3), (some (0, 1), 10), (some (0, 0), 1), (some (0, 4), 8), (none, 0)], 50660100, 201853962⟩
theorem tree3103 : encodedSearch all diff 19 choices state3103 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state3103 (some (1, 4)) (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state3103 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state3103 (some (1, 4)) = [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31] by decide]
    have hc0 : ([4, 5, 6, 7] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3103 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3103 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([20, 21, 22, 23] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3103 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3103 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([4, 5, 6, 7] ++ [12, 13, 14, 15] ++ [20, 21, 22, 23] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3103 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  simp
def state3104 : MaskPartial ℕ := ⟨[(some (0, 2), 3), (some (0, 1), 10), (some (0, 0), 1), (some (0, 4), 8), (none, 0)], 50332420, 201329674⟩
theorem tree3104 : encodedSearch all diff 19 choices state3104 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state3104 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state3104 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [18, 19] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state3104 (some (0, 3)) = [4, 12, 18, 19] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl
  · change encodedSearch all diff 19 choices state3086 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree3086
  · change encodedSearch all diff 19 choices state3103 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree3103
def state3123 : MaskPartial ℕ := ⟨[(some (0, 3), 3), (some (0, 2), 18), (some (0, 1), 10), (some (0, 0), 1), (some (0, 4), 8), (none, 0)], 50987780, 201591818⟩
theorem tree3123 : encodedSearch all diff 19 choices state3123 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state3123 (some (1, 4)) (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state3123 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state3123 (some (1, 4)) = [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31] by decide]
    have hc0 : ([4, 5, 6, 7] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3123 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3123 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([20, 21, 22, 23] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3123 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3123 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([4, 5, 6, 7] ++ [12, 13, 14, 15] ++ [20, 21, 22, 23] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3123 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  simp
def state3126 : MaskPartial ℕ := ⟨[(some (0, 2), 18), (some (0, 1), 10), (some (0, 0), 1), (some (0, 4), 8), (none, 0)], 50856708, 201591810⟩
theorem tree3126 : encodedSearch all diff 19 choices state3126 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state3126 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state3126 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [3] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state3126 (some (0, 3)) = [3, 4, 12] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 19 choices state3123 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree3123
def state3143 : MaskPartial ℕ := ⟨[(some (0, 3), 3), (some (0, 2), 19), (some (0, 1), 10), (some (0, 0), 1), (some (0, 4), 8), (none, 0)], 50660100, 201853962⟩
theorem tree3143 : encodedSearch all diff 19 choices state3143 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state3143 (some (1, 4)) (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state3143 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state3143 (some (1, 4)) = [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31] by decide]
    have hc0 : ([4, 5, 6, 7] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3143 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3143 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([20, 21, 22, 23] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3143 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3143 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([4, 5, 6, 7] ++ [12, 13, 14, 15] ++ [20, 21, 22, 23] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3143 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  simp
def state3146 : MaskPartial ℕ := ⟨[(some (0, 2), 19), (some (0, 1), 10), (some (0, 0), 1), (some (0, 4), 8), (none, 0)], 50594564, 201853954⟩
theorem tree3146 : encodedSearch all diff 19 choices state3146 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state3146 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state3146 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [3] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state3146 (some (0, 3)) = [3, 4, 12] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 19 choices state3143 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree3143
def state3147 : MaskPartial ℕ := ⟨[(some (0, 1), 10), (some (0, 0), 1), (some (0, 4), 8), (none, 0)], 50332420, 201329666⟩
theorem tree3147 : encodedSearch all diff 19 choices state3147 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state3147 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state3147 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [3, 18, 19] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state3147 (some (0, 2)) = [3, 4, 12, 18, 19] by decide]
    have hc0 : ([3, 4, 12, 18] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3147 (some (0, 2)) a) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [3, 18] := by decide
    have hc1 : ([19] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3147 (some (0, 2)) a) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [19] := by decide
    change ([3, 4, 12, 18] ++ [19]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3147 (some (0, 2)) a) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [3, 18, 19]
    simp only [List.filter_append, hc0, hc1]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state3104 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree3104
  · change encodedSearch all diff 19 choices state3126 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree3126
  · change encodedSearch all diff 19 choices state3146 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree3146
end E34C.High4Auto

namespace E34C.High4Auto
def state3149 : MaskPartial ℕ := ⟨[(some (0, 2), 2), (some (0, 1), 16), (some (0, 0), 1), (some (0, 4), 8), (none, 0)], 50594568, 67306502⟩
theorem tree3149 : encodedSearch all diff 19 choices state3149 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state3149 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state3149 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state3149 (some (0, 3)) = [4] by decide]
    decide
  rw [hactive]
  simp
def state3150 : MaskPartial ℕ := ⟨[(some (0, 1), 16), (some (0, 0), 1), (some (0, 4), 8), (none, 0)], 50332416, 196610⟩
theorem tree3150 : encodedSearch all diff 19 choices state3150 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state3150 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state3150 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [2] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state3150 (some (0, 2)) = [2] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 19 choices state3149 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree3149
def state3168 : MaskPartial ℕ := ⟨[(some (0, 3), 10), (some (0, 2), 2), (some (0, 1), 17), (some (0, 0), 1), (some (0, 4), 8), (none, 0)], 185076488, 67306502⟩
theorem tree3168 : encodedSearch all diff 19 choices state3168 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state3168 (some (1, 4)) (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state3168 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state3168 (some (1, 4)) = [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31] by decide]
    have hc0 : ([4, 5, 6, 7] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3168 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3168 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([20, 21, 22, 23] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3168 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3168 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([4, 5, 6, 7] ++ [12, 13, 14, 15] ++ [20, 21, 22, 23] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3168 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  simp
def state3186 : MaskPartial ℕ := ⟨[(some (0, 3), 26), (some (0, 2), 2), (some (0, 1), 17), (some (0, 0), 1), (some (0, 4), 8), (none, 0)], 185076488, 67568646⟩
theorem tree3186 : encodedSearch all diff 19 choices state3186 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state3186 (some (1, 4)) (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state3186 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state3186 (some (1, 4)) = [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31] by decide]
    have hc0 : ([4, 5, 6, 7] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3186 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3186 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([20, 21, 22, 23] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3186 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3186 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([4, 5, 6, 7] ++ [12, 13, 14, 15] ++ [20, 21, 22, 23] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3186 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  simp
def state3187 : MaskPartial ℕ := ⟨[(some (0, 2), 2), (some (0, 1), 17), (some (0, 0), 1), (some (0, 4), 8), (none, 0)], 50856712, 67306502⟩
theorem tree3187 : encodedSearch all diff 19 choices state3187 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state3187 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state3187 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [10, 26] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state3187 (some (0, 3)) = [4, 10, 12, 26] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl
  · change encodedSearch all diff 19 choices state3168 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree3168
  · change encodedSearch all diff 19 choices state3186 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree3186
def state3204 : MaskPartial ℕ := ⟨[(some (0, 3), 2), (some (0, 2), 10), (some (0, 1), 17), (some (0, 0), 1), (some (0, 4), 8), (none, 0)], 185076488, 67306502⟩
theorem tree3204 : encodedSearch all diff 19 choices state3204 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state3204 (some (1, 4)) (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state3204 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state3204 (some (1, 4)) = [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31] by decide]
    have hc0 : ([4, 5, 6, 7] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3204 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3204 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([20, 21, 22, 23] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3204 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3204 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([4, 5, 6, 7] ++ [12, 13, 14, 15] ++ [20, 21, 22, 23] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3204 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  simp
def state3223 : MaskPartial ℕ := ⟨[(some (0, 3), 18), (some (0, 2), 10), (some (0, 1), 17), (some (0, 0), 1), (some (0, 4), 8), (none, 0)], 185076488, 67568646⟩
theorem tree3223 : encodedSearch all diff 19 choices state3223 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state3223 (some (1, 4)) (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state3223 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state3223 (some (1, 4)) = [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31] by decide]
    have hc0 : ([4, 5, 6, 7] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3223 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3223 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([20, 21, 22, 23] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3223 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3223 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([4, 5, 6, 7] ++ [12, 13, 14, 15] ++ [20, 21, 22, 23] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state3223 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  simp
def state3224 : MaskPartial ℕ := ⟨[(some (0, 2), 10), (some (0, 1), 17), (some (0, 0), 1), (some (0, 4), 8), (none, 0)], 184552192, 67306502⟩
theorem tree3224 : encodedSearch all diff 19 choices state3224 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state3224 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state3224 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [2, 18] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state3224 (some (0, 3)) = [2, 4, 12, 18] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl
  · change encodedSearch all diff 19 choices state3204 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree3204
  · change encodedSearch all diff 19 choices state3223 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree3223
end E34C.High4Auto
