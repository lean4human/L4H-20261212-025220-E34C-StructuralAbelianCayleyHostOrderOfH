import High4AutoTree30Bundle

namespace E34C.High4Auto
def state2105 : MaskPartial ℕ := ⟨[(some (1, 0), 30), (some (1, 4), 27), (some (0, 3), 19), (some (0, 2), 3), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 167840290, 3848201484⟩
theorem tree2105 : encodedSearch all diff 19 choices state2105 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2105 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2105 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2105 (some (1, 1)) = [12, 28, 29] by decide]
    decide
  rw [hactive]
  simp
def state2109 : MaskPartial ℕ := ⟨[(some (1, 0), 31), (some (1, 4), 27), (some (0, 3), 19), (some (0, 2), 3), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 167840274, 3585004812⟩
theorem tree2109 : encodedSearch all diff 19 choices state2109 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2109 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2109 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2109 (some (1, 1)) = [13, 28, 29] by decide]
    decide
  rw [hactive]
  simp
def state2110 : MaskPartial ℕ := ⟨[(some (1, 4), 27), (some (0, 3), 19), (some (0, 2), 3), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 167840258, 84804876⟩
theorem tree2110 : encodedSearch all diff 19 choices state2110 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2110 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2110 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [12, 13, 14, 15, 28, 29, 30, 31] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2110 (some (1, 0)) = [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31] by decide]
    have hc0 : ([4, 5, 6, 7] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2110 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2110 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [12, 13, 14, 15] := by decide
    have hc2 : ([20, 21, 22, 23] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2110 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2110 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [28, 29, 30, 31] := by decide
    change ([4, 5, 6, 7] ++ [12, 13, 14, 15] ++ [20, 21, 22, 23] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2110 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [12, 13, 14, 15, 28, 29, 30, 31]
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state2077 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2077
  · change encodedSearch all diff 19 choices state2081 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2081
  · change encodedSearch all diff 19 choices state2085 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2085
  · change encodedSearch all diff 19 choices state2089 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2089
  · change encodedSearch all diff 19 choices state2097 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2097
  · change encodedSearch all diff 19 choices state2101 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2101
  · change encodedSearch all diff 19 choices state2105 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2105
  · change encodedSearch all diff 19 choices state2109 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2109
def state2115 : MaskPartial ℕ := ⟨[(some (0, 3), 19), (some (0, 2), 3), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 167840258, 84673804⟩
theorem tree2115 : encodedSearch all diff 19 choices state2115 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2115 (some (1, 4)) (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2115 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [16, 25, 27] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2115 (some (1, 4)) = [4, 5, 6, 7, 12, 13, 14, 15, 16, 20, 21, 22, 23, 25, 27, 28, 29, 30, 31] by decide]
    have hc0 : ([4, 5, 6, 7] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2115 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2115 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([16, 20, 21, 22] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2115 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [16] := by decide
    have hc3 : ([23, 25, 27, 28] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2115 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [25, 27] := by decide
    have hc4 : ([29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2115 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([4, 5, 6, 7] ++ [12, 13, 14, 15] ++ [16, 20, 21, 22] ++ [23, 25, 27, 28] ++ [29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2115 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [16, 25, 27]
    simp only [List.filter_append, hc0, hc1, hc2, hc3, hc4]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state2024 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2024
  · change encodedSearch all diff 19 choices state2069 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2069
  · change encodedSearch all diff 19 choices state2110 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2110
def state2116 : MaskPartial ℕ := ⟨[(some (0, 2), 3), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 167774722, 83887372⟩
theorem tree2116 : encodedSearch all diff 19 choices state2116 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2116 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2116 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [17, 19] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2116 (some (0, 3)) = [4, 12, 17, 19] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl
  · change encodedSearch all diff 19 choices state2007 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2007
  · change encodedSearch all diff 19 choices state2115 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2115
def state2126 : MaskPartial ℕ := ⟨[(some (0, 2), 12), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 167774802, 889206020⟩
theorem tree2126 : encodedSearch all diff 19 choices state2126 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2126 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2126 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2126 (some (0, 3)) = [3, 13, 15, 19, 28, 29, 30, 31] by decide]
    have hc0 : ([3, 13, 15, 19] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2126 (some (0, 3)) a) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2126 (some (0, 3)) a) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([3, 13, 15, 19] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2126 (some (0, 3)) a) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1]
    rfl
  rw [hactive]
  simp
def state2151 : MaskPartial ℕ := ⟨[(some (1, 4), 18), (some (0, 3), 3), (some (0, 2), 17), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 168036866, 84608268⟩
theorem tree2151 : encodedSearch all diff 19 choices state2151 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2151 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2151 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2151 (some (1, 0)) = [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31] by decide]
    have hc0 : ([4, 5, 6, 7] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2151 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2151 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([20, 21, 22, 23] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2151 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2151 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([4, 5, 6, 7] ++ [12, 13, 14, 15] ++ [20, 21, 22, 23] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2151 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  simp
def state2163 : MaskPartial ℕ := ⟨[(some (1, 0), 12), (some (1, 4), 25), (some (0, 3), 3), (some (0, 2), 17), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 170134018, 3037443420⟩
theorem tree2163 : encodedSearch all diff 19 choices state2163 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2163 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2163 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2163 (some (1, 1)) = [14, 15, 28] by decide]
    decide
  rw [hactive]
  simp
end E34C.High4Auto

namespace E34C.High4Auto
def state2167 : MaskPartial ℕ := ⟨[(some (1, 0), 13), (some (1, 4), 25), (some (0, 3), 3), (some (0, 2), 17), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 169085442, 1963685292⟩
theorem tree2167 : encodedSearch all diff 19 choices state2167 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2167 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2167 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2167 (some (1, 1)) = [14, 15, 29] by decide]
    decide
  rw [hactive]
  simp
def state2171 : MaskPartial ℕ := ⟨[(some (1, 0), 14), (some (1, 4), 25), (some (0, 3), 3), (some (0, 2), 17), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 176425474, 3842762076⟩
theorem tree2171 : encodedSearch all diff 19 choices state2171 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2171 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2171 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2171 (some (1, 1)) = [12, 13, 30] by decide]
    decide
  rw [hactive]
  simp
def state2175 : MaskPartial ℕ := ⟨[(some (1, 0), 15), (some (1, 4), 25), (some (0, 3), 3), (some (0, 2), 17), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 172231170, 3574322604⟩
theorem tree2175 : encodedSearch all diff 19 choices state2175 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2175 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2175 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2175 (some (1, 1)) = [12, 13, 31] by decide]
    decide
  rw [hactive]
  simp
def state2183 : MaskPartial ℕ := ⟨[(some (1, 0), 28), (some (1, 4), 25), (some (0, 3), 3), (some (0, 2), 17), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 168036898, 3042686220⟩
theorem tree2183 : encodedSearch all diff 19 choices state2183 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2183 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2183 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2183 (some (1, 1)) = [12, 30, 31] by decide]
    decide
  rw [hactive]
  simp
def state2187 : MaskPartial ℕ := ⟨[(some (1, 0), 29), (some (1, 4), 25), (some (0, 3), 3), (some (0, 2), 17), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 168036882, 1974170892⟩
theorem tree2187 : encodedSearch all diff 19 choices state2187 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2187 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2187 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2187 (some (1, 1)) = [13, 30, 31] by decide]
    decide
  rw [hactive]
  simp
def state2191 : MaskPartial ℕ := ⟨[(some (1, 0), 30), (some (1, 4), 25), (some (0, 3), 3), (some (0, 2), 17), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 168036994, 3848004876⟩
theorem tree2191 : encodedSearch all diff 19 choices state2191 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2191 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2191 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2191 (some (1, 1)) = [14, 28, 29] by decide]
    decide
  rw [hactive]
  simp
def state2195 : MaskPartial ℕ := ⟨[(some (1, 0), 31), (some (1, 4), 25), (some (0, 3), 3), (some (0, 2), 17), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 168036930, 3584808204⟩
theorem tree2195 : encodedSearch all diff 19 choices state2195 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2195 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2195 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2195 (some (1, 1)) = [15, 28, 29] by decide]
    decide
  rw [hactive]
  simp
def state2196 : MaskPartial ℕ := ⟨[(some (1, 4), 25), (some (0, 3), 3), (some (0, 2), 17), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 168036866, 84608268⟩
theorem tree2196 : encodedSearch all diff 19 choices state2196 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2196 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2196 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [12, 13, 14, 15, 28, 29, 30, 31] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2196 (some (1, 0)) = [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31] by decide]
    have hc0 : ([4, 5, 6, 7] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2196 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2196 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [12, 13, 14, 15] := by decide
    have hc2 : ([20, 21, 22, 23] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2196 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2196 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [28, 29, 30, 31] := by decide
    change ([4, 5, 6, 7] ++ [12, 13, 14, 15] ++ [20, 21, 22, 23] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2196 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [12, 13, 14, 15, 28, 29, 30, 31]
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state2163 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2163
  · change encodedSearch all diff 19 choices state2167 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2167
  · change encodedSearch all diff 19 choices state2171 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2171
  · change encodedSearch all diff 19 choices state2175 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2175
  · change encodedSearch all diff 19 choices state2183 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2183
  · change encodedSearch all diff 19 choices state2187 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2187
  · change encodedSearch all diff 19 choices state2191 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2191
  · change encodedSearch all diff 19 choices state2195 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2195
end E34C.High4Auto

namespace E34C.High4Auto
def state2204 : MaskPartial ℕ := ⟨[(some (1, 0), 12), (some (1, 4), 27), (some (0, 3), 3), (some (0, 2), 17), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 176425474, 3037443420⟩
theorem tree2204 : encodedSearch all diff 19 choices state2204 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2204 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2204 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2204 (some (1, 1)) = [14, 15, 28] by decide]
    decide
  rw [hactive]
  simp
def state2208 : MaskPartial ℕ := ⟨[(some (1, 0), 13), (some (1, 4), 27), (some (0, 3), 3), (some (0, 2), 17), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 172231170, 1963685292⟩
theorem tree2208 : encodedSearch all diff 19 choices state2208 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2208 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2208 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2208 (some (1, 1)) = [14, 15, 29] by decide]
    decide
  rw [hactive]
  simp
def state2212 : MaskPartial ℕ := ⟨[(some (1, 0), 14), (some (1, 4), 27), (some (0, 3), 3), (some (0, 2), 17), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 170134018, 3842762076⟩
theorem tree2212 : encodedSearch all diff 19 choices state2212 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2212 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2212 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2212 (some (1, 1)) = [12, 13, 30] by decide]
    decide
  rw [hactive]
  simp
def state2216 : MaskPartial ℕ := ⟨[(some (1, 0), 15), (some (1, 4), 27), (some (0, 3), 3), (some (0, 2), 17), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 169085442, 3574322604⟩
theorem tree2216 : encodedSearch all diff 19 choices state2216 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2216 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2216 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2216 (some (1, 1)) = [12, 13, 31] by decide]
    decide
  rw [hactive]
  simp
def state2224 : MaskPartial ℕ := ⟨[(some (1, 0), 28), (some (1, 4), 27), (some (0, 3), 3), (some (0, 2), 17), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 168036994, 3042686220⟩
theorem tree2224 : encodedSearch all diff 19 choices state2224 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2224 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2224 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2224 (some (1, 1)) = [12, 30, 31] by decide]
    decide
  rw [hactive]
  simp
def state2228 : MaskPartial ℕ := ⟨[(some (1, 0), 29), (some (1, 4), 27), (some (0, 3), 3), (some (0, 2), 17), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 168036930, 1974170892⟩
theorem tree2228 : encodedSearch all diff 19 choices state2228 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2228 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2228 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2228 (some (1, 1)) = [13, 30, 31] by decide]
    decide
  rw [hactive]
  simp
def state2232 : MaskPartial ℕ := ⟨[(some (1, 0), 30), (some (1, 4), 27), (some (0, 3), 3), (some (0, 2), 17), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 168036898, 3848004876⟩
theorem tree2232 : encodedSearch all diff 19 choices state2232 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2232 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2232 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2232 (some (1, 1)) = [14, 28, 29] by decide]
    decide
  rw [hactive]
  simp
def state2236 : MaskPartial ℕ := ⟨[(some (1, 0), 31), (some (1, 4), 27), (some (0, 3), 3), (some (0, 2), 17), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 168036882, 3584808204⟩
theorem tree2236 : encodedSearch all diff 19 choices state2236 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2236 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2236 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2236 (some (1, 1)) = [15, 28, 29] by decide]
    decide
  rw [hactive]
  simp
end E34C.High4Auto

namespace E34C.High4Auto
def state2237 : MaskPartial ℕ := ⟨[(some (1, 4), 27), (some (0, 3), 3), (some (0, 2), 17), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 168036866, 84608268⟩
theorem tree2237 : encodedSearch all diff 19 choices state2237 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2237 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2237 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [12, 13, 14, 15, 28, 29, 30, 31] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2237 (some (1, 0)) = [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31] by decide]
    have hc0 : ([4, 5, 6, 7] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2237 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2237 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [12, 13, 14, 15] := by decide
    have hc2 : ([20, 21, 22, 23] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2237 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2237 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [28, 29, 30, 31] := by decide
    change ([4, 5, 6, 7] ++ [12, 13, 14, 15] ++ [20, 21, 22, 23] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2237 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [12, 13, 14, 15, 28, 29, 30, 31]
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state2204 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2204
  · change encodedSearch all diff 19 choices state2208 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2208
  · change encodedSearch all diff 19 choices state2212 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2212
  · change encodedSearch all diff 19 choices state2216 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2216
  · change encodedSearch all diff 19 choices state2224 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2224
  · change encodedSearch all diff 19 choices state2228 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2228
  · change encodedSearch all diff 19 choices state2232 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2232
  · change encodedSearch all diff 19 choices state2236 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2236
def state2242 : MaskPartial ℕ := ⟨[(some (0, 3), 3), (some (0, 2), 17), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 168036866, 84083980⟩
theorem tree2242 : encodedSearch all diff 19 choices state2242 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2242 (some (1, 4)) (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2242 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [18, 25, 27] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2242 (some (1, 4)) = [4, 5, 6, 7, 12, 13, 14, 15, 18, 20, 21, 22, 23, 25, 27, 28, 29, 30, 31] by decide]
    have hc0 : ([4, 5, 6, 7] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2242 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2242 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([18, 20, 21, 22] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2242 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [18] := by decide
    have hc3 : ([23, 25, 27, 28] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2242 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [25, 27] := by decide
    have hc4 : ([29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2242 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([4, 5, 6, 7] ++ [12, 13, 14, 15] ++ [18, 20, 21, 22] ++ [23, 25, 27, 28] ++ [29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2242 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [18, 25, 27]
    simp only [List.filter_append, hc0, hc1, hc2, hc3, hc4]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state2151 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2151
  · change encodedSearch all diff 19 choices state2196 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2196
  · change encodedSearch all diff 19 choices state2237 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2237
def state2244 : MaskPartial ℕ := ⟨[(some (0, 2), 17), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 167774722, 84083972⟩
theorem tree2244 : encodedSearch all diff 19 choices state2244 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2244 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2244 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [3] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2244 (some (0, 3)) = [3, 4] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 19 choices state2242 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree2242
def state2261 : MaskPartial ℕ := ⟨[(some (1, 4), 16), (some (0, 3), 3), (some (0, 2), 19), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 167840258, 84804876⟩
theorem tree2261 : encodedSearch all diff 19 choices state2261 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2261 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2261 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2261 (some (1, 0)) = [4, 5, 6, 7, 20, 21, 22, 23] by decide]
    have hc0 : ([4, 5, 6, 7] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2261 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([20, 21, 22, 23] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2261 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([4, 5, 6, 7] ++ [20, 21, 22, 23]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2261 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1]
    rfl
  rw [hactive]
  simp
def state2273 : MaskPartial ℕ := ⟨[(some (1, 0), 12), (some (1, 4), 25), (some (0, 3), 3), (some (0, 2), 19), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 169937410, 3037640028⟩
theorem tree2273 : encodedSearch all diff 19 choices state2273 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2273 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2273 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2273 (some (1, 1)) = [14, 15, 30] by decide]
    decide
  rw [hactive]
  simp
def state2277 : MaskPartial ℕ := ⟨[(some (1, 0), 13), (some (1, 4), 25), (some (0, 3), 3), (some (0, 2), 19), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 168888834, 1963881900⟩
theorem tree2277 : encodedSearch all diff 19 choices state2277 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2277 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2277 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2277 (some (1, 1)) = [14, 15, 31] by decide]
    decide
  rw [hactive]
  simp
def state2281 : MaskPartial ℕ := ⟨[(some (1, 0), 14), (some (1, 4), 25), (some (0, 3), 3), (some (0, 2), 19), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 176228866, 3842958684⟩
theorem tree2281 : encodedSearch all diff 19 choices state2281 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2281 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2281 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2281 (some (1, 1)) = [12, 13, 28] by decide]
    decide
  rw [hactive]
  simp
def state2285 : MaskPartial ℕ := ⟨[(some (1, 0), 15), (some (1, 4), 25), (some (0, 3), 3), (some (0, 2), 19), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 172034562, 3574519212⟩
theorem tree2285 : encodedSearch all diff 19 choices state2285 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2285 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2285 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2285 (some (1, 1)) = [12, 13, 29] by decide]
    decide
  rw [hactive]
  simp
end E34C.High4Auto

namespace E34C.High4Auto
def state2293 : MaskPartial ℕ := ⟨[(some (1, 0), 28), (some (1, 4), 25), (some (0, 3), 3), (some (0, 2), 19), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 167840290, 3042882828⟩
theorem tree2293 : encodedSearch all diff 19 choices state2293 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2293 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2293 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2293 (some (1, 1)) = [14, 30, 31] by decide]
    decide
  rw [hactive]
  simp
def state2297 : MaskPartial ℕ := ⟨[(some (1, 0), 29), (some (1, 4), 25), (some (0, 3), 3), (some (0, 2), 19), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 167840274, 1974367500⟩
theorem tree2297 : encodedSearch all diff 19 choices state2297 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2297 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2297 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2297 (some (1, 1)) = [15, 30, 31] by decide]
    decide
  rw [hactive]
  simp
def state2301 : MaskPartial ℕ := ⟨[(some (1, 0), 30), (some (1, 4), 25), (some (0, 3), 3), (some (0, 2), 19), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 167840386, 3848201484⟩
theorem tree2301 : encodedSearch all diff 19 choices state2301 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2301 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2301 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2301 (some (1, 1)) = [12, 28, 29] by decide]
    decide
  rw [hactive]
  simp
def state2305 : MaskPartial ℕ := ⟨[(some (1, 0), 31), (some (1, 4), 25), (some (0, 3), 3), (some (0, 2), 19), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 167840322, 3585004812⟩
theorem tree2305 : encodedSearch all diff 19 choices state2305 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2305 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2305 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2305 (some (1, 1)) = [13, 28, 29] by decide]
    decide
  rw [hactive]
  simp
def state2306 : MaskPartial ℕ := ⟨[(some (1, 4), 25), (some (0, 3), 3), (some (0, 2), 19), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 167840258, 84804876⟩
theorem tree2306 : encodedSearch all diff 19 choices state2306 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2306 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2306 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [12, 13, 14, 15, 28, 29, 30, 31] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2306 (some (1, 0)) = [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31] by decide]
    have hc0 : ([4, 5, 6, 7] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2306 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2306 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [12, 13, 14, 15] := by decide
    have hc2 : ([20, 21, 22, 23] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2306 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2306 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [28, 29, 30, 31] := by decide
    change ([4, 5, 6, 7] ++ [12, 13, 14, 15] ++ [20, 21, 22, 23] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2306 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [12, 13, 14, 15, 28, 29, 30, 31]
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state2273 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2273
  · change encodedSearch all diff 19 choices state2277 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2277
  · change encodedSearch all diff 19 choices state2281 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2281
  · change encodedSearch all diff 19 choices state2285 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2285
  · change encodedSearch all diff 19 choices state2293 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2293
  · change encodedSearch all diff 19 choices state2297 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2297
  · change encodedSearch all diff 19 choices state2301 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2301
  · change encodedSearch all diff 19 choices state2305 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2305
def state2314 : MaskPartial ℕ := ⟨[(some (1, 0), 12), (some (1, 4), 27), (some (0, 3), 3), (some (0, 2), 19), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 176228866, 3037640028⟩
theorem tree2314 : encodedSearch all diff 19 choices state2314 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2314 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2314 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2314 (some (1, 1)) = [14, 15, 30] by decide]
    decide
  rw [hactive]
  simp
def state2318 : MaskPartial ℕ := ⟨[(some (1, 0), 13), (some (1, 4), 27), (some (0, 3), 3), (some (0, 2), 19), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 172034562, 1963881900⟩
theorem tree2318 : encodedSearch all diff 19 choices state2318 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2318 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2318 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2318 (some (1, 1)) = [14, 15, 31] by decide]
    decide
  rw [hactive]
  simp
def state2322 : MaskPartial ℕ := ⟨[(some (1, 0), 14), (some (1, 4), 27), (some (0, 3), 3), (some (0, 2), 19), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 169937410, 3842958684⟩
theorem tree2322 : encodedSearch all diff 19 choices state2322 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2322 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2322 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2322 (some (1, 1)) = [12, 13, 28] by decide]
    decide
  rw [hactive]
  simp
end E34C.High4Auto
