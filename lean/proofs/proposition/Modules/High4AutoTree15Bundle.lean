import High4AutoTree10Bundle

namespace E34C.High4Auto
def state977 : MaskPartial ℕ := ⟨[(some (1, 0), 7), (some (1, 4), 19), (some (0, 3), 11), (some (0, 2), 27), (some (0, 1), 8), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 35193354, 2634456548⟩
theorem tree977 : encodedSearch all diff 19 choices state977 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state977 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state977 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state977 (some (1, 1)) = [5, 13, 29] by decide]
    decide
  rw [hactive]
  simp
def state985 : MaskPartial ℕ := ⟨[(some (1, 0), 20), (some (1, 4), 19), (some (0, 3), 11), (some (0, 2), 27), (some (0, 1), 8), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 34144906, 2641796356⟩
theorem tree985 : encodedSearch all diff 19 choices state985 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state985 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state985 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state985 (some (1, 1)) = [14, 22, 30] by decide]
    decide
  rw [hactive]
  simp
def state989 : MaskPartial ℕ := ⟨[(some (1, 0), 21), (some (1, 4), 19), (some (0, 3), 11), (some (0, 2), 27), (some (0, 1), 8), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 34144842, 1840672004⟩
theorem tree989 : encodedSearch all diff 19 choices state989 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state989 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state989 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state989 (some (1, 1)) = [15, 23, 31] by decide]
    decide
  rw [hactive]
  simp
def state993 : MaskPartial ℕ := ⟨[(some (1, 0), 22), (some (1, 4), 19), (some (0, 3), 11), (some (0, 2), 27), (some (0, 1), 8), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 34144810, 1842769156⟩
theorem tree993 : encodedSearch all diff 19 choices state993 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state993 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state993 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state993 (some (1, 1)) = [12, 20, 28] by decide]
    decide
  rw [hactive]
  simp
def state997 : MaskPartial ℕ := ⟨[(some (1, 0), 23), (some (1, 4), 19), (some (0, 3), 11), (some (0, 2), 27), (some (0, 1), 8), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 34144794, 2649136388⟩
theorem tree997 : encodedSearch all diff 19 choices state997 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state997 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state997 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state997 (some (1, 1)) = [13, 21, 29] by decide]
    decide
  rw [hactive]
  simp
def state1002 : MaskPartial ℕ := ⟨[(some (1, 4), 19), (some (0, 3), 11), (some (0, 2), 27), (some (0, 1), 8), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 34144778, 218500356⟩
theorem tree1002 : encodedSearch all diff 19 choices state1002 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1002 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1002 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [4, 5, 6, 7, 20, 21, 22, 23] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1002 (some (1, 0)) = [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31] by decide]
    have hc0 : ([4, 5, 6, 7] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1002 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [4, 5, 6, 7] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1002 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([20, 21, 22, 23] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1002 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [20, 21, 22, 23] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1002 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([4, 5, 6, 7] ++ [12, 13, 14, 15] ++ [20, 21, 22, 23] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1002 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [4, 5, 6, 7, 20, 21, 22, 23]
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state965 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree965
  · change encodedSearch all diff 19 choices state969 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree969
  · change encodedSearch all diff 19 choices state973 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree973
  · change encodedSearch all diff 19 choices state977 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree977
  · change encodedSearch all diff 19 choices state985 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree985
  · change encodedSearch all diff 19 choices state989 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree989
  · change encodedSearch all diff 19 choices state993 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree993
  · change encodedSearch all diff 19 choices state997 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree997
def state1013 : MaskPartial ℕ := ⟨[(some (1, 0), 12), (some (1, 4), 25), (some (0, 3), 11), (some (0, 2), 27), (some (0, 1), 8), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 36241930, 2105965972⟩
theorem tree1013 : encodedSearch all diff 19 choices state1013 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1013 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1013 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1013 (some (1, 1)) = [6, 22] by decide]
    decide
  rw [hactive]
  simp
def state1016 : MaskPartial ℕ := ⟨[(some (1, 0), 13), (some (1, 4), 25), (some (0, 3), 11), (some (0, 2), 27), (some (0, 1), 8), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 35193354, 3175529828⟩
theorem tree1016 : encodedSearch all diff 19 choices state1016 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1016 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1016 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1016 (some (1, 1)) = [7, 23] by decide]
    decide
  rw [hactive]
  simp
end E34C.High4Auto

namespace E34C.High4Auto
def state1019 : MaskPartial ℕ := ⟨[(some (1, 0), 14), (some (1, 4), 25), (some (0, 3), 11), (some (0, 2), 27), (some (0, 1), 8), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 42533386, 3710311780⟩
theorem tree1019 : encodedSearch all diff 19 choices state1019 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1019 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1019 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1019 (some (1, 1)) = [4, 20] by decide]
    decide
  rw [hactive]
  simp
def state1022 : MaskPartial ℕ := ⟨[(some (1, 0), 15), (some (1, 4), 25), (some (0, 3), 11), (some (0, 2), 27), (some (0, 1), 8), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 38339082, 3977702804⟩
theorem tree1022 : encodedSearch all diff 19 choices state1022 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1022 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1022 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1022 (some (1, 1)) = [5, 21] by decide]
    decide
  rw [hactive]
  simp
def state1029 : MaskPartial ℕ := ⟨[(some (1, 0), 28), (some (1, 4), 25), (some (0, 3), 11), (some (0, 2), 27), (some (0, 1), 8), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 34144810, 2107014532⟩
theorem tree1029 : encodedSearch all diff 19 choices state1029 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1029 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1029 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1029 (some (1, 1)) = [6, 22] by decide]
    decide
  rw [hactive]
  simp
def state1032 : MaskPartial ℕ := ⟨[(some (1, 0), 29), (some (1, 4), 25), (some (0, 3), 11), (some (0, 2), 27), (some (0, 1), 8), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 34144794, 3177626948⟩
theorem tree1032 : encodedSearch all diff 19 choices state1032 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1032 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1032 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1032 (some (1, 1)) = [7, 23] by decide]
    decide
  rw [hactive]
  simp
def state1035 : MaskPartial ℕ := ⟨[(some (1, 0), 30), (some (1, 4), 25), (some (0, 3), 11), (some (0, 2), 27), (some (0, 1), 8), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 34144906, 3714506020⟩
theorem tree1035 : encodedSearch all diff 19 choices state1035 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1035 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1035 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1035 (some (1, 1)) = [4, 20] by decide]
    decide
  rw [hactive]
  simp
def state1038 : MaskPartial ℕ := ⟨[(some (1, 0), 31), (some (1, 4), 25), (some (0, 3), 11), (some (0, 2), 27), (some (0, 1), 8), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 34144842, 3986091284⟩
theorem tree1038 : encodedSearch all diff 19 choices state1038 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1038 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1038 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1038 (some (1, 1)) = [5, 21] by decide]
    decide
  rw [hactive]
  simp
def state1039 : MaskPartial ℕ := ⟨[(some (1, 4), 25), (some (0, 3), 11), (some (0, 2), 27), (some (0, 1), 8), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 34144778, 218500356⟩
theorem tree1039 : encodedSearch all diff 19 choices state1039 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1039 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1039 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [12, 13, 14, 15, 28, 29, 30, 31] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1039 (some (1, 0)) = [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31] by decide]
    have hc0 : ([4, 5, 6, 7] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1039 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1039 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [12, 13, 14, 15] := by decide
    have hc2 : ([20, 21, 22, 23] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1039 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1039 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [28, 29, 30, 31] := by decide
    change ([4, 5, 6, 7] ++ [12, 13, 14, 15] ++ [20, 21, 22, 23] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1039 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [12, 13, 14, 15, 28, 29, 30, 31]
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state1013 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1013
  · change encodedSearch all diff 19 choices state1016 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1016
  · change encodedSearch all diff 19 choices state1019 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1019
  · change encodedSearch all diff 19 choices state1022 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1022
  · change encodedSearch all diff 19 choices state1029 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1029
  · change encodedSearch all diff 19 choices state1032 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1032
  · change encodedSearch all diff 19 choices state1035 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1035
  · change encodedSearch all diff 19 choices state1038 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1038
def state1044 : MaskPartial ℕ := ⟨[(some (0, 3), 11), (some (0, 2), 27), (some (0, 1), 8), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 34144778, 218107140⟩
theorem tree1044 : encodedSearch all diff 19 choices state1044 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1044 (some (1, 4)) (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1044 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [16, 19, 25] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1044 (some (1, 4)) = [4, 5, 6, 7, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 25, 28, 29, 30, 31] by decide]
    have hc0 : ([4, 5, 6, 7] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1044 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1044 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([16, 19, 20, 21] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1044 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [16, 19] := by decide
    have hc3 : ([22, 23, 25, 28] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1044 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [25] := by decide
    have hc4 : ([29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1044 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([4, 5, 6, 7] ++ [12, 13, 14, 15] ++ [16, 19, 20, 21] ++ [22, 23, 25, 28] ++ [29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1044 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [16, 19, 25]
    simp only [List.filter_append, hc0, hc1, hc2, hc3, hc4]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state961 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree961
  · change encodedSearch all diff 19 choices state1002 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1002
  · change encodedSearch all diff 19 choices state1039 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1039
end E34C.High4Auto

namespace E34C.High4Auto
def state1046 : MaskPartial ℕ := ⟨[(some (0, 2), 27), (some (0, 1), 8), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 34079242, 218107140⟩
theorem tree1046 : encodedSearch all diff 19 choices state1046 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1046 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1046 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [11] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1046 (some (0, 3)) = [4, 11, 12] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 19 choices state1044 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree1044
def state1047 : MaskPartial ℕ := ⟨[(some (0, 1), 8), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 33554954, 83887364⟩
theorem tree1047 : encodedSearch all diff 19 choices state1047 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1047 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1047 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [4, 11, 12, 17, 19, 27] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1047 (some (0, 2)) = [4, 11, 12, 17, 19, 27] by decide]
    have hc0 : ([4, 11, 12, 17] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1047 (some (0, 2)) a) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [4, 11, 12, 17] := by decide
    have hc1 : ([19, 27] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1047 (some (0, 2)) a) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [19, 27] := by decide
    change ([4, 11, 12, 17] ++ [19, 27]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1047 (some (0, 2)) a) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [4, 11, 12, 17, 19, 27]
    simp only [List.filter_append, hc0, hc1]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state826 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree826
  · change encodedSearch all diff 19 choices state929 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree929
  · change encodedSearch all diff 19 choices state938 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree938
  · change encodedSearch all diff 19 choices state940 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree940
  · change encodedSearch all diff 19 choices state943 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree943
  · change encodedSearch all diff 19 choices state1046 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1046
def state1048 : MaskPartial ℕ := ⟨[(some (0, 3), 5), (some (0, 2), 4), (some (0, 1), 16), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 3277002, 327732⟩
theorem tree1048 : encodedSearch all diff 19 choices state1048 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1048 (some (1, 4)) (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1048 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1048 (some (1, 4)) = [] by decide]
    decide
  rw [hactive]
  simp
def state1065 : MaskPartial ℕ := ⟨[(some (1, 4), 6), (some (0, 3), 19), (some (0, 2), 4), (some (0, 1), 16), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 9568330, 7143604⟩
theorem tree1065 : encodedSearch all diff 19 choices state1065 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1065 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1065 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1065 (some (1, 0)) = [8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31] by decide]
    have hc0 : ([8, 9, 10, 11] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1065 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1065 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([24, 25, 26, 27] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1065 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1065 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([8, 9, 10, 11] ++ [12, 13, 14, 15] ++ [24, 25, 26, 27] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1065 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  simp
def state1066 : MaskPartial ℕ := ⟨[(some (1, 4), 20), (some (0, 3), 19), (some (0, 2), 4), (some (0, 1), 16), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 9568330, 7143604⟩
theorem tree1066 : encodedSearch all diff 19 choices state1066 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1066 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1066 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1066 (some (1, 0)) = [] by decide]
    decide
  rw [hactive]
  simp
def state1083 : MaskPartial ℕ := ⟨[(some (1, 4), 23), (some (0, 3), 19), (some (0, 2), 4), (some (0, 1), 16), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 9568330, 7143604⟩
theorem tree1083 : encodedSearch all diff 19 choices state1083 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1083 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1083 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1083 (some (1, 0)) = [8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31] by decide]
    have hc0 : ([8, 9, 10, 11] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1083 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1083 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([24, 25, 26, 27] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1083 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1083 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([8, 9, 10, 11] ++ [12, 13, 14, 15] ++ [24, 25, 26, 27] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1083 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  simp
def state1084 : MaskPartial ℕ := ⟨[(some (0, 3), 19), (some (0, 2), 4), (some (0, 1), 16), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 9568330, 852020⟩
theorem tree1084 : encodedSearch all diff 19 choices state1084 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1084 (some (1, 4)) (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1084 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [6, 20, 23] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1084 (some (1, 4)) = [6, 20, 23] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state1065 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1065
  · change encodedSearch all diff 19 choices state1066 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1066
  · change encodedSearch all diff 19 choices state1083 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1083
def state1085 : MaskPartial ℕ := ⟨[(some (0, 3), 23), (some (0, 2), 4), (some (0, 1), 16), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 3801290, 12910644⟩
theorem tree1085 : encodedSearch all diff 19 choices state1085 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1085 (some (1, 4)) (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1085 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1085 (some (1, 4)) = [] by decide]
    decide
  rw [hactive]
  simp
end E34C.High4Auto

namespace E34C.High4Auto
def state1086 : MaskPartial ℕ := ⟨[(some (0, 2), 4), (some (0, 1), 16), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 1179722, 327732⟩
theorem tree1086 : encodedSearch all diff 19 choices state1086 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1086 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1086 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [5, 19, 23] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1086 (some (0, 3)) = [5, 19, 23] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state1048 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1048
  · change encodedSearch all diff 19 choices state1084 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1084
  · change encodedSearch all diff 19 choices state1085 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1085
def state1103 : MaskPartial ℕ := ⟨[(some (1, 4), 6), (some (0, 3), 4), (some (0, 2), 19), (some (0, 1), 16), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 9568330, 7143604⟩
theorem tree1103 : encodedSearch all diff 19 choices state1103 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1103 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1103 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1103 (some (1, 0)) = [8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31] by decide]
    have hc0 : ([8, 9, 10, 11] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1103 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1103 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([24, 25, 26, 27] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1103 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1103 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([8, 9, 10, 11] ++ [12, 13, 14, 15] ++ [24, 25, 26, 27] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1103 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  simp
def state1104 : MaskPartial ℕ := ⟨[(some (1, 4), 20), (some (0, 3), 4), (some (0, 2), 19), (some (0, 1), 16), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 9568330, 7143604⟩
theorem tree1104 : encodedSearch all diff 19 choices state1104 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1104 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1104 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1104 (some (1, 0)) = [] by decide]
    decide
  rw [hactive]
  simp
def state1121 : MaskPartial ℕ := ⟨[(some (1, 4), 23), (some (0, 3), 4), (some (0, 2), 19), (some (0, 1), 16), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 9568330, 7143604⟩
theorem tree1121 : encodedSearch all diff 19 choices state1121 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1121 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1121 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1121 (some (1, 0)) = [8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31] by decide]
    have hc0 : ([8, 9, 10, 11] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1121 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1121 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([24, 25, 26, 27] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1121 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1121 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([8, 9, 10, 11] ++ [12, 13, 14, 15] ++ [24, 25, 26, 27] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1121 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  simp
def state1122 : MaskPartial ℕ := ⟨[(some (0, 3), 4), (some (0, 2), 19), (some (0, 1), 16), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 9568330, 852020⟩
theorem tree1122 : encodedSearch all diff 19 choices state1122 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1122 (some (1, 4)) (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1122 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [6, 20, 23] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1122 (some (1, 4)) = [6, 20, 23] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state1103 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1103
  · change encodedSearch all diff 19 choices state1104 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1104
  · change encodedSearch all diff 19 choices state1121 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1121
def state1123 : MaskPartial ℕ := ⟨[(some (0, 2), 19), (some (0, 1), 16), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 131082, 851972⟩
theorem tree1123 : encodedSearch all diff 19 choices state1123 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1123 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1123 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [4] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1123 (some (0, 3)) = [4] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 19 choices state1122 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree1122
def state1124 : MaskPartial ℕ := ⟨[(some (0, 1), 16), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 131082, 327684⟩
theorem tree1124 : encodedSearch all diff 19 choices state1124 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1124 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1124 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [4, 19] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1124 (some (0, 2)) = [4, 19] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl
  · change encodedSearch all diff 19 choices state1086 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1086
  · change encodedSearch all diff 19 choices state1123 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1123
def state1141 : MaskPartial ℕ := ⟨[(some (0, 3), 5), (some (0, 2), 4), (some (0, 1), 17), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 3211466, 655412⟩
theorem tree1141 : encodedSearch all diff 19 choices state1141 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1141 (some (1, 4)) (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1141 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1141 (some (1, 4)) = [8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31] by decide]
    have hc0 : ([8, 9, 10, 11] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1141 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1141 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([24, 25, 26, 27] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1141 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1141 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([8, 9, 10, 11] ++ [12, 13, 14, 15] ++ [24, 25, 26, 27] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1141 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  simp
end E34C.High4Auto

namespace E34C.High4Auto
def state1158 : MaskPartial ℕ := ⟨[(some (1, 4), 6), (some (0, 3), 18), (some (0, 2), 4), (some (0, 1), 17), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 6357066, 10354868⟩
theorem tree1158 : encodedSearch all diff 19 choices state1158 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1158 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1158 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1158 (some (1, 0)) = [8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31] by decide]
    have hc0 : ([8, 9, 10, 11] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1158 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1158 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([24, 25, 26, 27] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1158 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1158 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([8, 9, 10, 11] ++ [12, 13, 14, 15] ++ [24, 25, 26, 27] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1158 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  simp
def state1183 : MaskPartial ℕ := ⟨[(some (1, 4), 21), (some (0, 3), 18), (some (0, 2), 4), (some (0, 1), 17), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 6357066, 10354868⟩
theorem tree1183 : encodedSearch all diff 19 choices state1183 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1183 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1183 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1183 (some (1, 0)) = [8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31] by decide]
    have hc0 : ([8, 9, 10, 11] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1183 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1183 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([24, 25, 26, 27] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1183 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1183 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([8, 9, 10, 11] ++ [12, 13, 14, 15] ++ [24, 25, 26, 27] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1183 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  simp
def state1200 : MaskPartial ℕ := ⟨[(some (1, 4), 22), (some (0, 3), 18), (some (0, 2), 4), (some (0, 1), 17), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 6357066, 10354868⟩
theorem tree1200 : encodedSearch all diff 19 choices state1200 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1200 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1200 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1200 (some (1, 0)) = [8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31] by decide]
    have hc0 : ([8, 9, 10, 11] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1200 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1200 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([24, 25, 26, 27] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1200 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1200 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([8, 9, 10, 11] ++ [12, 13, 14, 15] ++ [24, 25, 26, 27] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1200 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  simp
def state1209 : MaskPartial ℕ := ⟨[(some (0, 3), 18), (some (0, 2), 4), (some (0, 1), 17), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 6357066, 917556⟩
theorem tree1209 : encodedSearch all diff 19 choices state1209 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1209 (some (1, 4)) (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1209 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [6, 21, 22] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1209 (some (1, 4)) = [6, 8, 9, 10, 11, 12, 13, 14, 15, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31] by decide]
    have hc0 : ([6, 8, 9, 10] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1209 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [6] := by decide
    have hc1 : ([11, 12, 13, 14] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1209 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([15, 21, 22, 24] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1209 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [21, 22] := by decide
    have hc3 : ([25, 26, 27, 28] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1209 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc4 : ([29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1209 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([6, 8, 9, 10] ++ [11, 12, 13, 14] ++ [15, 21, 22, 24] ++ [25, 26, 27, 28] ++ [29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1209 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [6, 21, 22]
    simp only [List.filter_append, hc0, hc1, hc2, hc3, hc4]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state1158 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1158
  · change encodedSearch all diff 19 choices state1183 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1183
  · change encodedSearch all diff 19 choices state1200 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1200
def state1226 : MaskPartial ℕ := ⟨[(some (0, 3), 22), (some (0, 2), 4), (some (0, 1), 17), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 3473610, 13238324⟩
theorem tree1226 : encodedSearch all diff 19 choices state1226 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1226 (some (1, 4)) (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1226 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1226 (some (1, 4)) = [8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31] by decide]
    have hc0 : ([8, 9, 10, 11] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1226 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1226 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([24, 25, 26, 27] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1226 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1226 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([8, 9, 10, 11] ++ [12, 13, 14, 15] ++ [24, 25, 26, 27] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1226 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  simp
def state1227 : MaskPartial ℕ := ⟨[(some (0, 2), 4), (some (0, 1), 17), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 2162762, 655412⟩
theorem tree1227 : encodedSearch all diff 19 choices state1227 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1227 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1227 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [5, 18, 22] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1227 (some (0, 3)) = [5, 18, 22] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state1141 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1141
  · change encodedSearch all diff 19 choices state1209 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1209
  · change encodedSearch all diff 19 choices state1226 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1226
def state1244 : MaskPartial ℕ := ⟨[(some (1, 4), 6), (some (0, 3), 4), (some (0, 2), 18), (some (0, 1), 17), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 6357066, 10354868⟩
theorem tree1244 : encodedSearch all diff 19 choices state1244 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1244 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1244 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1244 (some (1, 0)) = [8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31] by decide]
    have hc0 : ([8, 9, 10, 11] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1244 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1244 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([24, 25, 26, 27] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1244 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1244 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([8, 9, 10, 11] ++ [12, 13, 14, 15] ++ [24, 25, 26, 27] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1244 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  simp
def state1269 : MaskPartial ℕ := ⟨[(some (1, 4), 21), (some (0, 3), 4), (some (0, 2), 18), (some (0, 1), 17), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 6357066, 10354868⟩
theorem tree1269 : encodedSearch all diff 19 choices state1269 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1269 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1269 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1269 (some (1, 0)) = [8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31] by decide]
    have hc0 : ([8, 9, 10, 11] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1269 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1269 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([24, 25, 26, 27] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1269 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1269 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([8, 9, 10, 11] ++ [12, 13, 14, 15] ++ [24, 25, 26, 27] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1269 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  simp
end E34C.High4Auto
