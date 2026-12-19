import Mixed25Tree32Bundle

namespace E34C.Mixed25
def state731 : MaskPartial ℕ := ⟨[(some (0, 1), 19), (some (0, 0), 22), (some (0, 4), 1), (none, 0)], 19136658, 4718664⟩
theorem tree731 : encodedSearch all diff 6 choices state731 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state731 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state731 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state731 (some (0, 2)) = [15, 23] by decide]
    decide
  rw [hactive]
  simp
def state733 : MaskPartial ℕ := ⟨[(some (0, 1), 20), (some (0, 0), 22), (some (0, 4), 1), (none, 0)], 19398738, 13631532⟩
theorem tree733 : encodedSearch all diff 6 choices state733 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state733 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state733 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state733 (some (0, 2)) = [16] by decide]
    decide
  rw [hactive]
  simp
def state734 : MaskPartial ℕ := ⟨[(some (0, 0), 22), (some (0, 4), 1), (none, 0)], 18874386, 4194312⟩
theorem tree734 : encodedSearch all diff 6 choices state734 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state734 (some (0, 1)) (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state734 (some (0, 1)) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [2, 3, 5, 6, 8, 9, 11, 12, 14, 17, 19, 20] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state734 (some (0, 1)) = [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20] by decide]
    have hc0 : ([2, 3, 5, 6] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state734 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [2, 3, 5, 6] := by decide
    have hc1 : ([7, 8, 9, 10] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state734 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [8, 9] := by decide
    have hc2 : ([11, 12, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state734 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [11, 12, 14] := by decide
    have hc3 : ([16, 17, 19, 20] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state734 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [17, 19, 20] := by decide
    change ([2, 3, 5, 6] ++ [7, 8, 9, 10] ++ [11, 12, 14, 15] ++ [16, 17, 19, 20]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state734 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [2, 3, 5, 6, 8, 9, 11, 12, 14, 17, 19, 20]
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change encodedSearch all diff 6 choices state702 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree702
  · change encodedSearch all diff 6 choices state703 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree703
  · change encodedSearch all diff 6 choices state708 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree708
  · change encodedSearch all diff 6 choices state709 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree709
  · change encodedSearch all diff 6 choices state712 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree712
  · change encodedSearch all diff 6 choices state713 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree713
  · change encodedSearch all diff 6 choices state717 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree717
  · change encodedSearch all diff 6 choices state720 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree720
  · change encodedSearch all diff 6 choices state723 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree723
  · change encodedSearch all diff 6 choices state728 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree728
  · change encodedSearch all diff 6 choices state731 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree731
  · change encodedSearch all diff 6 choices state733 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree733
def state737 : MaskPartial ℕ := ⟨[(some (0, 1), 2), (some (0, 0), 23), (some (0, 4), 1), (none, 0)], 20971530, 10485780⟩
theorem tree737 : encodedSearch all diff 6 choices state737 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state737 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state737 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state737 (some (0, 2)) = [5, 20] by decide]
    decide
  rw [hactive]
  simp
def state741 : MaskPartial ℕ := ⟨[(some (0, 1), 4), (some (0, 0), 23), (some (0, 4), 1), (none, 0)], 20971530, 11010132⟩
theorem tree741 : encodedSearch all diff 6 choices state741 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state741 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state741 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state741 (some (0, 2)) = [5, 7, 20] by decide]
    decide
  rw [hactive]
  simp
def state742 : MaskPartial ℕ := ⟨[(some (0, 1), 5), (some (0, 0), 23), (some (0, 4), 1), (none, 0)], 23068698, 9699492⟩
theorem tree742 : encodedSearch all diff 6 choices state742 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state742 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state742 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state742 (some (0, 2)) = [] by decide]
    decide
  rw [hactive]
  simp
def state744 : MaskPartial ℕ := ⟨[(some (0, 1), 7), (some (0, 0), 23), (some (0, 4), 1), (none, 0)], 21495882, 8716932⟩
theorem tree744 : encodedSearch all diff 6 choices state744 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state744 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state744 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state744 (some (0, 2)) = [] by decide]
    decide
  rw [hactive]
  simp
def state750 : MaskPartial ℕ := ⟨[(some (0, 1), 14), (some (0, 0), 23), (some (0, 4), 1), (none, 0)], 20983818, 8473092⟩
theorem tree750 : encodedSearch all diff 6 choices state750 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state750 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state750 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state750 (some (0, 2)) = [11] by decide]
    decide
  rw [hactive]
  simp
end E34C.Mixed25

namespace E34C.Mixed25
def state751 : MaskPartial ℕ := ⟨[(some (0, 1), 15), (some (0, 0), 23), (some (0, 4), 1), (none, 0)], 20989962, 8553732⟩
theorem tree751 : encodedSearch all diff 6 choices state751 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state751 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state751 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state751 (some (0, 2)) = [] by decide]
    decide
  rw [hactive]
  simp
def state755 : MaskPartial ℕ := ⟨[(some (0, 1), 17), (some (0, 0), 23), (some (0, 4), 1), (none, 0)], 21037578, 9044292⟩
theorem tree755 : encodedSearch all diff 6 choices state755 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state755 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state755 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state755 (some (0, 2)) = [14, 20] by decide]
    decide
  rw [hactive]
  simp
def state759 : MaskPartial ℕ := ⟨[(some (0, 1), 19), (some (0, 0), 23), (some (0, 4), 1), (none, 0)], 21233802, 11010132⟩
theorem tree759 : encodedSearch all diff 6 choices state759 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state759 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state759 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state759 (some (0, 2)) = [16, 20] by decide]
    decide
  rw [hactive]
  simp
def state761 : MaskPartial ℕ := ⟨[(some (0, 1), 21), (some (0, 0), 23), (some (0, 4), 1), (none, 0)], 22020138, 10485780⟩
theorem tree761 : encodedSearch all diff 6 choices state761 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state761 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state761 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state761 (some (0, 2)) = [18] by decide]
    decide
  rw [hactive]
  simp
def state762 : MaskPartial ℕ := ⟨[(some (0, 0), 23), (some (0, 4), 1), (none, 0)], 20971530, 8388612⟩
theorem tree762 : encodedSearch all diff 6 choices state762 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state762 (some (0, 1)) (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state762 (some (0, 1)) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [2, 4, 5, 7, 14, 15, 17, 19, 21] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state762 (some (0, 1)) = [2, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 21] by decide]
    have hc0 : ([2, 4, 5, 6] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state762 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [2, 4, 5] := by decide
    have hc1 : ([7, 8, 9, 10] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state762 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [7] := by decide
    have hc2 : ([11, 14, 15, 16] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state762 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [14, 15] := by decide
    have hc3 : ([17, 18, 19, 21] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state762 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [17, 19, 21] := by decide
    change ([2, 4, 5, 6] ++ [7, 8, 9, 10] ++ [11, 14, 15, 16] ++ [17, 18, 19, 21]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state762 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [2, 4, 5, 7, 14, 15, 17, 19, 21]
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change encodedSearch all diff 6 choices state737 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree737
  · change encodedSearch all diff 6 choices state741 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree741
  · change encodedSearch all diff 6 choices state742 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree742
  · change encodedSearch all diff 6 choices state744 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree744
  · change encodedSearch all diff 6 choices state750 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree750
  · change encodedSearch all diff 6 choices state751 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree751
  · change encodedSearch all diff 6 choices state755 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree755
  · change encodedSearch all diff 6 choices state759 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree759
  · change encodedSearch all diff 6 choices state761 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree761
def state763 : MaskPartial ℕ := ⟨[(some (0, 4), 1), (none, 0)], 16777218, 0⟩
theorem tree763 : encodedSearch all diff 6 choices state763 [some (0, 0), some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state763 (some (0, 0)) (some (0, 1)) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state763 (some (0, 0)) [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state763 (some (0, 0)) = [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] by decide]
    have hc0 : ([2, 3, 4, 5] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state763 (some (0, 0)) a) [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [2, 3, 4, 5] := by decide
    have hc1 : ([6, 7, 8, 9] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state763 (some (0, 0)) a) [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [6, 7, 8, 9] := by decide
    have hc2 : ([10, 11, 12, 14] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state763 (some (0, 0)) a) [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [10, 11, 12, 14] := by decide
    have hc3 : ([15, 16, 17, 18] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state763 (some (0, 0)) a) [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [15, 16, 17, 18] := by decide
    have hc4 : ([19, 20, 21, 22] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state763 (some (0, 0)) a) [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [19, 20, 21, 22] := by decide
    have hc5 : ([23] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state763 (some (0, 0)) a) [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [23] := by decide
    change ([2, 3, 4, 5] ++ [6, 7, 8, 9] ++ [10, 11, 12, 14] ++ [15, 16, 17, 18] ++ [19, 20, 21, 22] ++ [23]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state763 (some (0, 0)) a) [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]
    simp only [List.filter_append, hc0, hc1, hc2, hc3, hc4, hc5]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change encodedSearch all diff 6 choices state100 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree100
  · change encodedSearch all diff 6 choices state139 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree139
  · change encodedSearch all diff 6 choices state165 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree165
  · change encodedSearch all diff 6 choices state199 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree199
  · change encodedSearch all diff 6 choices state230 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree230
  · change encodedSearch all diff 6 choices state264 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree264
  · change encodedSearch all diff 6 choices state301 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree301
  · change encodedSearch all diff 6 choices state329 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree329
  · change encodedSearch all diff 6 choices state361 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree361
  · change encodedSearch all diff 6 choices state394 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree394
  · change encodedSearch all diff 6 choices state429 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree429
  · change encodedSearch all diff 6 choices state467 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree467
  · change encodedSearch all diff 6 choices state498 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree498
  · change encodedSearch all diff 6 choices state529 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree529
  · change encodedSearch all diff 6 choices state565 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree565
  · change encodedSearch all diff 6 choices state591 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree591
  · change encodedSearch all diff 6 choices state624 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree624
  · change encodedSearch all diff 6 choices state667 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree667
  · change encodedSearch all diff 6 choices state696 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree696
  · change encodedSearch all diff 6 choices state734 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree734
  · change encodedSearch all diff 6 choices state762 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree762
def state766 : MaskPartial ℕ := ⟨[(some (0, 1), 2), (some (0, 0), 1), (some (0, 4), 5), (none, 0)], 7340088, 25165830⟩
theorem tree766 : encodedSearch all diff 6 choices state766 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state766 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state766 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state766 (some (0, 2)) = [6, 23] by decide]
    decide
  rw [hactive]
  simp
def state767 : MaskPartial ℕ := ⟨[(some (0, 1), 7), (some (0, 0), 1), (some (0, 4), 5), (none, 0)], 11534388, 17563842⟩
theorem tree767 : encodedSearch all diff 6 choices state767 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state767 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state767 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state767 (some (0, 2)) = [] by decide]
    decide
  rw [hactive]
  simp
end E34C.Mixed25

namespace E34C.Mixed25
def state770 : MaskPartial ℕ := ⟨[(some (0, 2), 14), (some (0, 1), 9), (some (0, 0), 1), (some (0, 4), 5), (none, 0)], 3158064, 16993026⟩
theorem tree770 : encodedSearch all diff 6 choices state770 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state770 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state770 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state770 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state771 : MaskPartial ℕ := ⟨[(some (0, 2), 22), (some (0, 1), 9), (some (0, 0), 1), (some (0, 4), 5), (none, 0)], 3158064, 21168906⟩
theorem tree771 : encodedSearch all diff 6 choices state771 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state771 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state771 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state771 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state772 : MaskPartial ℕ := ⟨[(some (0, 1), 9), (some (0, 0), 1), (some (0, 4), 5), (none, 0)], 3145776, 16974594⟩
theorem tree772 : encodedSearch all diff 6 choices state772 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state772 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state772 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [14, 22] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state772 (some (0, 2)) = [6, 14, 22] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl
  · change encodedSearch all diff 6 choices state770 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree770
  · change encodedSearch all diff 6 choices state771 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree771
def state773 : MaskPartial ℕ := ⟨[(some (0, 2), 6), (some (0, 1), 10), (some (0, 0), 1), (some (0, 4), 5), (none, 0)], 3145776, 17401410⟩
theorem tree773 : encodedSearch all diff 6 choices state773 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state773 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state773 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state773 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state778 : MaskPartial ℕ := ⟨[(some (0, 1), 10), (some (0, 0), 1), (some (0, 4), 5), (none, 0)], 3145776, 16877058⟩
theorem tree778 : encodedSearch all diff 6 choices state778 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state778 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state778 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [6] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state778 (some (0, 2)) = [6, 14, 15, 18, 22] by decide]
    have hc0 : ([6, 14, 15, 18] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state778 (some (0, 2)) a) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [6] := by decide
    have hc1 : ([22] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state778 (some (0, 2)) a) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([6, 14, 15, 18] ++ [22]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state778 (some (0, 2)) a) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [6]
    simp only [List.filter_append, hc0, hc1]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 6 choices state773 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree773
def state780 : MaskPartial ℕ := ⟨[(some (0, 1), 11), (some (0, 0), 1), (some (0, 4), 5), (none, 0)], 3670128, 16829442⟩
theorem tree780 : encodedSearch all diff 6 choices state780 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state780 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state780 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state780 (some (0, 2)) = [7] by decide]
    decide
  rw [hactive]
  simp
def state782 : MaskPartial ℕ := ⟨[(some (0, 2), 18), (some (0, 1), 13), (some (0, 0), 1), (some (0, 4), 5), (none, 0)], 3277104, 17051778⟩
theorem tree782 : encodedSearch all diff 6 choices state782 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state782 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state782 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state782 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state783 : MaskPartial ℕ := ⟨[(some (0, 1), 13), (some (0, 0), 1), (some (0, 4), 5), (none, 0)], 3277104, 16789506⟩
theorem tree783 : encodedSearch all diff 6 choices state783 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state783 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state783 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [18] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state783 (some (0, 2)) = [18] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 6 choices state782 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree782
end E34C.Mixed25

namespace E34C.Mixed25
def state784 : MaskPartial ℕ := ⟨[(some (0, 1), 14), (some (0, 0), 1), (some (0, 4), 5), (none, 0)], 3211824, 16807938⟩
theorem tree784 : encodedSearch all diff 6 choices state784 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state784 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state784 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state784 (some (0, 2)) = [] by decide]
    decide
  rw [hactive]
  simp
def state786 : MaskPartial ℕ := ⟨[(some (0, 1), 16), (some (0, 0), 1), (some (0, 4), 5), (none, 0)], 3164208, 16877058⟩
theorem tree786 : encodedSearch all diff 6 choices state786 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state786 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state786 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state786 (some (0, 2)) = [12] by decide]
    decide
  rw [hactive]
  simp
def state787 : MaskPartial ℕ := ⟨[(some (0, 2), 22), (some (0, 1), 17), (some (0, 0), 1), (some (0, 4), 5), (none, 0)], 3158064, 21168906⟩
theorem tree787 : encodedSearch all diff 6 choices state787 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state787 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state787 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state787 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state788 : MaskPartial ℕ := ⟨[(some (0, 1), 17), (some (0, 0), 1), (some (0, 4), 5), (none, 0)], 3158064, 16974594⟩
theorem tree788 : encodedSearch all diff 6 choices state788 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state788 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state788 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [22] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state788 (some (0, 2)) = [22] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 6 choices state787 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree787
def state791 : MaskPartial ℕ := ⟨[(some (0, 2), 22), (some (0, 1), 18), (some (0, 0), 1), (some (0, 4), 5), (none, 0)], 3158064, 21365130⟩
theorem tree791 : encodedSearch all diff 6 choices state791 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state791 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state791 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state791 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state792 : MaskPartial ℕ := ⟨[(some (0, 1), 18), (some (0, 0), 1), (some (0, 4), 5), (none, 0)], 3158064, 17170818⟩
theorem tree792 : encodedSearch all diff 6 choices state792 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state792 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state792 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [22] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state792 (some (0, 2)) = [6, 14, 22] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 6 choices state791 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree791
def state796 : MaskPartial ℕ := ⟨[(some (0, 0), 1), (some (0, 4), 5), (none, 0)], 3145776, 16777218⟩
theorem tree796 : encodedSearch all diff 6 choices state796 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state796 (some (0, 1)) (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state796 (some (0, 1)) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [2, 7, 9, 10, 11, 13, 14, 16, 17, 18] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state796 (some (0, 1)) = [2, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 23, 24] by decide]
    have hc0 : ([2, 7, 8, 9] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state796 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [2, 7, 9] := by decide
    have hc1 : ([10, 11, 12, 13] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state796 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [10, 11, 13] := by decide
    have hc2 : ([14, 16, 17, 18] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state796 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [14, 16, 17, 18] := by decide
    have hc3 : ([19, 23, 24] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state796 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([2, 7, 8, 9] ++ [10, 11, 12, 13] ++ [14, 16, 17, 18] ++ [19, 23, 24]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state796 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [2, 7, 9, 10, 11, 13, 14, 16, 17, 18]
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change encodedSearch all diff 6 choices state766 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree766
  · change encodedSearch all diff 6 choices state767 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree767
  · change encodedSearch all diff 6 choices state772 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree772
  · change encodedSearch all diff 6 choices state778 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree778
  · change encodedSearch all diff 6 choices state780 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree780
  · change encodedSearch all diff 6 choices state783 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree783
  · change encodedSearch all diff 6 choices state784 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree784
  · change encodedSearch all diff 6 choices state786 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree786
  · change encodedSearch all diff 6 choices state788 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree788
  · change encodedSearch all diff 6 choices state792 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree792
def state799 : MaskPartial ℕ := ⟨[(some (0, 1), 1), (some (0, 0), 2), (some (0, 4), 5), (none, 0)], 7340088, 25165830⟩
theorem tree799 : encodedSearch all diff 6 choices state799 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state799 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state799 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state799 (some (0, 2)) = [6, 23] by decide]
    decide
  rw [hactive]
  simp
end E34C.Mixed25

namespace E34C.Mixed25
def state800 : MaskPartial ℕ := ⟨[(some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 5), (none, 0)], 22020138, 10748052⟩
theorem tree800 : encodedSearch all diff 6 choices state800 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state800 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state800 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state800 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state801 : MaskPartial ℕ := ⟨[(some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 5), (none, 0)], 22020138, 10485780⟩
theorem tree801 : encodedSearch all diff 6 choices state801 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state801 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state801 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [7] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state801 (some (0, 2)) = [7] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 6 choices state800 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree800
def state802 : MaskPartial ℕ := ⟨[(some (0, 2), 7), (some (0, 1), 6), (some (0, 0), 2), (some (0, 4), 5), (none, 0)], 22020138, 11272404⟩
theorem tree802 : encodedSearch all diff 6 choices state802 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state802 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state802 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state802 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state803 : MaskPartial ℕ := ⟨[(some (0, 1), 6), (some (0, 0), 2), (some (0, 4), 5), (none, 0)], 22020138, 11010132⟩
theorem tree803 : encodedSearch all diff 6 choices state803 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state803 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state803 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [7] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state803 (some (0, 2)) = [7] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 6 choices state802 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree802
def state806 : MaskPartial ℕ := ⟨[(some (0, 2), 13), (some (0, 1), 8), (some (0, 0), 2), (some (0, 4), 5), (none, 0)], 5261352, 9056580⟩
theorem tree806 : encodedSearch all diff 6 choices state806 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state806 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state806 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state806 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state808 : MaskPartial ℕ := ⟨[(some (0, 1), 8), (some (0, 0), 2), (some (0, 4), 5), (none, 0)], 5242920, 9044292⟩
theorem tree808 : encodedSearch all diff 6 choices state808 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state808 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state808 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [13] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state808 (some (0, 2)) = [7, 11, 13, 24] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 6 choices state806 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree806
def state811 : MaskPartial ℕ := ⟨[(some (0, 2), 7), (some (0, 1), 10), (some (0, 0), 2), (some (0, 4), 5), (none, 0)], 5242920, 8816004⟩
theorem tree811 : encodedSearch all diff 6 choices state811 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state811 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state811 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state811 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state815 : MaskPartial ℕ := ⟨[(some (0, 1), 10), (some (0, 0), 2), (some (0, 4), 5), (none, 0)], 5242920, 8553732⟩
theorem tree815 : encodedSearch all diff 6 choices state815 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state815 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state815 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [7] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state815 (some (0, 2)) = [6, 7, 13, 15, 24] by decide]
    have hc0 : ([6, 7, 13, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state815 (some (0, 2)) a) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [7] := by decide
    have hc1 : ([24] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state815 (some (0, 2)) a) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([6, 7, 13, 15] ++ [24]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state815 (some (0, 2)) a) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [7]
    simp only [List.filter_append, hc0, hc1]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 6 choices state811 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree811
end E34C.Mixed25

namespace E34C.Mixed25
def state816 : MaskPartial ℕ := ⟨[(some (0, 1), 11), (some (0, 0), 2), (some (0, 4), 5), (none, 0)], 5767272, 8473092⟩
theorem tree816 : encodedSearch all diff 6 choices state816 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state816 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state816 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state816 (some (0, 2)) = [] by decide]
    decide
  rw [hactive]
  simp
def state818 : MaskPartial ℕ := ⟨[(some (0, 1), 12), (some (0, 0), 2), (some (0, 4), 5), (none, 0)], 5505192, 8434692⟩
theorem tree818 : encodedSearch all diff 6 choices state818 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state818 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state818 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state818 (some (0, 2)) = [9] by decide]
    decide
  rw [hactive]
  simp
def state819 : MaskPartial ℕ := ⟨[(some (0, 1), 13), (some (0, 0), 2), (some (0, 4), 5), (none, 0)], 5374248, 8419332⟩
theorem tree819 : encodedSearch all diff 6 choices state819 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state819 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state819 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state819 (some (0, 2)) = [] by decide]
    decide
  rw [hactive]
  simp
def state822 : MaskPartial ℕ := ⟨[(some (0, 1), 17), (some (0, 0), 2), (some (0, 4), 5), (none, 0)], 5255208, 8553732⟩
theorem tree822 : encodedSearch all diff 6 choices state822 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state822 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state822 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state822 (some (0, 2)) = [14] by decide]
    decide
  rw [hactive]
  simp
def state824 : MaskPartial ℕ := ⟨[(some (0, 2), 24), (some (0, 1), 19), (some (0, 0), 2), (some (0, 4), 5), (none, 0)], 5261352, 25821510⟩
theorem tree824 : encodedSearch all diff 6 choices state824 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state824 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state824 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state824 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state825 : MaskPartial ℕ := ⟨[(some (0, 1), 19), (some (0, 0), 2), (some (0, 4), 5), (none, 0)], 5261352, 9044292⟩
theorem tree825 : encodedSearch all diff 6 choices state825 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state825 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state825 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [24] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state825 (some (0, 2)) = [24] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 6 choices state824 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree824
def state828 : MaskPartial ℕ := ⟨[(some (0, 0), 2), (some (0, 4), 5), (none, 0)], 5242920, 8388612⟩
theorem tree828 : encodedSearch all diff 6 choices state828 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state828 (some (0, 1)) (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state828 (some (0, 1)) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [1, 4, 6, 8, 10, 11, 12, 13, 17, 19] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state828 (some (0, 1)) = [1, 4, 6, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 21, 23] by decide]
    have hc0 : ([1, 4, 6, 8] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state828 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [1, 4, 6, 8] := by decide
    have hc1 : ([9, 10, 11, 12] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state828 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [10, 11, 12] := by decide
    have hc2 : ([13, 14, 17, 18] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state828 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [13, 17] := by decide
    have hc3 : ([19, 21, 23] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state828 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [19] := by decide
    change ([1, 4, 6, 8] ++ [9, 10, 11, 12] ++ [13, 14, 17, 18] ++ [19, 21, 23]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state828 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [1, 4, 6, 8, 10, 11, 12, 13, 17, 19]
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change encodedSearch all diff 6 choices state799 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree799
  · change encodedSearch all diff 6 choices state801 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree801
  · change encodedSearch all diff 6 choices state803 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree803
  · change encodedSearch all diff 6 choices state808 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree808
  · change encodedSearch all diff 6 choices state815 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree815
  · change encodedSearch all diff 6 choices state816 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree816
  · change encodedSearch all diff 6 choices state818 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree818
  · change encodedSearch all diff 6 choices state819 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree819
  · change encodedSearch all diff 6 choices state822 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree822
  · change encodedSearch all diff 6 choices state825 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree825
def state829 : MaskPartial ℕ := ⟨[(some (0, 2), 8), (some (0, 1), 6), (some (0, 0), 3), (some (0, 4), 5), (none, 0)], 26214438, 4849992⟩
theorem tree829 : encodedSearch all diff 6 choices state829 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state829 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state829 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state829 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
end E34C.Mixed25

namespace E34C.Mixed25
def state830 : MaskPartial ℕ := ⟨[(some (0, 1), 6), (some (0, 0), 3), (some (0, 4), 5), (none, 0)], 26214438, 4718664⟩
theorem tree830 : encodedSearch all diff 6 choices state830 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state830 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state830 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [8] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state830 (some (0, 2)) = [8] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 6 choices state829 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree829
def state832 : MaskPartial ℕ := ⟨[(some (0, 2), 8), (some (0, 1), 7), (some (0, 0), 3), (some (0, 4), 5), (none, 0)], 26214438, 6685080⟩
theorem tree832 : encodedSearch all diff 6 choices state832 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state832 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state832 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state832 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state835 : MaskPartial ℕ := ⟨[(some (0, 1), 7), (some (0, 0), 3), (some (0, 4), 5), (none, 0)], 9437220, 6553752⟩
theorem tree835 : encodedSearch all diff 6 choices state835 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state835 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state835 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [8] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state835 (some (0, 2)) = [1, 8, 9, 12] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 6 choices state832 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree832
def state836 : MaskPartial ℕ := ⟨[(some (0, 1), 9), (some (0, 0), 3), (some (0, 4), 5), (none, 0)], 11534388, 4784712⟩
theorem tree836 : encodedSearch all diff 6 choices state836 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state836 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state836 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state836 (some (0, 2)) = [] by decide]
    decide
  rw [hactive]
  simp
def state838 : MaskPartial ℕ := ⟨[(some (0, 2), 8), (some (0, 1), 10), (some (0, 0), 3), (some (0, 4), 5), (none, 0)], 9437220, 4621704⟩
theorem tree838 : encodedSearch all diff 6 choices state838 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state838 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state838 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state838 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state842 : MaskPartial ℕ := ⟨[(some (0, 1), 10), (some (0, 0), 3), (some (0, 4), 5), (none, 0)], 9437220, 4490376⟩
theorem tree842 : encodedSearch all diff 6 choices state842 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state842 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state842 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [8] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state842 (some (0, 2)) = [1, 8, 12, 15, 19] by decide]
    have hc0 : ([1, 8, 12, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state842 (some (0, 2)) a) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [8] := by decide
    have hc1 : ([19] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state842 (some (0, 2)) a) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([1, 8, 12, 15] ++ [19]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state842 (some (0, 2)) a) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [8]
    simp only [List.filter_append, hc0, hc1]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 6 choices state838 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree838
def state844 : MaskPartial ℕ := ⟨[(some (0, 1), 12), (some (0, 0), 3), (some (0, 4), 5), (none, 0)], 9699492, 4272648⟩
theorem tree844 : encodedSearch all diff 6 choices state844 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state844 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state844 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state844 (some (0, 2)) = [] by decide]
    decide
  rw [hactive]
  simp
def state846 : MaskPartial ℕ := ⟨[(some (0, 1), 13), (some (0, 0), 3), (some (0, 4), 5), (none, 0)], 9568548, 4240392⟩
theorem tree846 : encodedSearch all diff 6 choices state846 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state846 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state846 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state846 (some (0, 2)) = [11] by decide]
    decide
  rw [hactive]
  simp
end E34C.Mixed25

namespace E34C.Mixed25
def state847 : MaskPartial ℕ := ⟨[(some (0, 2), 12), (some (0, 1), 14), (some (0, 0), 3), (some (0, 4), 5), (none, 0)], 9503268, 4487304⟩
theorem tree847 : encodedSearch all diff 6 choices state847 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state847 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state847 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state847 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state849 : MaskPartial ℕ := ⟨[(some (0, 1), 14), (some (0, 0), 3), (some (0, 4), 5), (none, 0)], 9503268, 4212744⟩
theorem tree849 : encodedSearch all diff 6 choices state849 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state849 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state849 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [12] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state849 (some (0, 2)) = [12, 19] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 6 choices state847 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree847
def state853 : MaskPartial ℕ := ⟨[(some (0, 1), 18), (some (0, 0), 3), (some (0, 4), 5), (none, 0)], 9449508, 4490376⟩
theorem tree853 : encodedSearch all diff 6 choices state853 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state853 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state853 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state853 (some (0, 2)) = [16] by decide]
    decide
  rw [hactive]
  simp
def state856 : MaskPartial ℕ := ⟨[(some (0, 1), 19), (some (0, 0), 3), (some (0, 4), 5), (none, 0)], 9455652, 4784712⟩
theorem tree856 : encodedSearch all diff 6 choices state856 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state856 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state856 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state856 (some (0, 2)) = [8, 17] by decide]
    decide
  rw [hactive]
  simp
def state858 : MaskPartial ℕ := ⟨[(some (0, 2), 12), (some (0, 1), 21), (some (0, 0), 3), (some (0, 4), 5), (none, 0)], 9503268, 6566040⟩
theorem tree858 : encodedSearch all diff 6 choices state858 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state858 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state858 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state858 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state860 : MaskPartial ℕ := ⟨[(some (0, 1), 21), (some (0, 0), 3), (some (0, 4), 5), (none, 0)], 9503268, 6553752⟩
theorem tree860 : encodedSearch all diff 6 choices state860 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state860 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state860 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [12] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state860 (some (0, 2)) = [1, 12, 19] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 6 choices state858 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree858
def state863 : MaskPartial ℕ := ⟨[(some (0, 0), 3), (some (0, 4), 5), (none, 0)], 9437220, 4194312⟩
theorem tree863 : encodedSearch all diff 6 choices state863 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state863 (some (0, 1)) (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state863 (some (0, 1)) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [6, 7, 9, 10, 12, 13, 14, 18, 19, 21] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state863 (some (0, 1)) = [6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 24] by decide]
    have hc0 : ([6, 7, 9, 10] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state863 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [6, 7, 9, 10] := by decide
    have hc1 : ([11, 12, 13, 14] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state863 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [12, 13, 14] := by decide
    have hc2 : ([16, 17, 18, 19] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state863 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [18, 19] := by decide
    have hc3 : ([21, 22, 24] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state863 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [21] := by decide
    change ([6, 7, 9, 10] ++ [11, 12, 13, 14] ++ [16, 17, 18, 19] ++ [21, 22, 24]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state863 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [6, 7, 9, 10, 12, 13, 14, 18, 19, 21]
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change encodedSearch all diff 6 choices state830 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree830
  · change encodedSearch all diff 6 choices state835 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree835
  · change encodedSearch all diff 6 choices state836 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree836
  · change encodedSearch all diff 6 choices state842 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree842
  · change encodedSearch all diff 6 choices state844 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree844
  · change encodedSearch all diff 6 choices state846 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree846
  · change encodedSearch all diff 6 choices state849 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree849
  · change encodedSearch all diff 6 choices state853 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree853
  · change encodedSearch all diff 6 choices state856 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree856
  · change encodedSearch all diff 6 choices state860 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree860
def state864 : MaskPartial ℕ := ⟨[(some (0, 2), 7), (some (0, 1), 2), (some (0, 0), 4), (some (0, 4), 5), (none, 0)], 22020138, 10748052⟩
theorem tree864 : encodedSearch all diff 6 choices state864 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state864 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state864 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state864 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
end E34C.Mixed25
