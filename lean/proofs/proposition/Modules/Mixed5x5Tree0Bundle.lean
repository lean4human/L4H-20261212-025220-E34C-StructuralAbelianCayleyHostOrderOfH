import Mixed5x5Base

namespace E34C.Mixed5x5
def state1 : MaskPartial ℕ := ⟨[(some (0, 2), 6), (some (0, 1), 5), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 2097682, 22020460⟩
theorem tree1 : encodedSearch all diff 6 choices state1 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state1 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state1 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state1 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state5 : MaskPartial ℕ := ⟨[(some (0, 1), 5), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 2097682, 5243180⟩
theorem tree5 : encodedSearch all diff 6 choices state5 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state5 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state5 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [6] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state5 (some (0, 2)) = [3, 6, 14, 16, 23] by decide]
    have hc0 : ([3, 6, 14, 16] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state5 (some (0, 2)) a) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [6] := by decide
    have hc1 : ([23] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state5 (some (0, 2)) a) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([3, 6, 14, 16] ++ [23]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state5 (some (0, 2)) a) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [6]
    simp only [List.filter_append, hc0, hc1]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 6 choices state1 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree1
def state6 : MaskPartial ℕ := ⟨[(some (0, 0), 2), (some (0, 4), 1), (none, 0)], 18, 12⟩
theorem tree6 : encodedSearch all diff 6 choices state6 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state6 (some (0, 1)) (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state6 (some (0, 1)) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [5] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state6 (some (0, 1)) = [5] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 6 choices state5 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree5
def state8 : MaskPartial ℕ := ⟨[(some (0, 2), 6), (some (0, 1), 2), (some (0, 0), 5), (some (0, 4), 1), (none, 0)], 2097682, 22020460⟩
theorem tree8 : encodedSearch all diff 6 choices state8 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state8 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state8 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state8 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state12 : MaskPartial ℕ := ⟨[(some (0, 1), 2), (some (0, 0), 5), (some (0, 4), 1), (none, 0)], 2097682, 5243180⟩
theorem tree12 : encodedSearch all diff 6 choices state12 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state12 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state12 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [6] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state12 (some (0, 2)) = [3, 6, 14, 16, 23] by decide]
    have hc0 : ([3, 6, 14, 16] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state12 (some (0, 2)) a) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [6] := by decide
    have hc1 : ([23] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state12 (some (0, 2)) a) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([3, 6, 14, 16] ++ [23]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state12 (some (0, 2)) a) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [6]
    simp only [List.filter_append, hc0, hc1]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 6 choices state8 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree8
def state14 : MaskPartial ℕ := ⟨[(some (0, 1), 7), (some (0, 0), 5), (some (0, 4), 1), (none, 0)], 18874962, 9437356⟩
theorem tree14 : encodedSearch all diff 6 choices state14 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state14 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state14 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state14 (some (0, 2)) = [11] by decide]
    decide
  rw [hactive]
  simp
def state16 : MaskPartial ℕ := ⟨[(some (0, 1), 8), (some (0, 0), 5), (some (0, 4), 1), (none, 0)], 10486418, 5243180⟩
theorem tree16 : encodedSearch all diff 6 choices state16 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state16 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state16 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state16 (some (0, 2)) = [12] by decide]
    decide
  rw [hactive]
  simp
def state19 : MaskPartial ℕ := ⟨[(some (0, 1), 10), (some (0, 0), 5), (some (0, 4), 1), (none, 0)], 2179602, 1082400⟩
theorem tree19 : encodedSearch all diff 6 choices state19 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state19 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state19 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state19 (some (0, 2)) = [6, 19] by decide]
    decide
  rw [hactive]
  simp
end E34C.Mixed5x5

namespace E34C.Mixed5x5
def state24 : MaskPartial ℕ := ⟨[(some (0, 1), 13), (some (0, 0), 5), (some (0, 4), 1), (none, 0)], 2363922, 5382432⟩
theorem tree24 : encodedSearch all diff 6 choices state24 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state24 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state24 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state24 (some (0, 2)) = [14, 17] by decide]
    decide
  rw [hactive]
  simp
def state27 : MaskPartial ℕ := ⟨[(some (0, 1), 15), (some (0, 0), 5), (some (0, 4), 1), (none, 0)], 2624018, 1082400⟩
theorem tree27 : encodedSearch all diff 6 choices state27 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state27 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state27 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state27 (some (0, 2)) = [16, 24] by decide]
    decide
  rw [hactive]
  simp
def state30 : MaskPartial ℕ := ⟨[(some (0, 1), 16), (some (0, 0), 5), (some (0, 4), 1), (none, 0)], 2131474, 1656864⟩
theorem tree30 : encodedSearch all diff 6 choices state30 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state30 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state30 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state30 (some (0, 2)) = [6, 20] by decide]
    decide
  rw [hactive]
  simp
def state36 : MaskPartial ℕ := ⟨[(some (0, 1), 22), (some (0, 0), 5), (some (0, 4), 1), (none, 0)], 2097682, 5382432⟩
theorem tree36 : encodedSearch all diff 6 choices state36 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state36 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state36 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state36 (some (0, 2)) = [6, 23] by decide]
    decide
  rw [hactive]
  simp
def state37 : MaskPartial ℕ := ⟨[(some (0, 1), 23), (some (0, 0), 5), (some (0, 4), 1), (none, 0)], 6292242, 9703584⟩
theorem tree37 : encodedSearch all diff 6 choices state37 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state37 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state37 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state37 (some (0, 2)) = [] by decide]
    decide
  rw [hactive]
  simp
def state39 : MaskPartial ℕ := ⟨[(some (0, 0), 5), (some (0, 4), 1), (none, 0)], 2097682, 1048608⟩
theorem tree39 : encodedSearch all diff 6 choices state39 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state39 (some (0, 1)) (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state39 (some (0, 1)) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [2, 7, 8, 10, 13, 15, 16, 22, 23] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state39 (some (0, 1)) = [2, 7, 8, 10, 11, 12, 13, 15, 16, 17, 19, 20, 22, 23, 24] by decide]
    have hc0 : ([2, 7, 8, 10] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state39 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [2, 7, 8, 10] := by decide
    have hc1 : ([11, 12, 13, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state39 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [13, 15] := by decide
    have hc2 : ([16, 17, 19, 20] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state39 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [16] := by decide
    have hc3 : ([22, 23, 24] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state39 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [22, 23] := by decide
    change ([2, 7, 8, 10] ++ [11, 12, 13, 15] ++ [16, 17, 19, 20] ++ [22, 23, 24]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state39 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [2, 7, 8, 10, 13, 15, 16, 22, 23]
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change encodedSearch all diff 6 choices state12 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree12
  · change encodedSearch all diff 6 choices state14 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree14
  · change encodedSearch all diff 6 choices state16 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree16
  · change encodedSearch all diff 6 choices state19 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree19
  · change encodedSearch all diff 6 choices state24 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree24
  · change encodedSearch all diff 6 choices state27 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree27
  · change encodedSearch all diff 6 choices state30 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree30
  · change encodedSearch all diff 6 choices state36 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree36
  · change encodedSearch all diff 6 choices state37 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree37
def state40 : MaskPartial ℕ := ⟨[(some (0, 4), 1), (none, 0)], 18, 0⟩
theorem tree40 : encodedSearch all diff 6 choices state40 [some (0, 0), some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state40 (some (0, 0)) (some (0, 1)) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state40 (some (0, 0)) [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [2, 5] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state40 (some (0, 0)) = [2, 5] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl
  · change encodedSearch all diff 6 choices state6 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree6
  · change encodedSearch all diff 6 choices state39 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree39
def state41 : MaskPartial ℕ := ⟨[(none, 0)], 0, 0⟩
theorem tree41 : encodedSearch all diff 6 choices state41 [some (0, 4), some (0, 0), some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state41 (some (0, 4)) (some (0, 0)) [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state41 (some (0, 4)) [some (0, 0), some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [1] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state41 (some (0, 4)) = [1] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 6 choices state40 [some (0, 0), some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree40
end E34C.Mixed5x5
