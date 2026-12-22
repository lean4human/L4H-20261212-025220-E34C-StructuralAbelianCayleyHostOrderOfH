import Mixed25Tree24Bundle

namespace E34C.Mixed25
def state576 : MaskPartial ℕ := ⟨[(some (0, 2), 10), (some (0, 1), 9), (some (0, 0), 18), (some (0, 4), 1), (none, 0)], 16908546, 362112⟩
theorem tree576 : encodedSearch all diff 6 choices state576 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state576 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state576 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state576 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state577 : MaskPartial ℕ := ⟨[(some (0, 2), 19), (some (0, 1), 9), (some (0, 0), 18), (some (0, 4), 1), (none, 0)], 16942338, 852672⟩
theorem tree577 : encodedSearch all diff 6 choices state577 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state577 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state577 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state577 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state578 : MaskPartial ℕ := ⟨[(some (0, 1), 9), (some (0, 0), 18), (some (0, 4), 1), (none, 0)], 16908546, 328320⟩
theorem tree578 : encodedSearch all diff 6 choices state578 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state578 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state578 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [10, 19] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state578 (some (0, 2)) = [10, 19] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl
  · change encodedSearch all diff 6 choices state576 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree576
  · change encodedSearch all diff 6 choices state577 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree577
def state581 : MaskPartial ℕ := ⟨[(some (0, 1), 11), (some (0, 0), 18), (some (0, 4), 1), (none, 0)], 16942338, 280704⟩
theorem tree581 : encodedSearch all diff 6 choices state581 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state581 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state581 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state581 (some (0, 2)) = [3, 19] by decide]
    decide
  rw [hactive]
  simp
def state584 : MaskPartial ℕ := ⟨[(some (0, 1), 14), (some (0, 0), 18), (some (0, 4), 1), (none, 0)], 16920834, 2377872⟩
theorem tree584 : encodedSearch all diff 6 choices state584 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state584 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state584 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state584 (some (0, 2)) = [6] by decide]
    decide
  rw [hactive]
  simp
def state586 : MaskPartial ℕ := ⟨[(some (0, 1), 16), (some (0, 0), 18), (some (0, 4), 1), (none, 0)], 16942338, 8716932⟩
theorem tree586 : encodedSearch all diff 6 choices state586 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state586 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state586 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state586 (some (0, 2)) = [] by decide]
    decide
  rw [hactive]
  simp
def state588 : MaskPartial ℕ := ⟨[(some (0, 1), 20), (some (0, 0), 18), (some (0, 4), 1), (none, 0)], 17432898, 9699492⟩
theorem tree588 : encodedSearch all diff 6 choices state588 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state588 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state588 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state588 (some (0, 2)) = [12] by decide]
    decide
  rw [hactive]
  simp
def state591 : MaskPartial ℕ := ⟨[(some (0, 0), 18), (some (0, 4), 1), (none, 0)], 16908546, 262272⟩
theorem tree591 : encodedSearch all diff 6 choices state591 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state591 (some (0, 1)) (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state591 (some (0, 1)) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [2, 3, 5, 9, 11, 14, 16, 20] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state591 (some (0, 1)) = [2, 3, 4, 5, 6, 7, 9, 11, 12, 14, 15, 16, 20, 21, 23] by decide]
    have hc0 : ([2, 3, 4, 5] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state591 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [2, 3, 5] := by decide
    have hc1 : ([6, 7, 9, 11] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state591 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [9, 11] := by decide
    have hc2 : ([12, 14, 15, 16] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state591 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [14, 16] := by decide
    have hc3 : ([20, 21, 23] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state591 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [20] := by decide
    change ([2, 3, 4, 5] ++ [6, 7, 9, 11] ++ [12, 14, 15, 16] ++ [20, 21, 23]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state591 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [2, 3, 5, 9, 11, 14, 16, 20]
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change encodedSearch all diff 6 choices state569 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree569
  · change encodedSearch all diff 6 choices state571 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree571
  · change encodedSearch all diff 6 choices state573 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree573
  · change encodedSearch all diff 6 choices state578 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree578
  · change encodedSearch all diff 6 choices state581 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree581
  · change encodedSearch all diff 6 choices state584 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree584
  · change encodedSearch all diff 6 choices state586 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree586
  · change encodedSearch all diff 6 choices state588 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree588
end E34C.Mixed25

namespace E34C.Mixed25
def state595 : MaskPartial ℕ := ⟨[(some (0, 2), 20), (some (0, 1), 2), (some (0, 0), 19), (some (0, 4), 1), (none, 0)], 17039490, 10092900⟩
theorem tree595 : encodedSearch all diff 6 choices state595 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state595 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state595 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state595 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state597 : MaskPartial ℕ := ⟨[(some (0, 1), 2), (some (0, 0), 19), (some (0, 4), 1), (none, 0)], 17039490, 9044292⟩
theorem tree597 : encodedSearch all diff 6 choices state597 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state597 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state597 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [20] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state597 (some (0, 2)) = [3, 9, 12, 20, 23] by decide]
    have hc0 : ([3, 9, 12, 20] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state597 (some (0, 2)) a) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [20] := by decide
    have hc1 : ([23] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state597 (some (0, 2)) a) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([3, 9, 12, 20] ++ [23]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state597 (some (0, 2)) a) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [20]
    simp only [List.filter_append, hc0, hc1]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 6 choices state595 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree595
def state599 : MaskPartial ℕ := ⟨[(some (0, 1), 3), (some (0, 0), 19), (some (0, 4), 1), (none, 0)], 25428102, 4784712⟩
theorem tree599 : encodedSearch all diff 6 choices state599 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state599 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state599 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state599 (some (0, 2)) = [21] by decide]
    decide
  rw [hactive]
  simp
def state606 : MaskPartial ℕ := ⟨[(some (0, 2), 20), (some (0, 1), 8), (some (0, 0), 19), (some (0, 4), 1), (none, 0)], 17051778, 1722720⟩
theorem tree606 : encodedSearch all diff 6 choices state606 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state606 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state606 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state606 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state607 : MaskPartial ℕ := ⟨[(some (0, 1), 8), (some (0, 0), 19), (some (0, 4), 1), (none, 0)], 17039490, 674112⟩
theorem tree607 : encodedSearch all diff 6 choices state607 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state607 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state607 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [20] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state607 (some (0, 2)) = [9, 12, 15, 20] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 6 choices state606 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree606
def state608 : MaskPartial ℕ := ⟨[(some (0, 1), 9), (some (0, 0), 19), (some (0, 4), 1), (none, 0)], 17170818, 624192⟩
theorem tree608 : encodedSearch all diff 6 choices state608 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state608 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state608 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state608 (some (0, 2)) = [] by decide]
    decide
  rw [hactive]
  simp
def state611 : MaskPartial ℕ := ⟨[(some (0, 1), 11), (some (0, 0), 19), (some (0, 4), 1), (none, 0)], 17073282, 674112⟩
theorem tree611 : encodedSearch all diff 6 choices state611 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state611 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state611 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state611 (some (0, 2)) = [4, 12] by decide]
    decide
  rw [hactive]
  simp
def state612 : MaskPartial ℕ := ⟨[(some (0, 1), 14), (some (0, 0), 19), (some (0, 4), 1), (none, 0)], 17051778, 1591392⟩
theorem tree612 : encodedSearch all diff 6 choices state612 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state612 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state612 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state612 (some (0, 2)) = [] by decide]
    decide
  rw [hactive]
  simp
end E34C.Mixed25

namespace E34C.Mixed25
def state613 : MaskPartial ℕ := ⟨[(some (0, 1), 15), (some (0, 0), 19), (some (0, 4), 1), (none, 0)], 17057922, 2655312⟩
theorem tree613 : encodedSearch all diff 6 choices state613 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state613 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state613 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state613 (some (0, 2)) = [] by decide]
    decide
  rw [hactive]
  simp
def state615 : MaskPartial ℕ := ⟨[(some (0, 1), 17), (some (0, 0), 19), (some (0, 4), 1), (none, 0)], 17105538, 9044292⟩
theorem tree615 : encodedSearch all diff 6 choices state615 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state615 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state615 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state615 (some (0, 2)) = [] by decide]
    decide
  rw [hactive]
  simp
def state617 : MaskPartial ℕ := ⟨[(some (0, 1), 21), (some (0, 0), 19), (some (0, 4), 1), (none, 0)], 18088098, 11010132⟩
theorem tree617 : encodedSearch all diff 6 choices state617 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state617 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state617 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state617 (some (0, 2)) = [14] by decide]
    decide
  rw [hactive]
  simp
def state620 : MaskPartial ℕ := ⟨[(some (0, 1), 22), (some (0, 0), 19), (some (0, 4), 1), (none, 0)], 19136658, 4718664⟩
theorem tree620 : encodedSearch all diff 6 choices state620 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state620 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state620 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state620 (some (0, 2)) = [15, 23] by decide]
    decide
  rw [hactive]
  simp
def state623 : MaskPartial ℕ := ⟨[(some (0, 1), 23), (some (0, 0), 19), (some (0, 4), 1), (none, 0)], 21233802, 11010132⟩
theorem tree623 : encodedSearch all diff 6 choices state623 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state623 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state623 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state623 (some (0, 2)) = [16, 20] by decide]
    decide
  rw [hactive]
  simp
def state624 : MaskPartial ℕ := ⟨[(some (0, 0), 19), (some (0, 4), 1), (none, 0)], 17039490, 524352⟩
theorem tree624 : encodedSearch all diff 6 choices state624 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state624 (some (0, 1)) (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state624 (some (0, 1)) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [2, 3, 8, 9, 11, 14, 15, 17, 21, 22, 23] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state624 (some (0, 1)) = [2, 3, 4, 5, 6, 8, 9, 11, 14, 15, 16, 17, 21, 22, 23] by decide]
    have hc0 : ([2, 3, 4, 5] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state624 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [2, 3] := by decide
    have hc1 : ([6, 8, 9, 11] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state624 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [8, 9, 11] := by decide
    have hc2 : ([14, 15, 16, 17] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state624 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [14, 15, 17] := by decide
    have hc3 : ([21, 22, 23] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state624 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [21, 22, 23] := by decide
    change ([2, 3, 4, 5] ++ [6, 8, 9, 11] ++ [14, 15, 16, 17] ++ [21, 22, 23]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state624 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [2, 3, 8, 9, 11, 14, 15, 17, 21, 22, 23]
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change encodedSearch all diff 6 choices state597 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree597
  · change encodedSearch all diff 6 choices state599 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree599
  · change encodedSearch all diff 6 choices state607 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree607
  · change encodedSearch all diff 6 choices state608 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree608
  · change encodedSearch all diff 6 choices state611 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree611
  · change encodedSearch all diff 6 choices state612 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree612
  · change encodedSearch all diff 6 choices state613 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree613
  · change encodedSearch all diff 6 choices state615 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree615
  · change encodedSearch all diff 6 choices state617 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree617
  · change encodedSearch all diff 6 choices state620 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree620
  · change encodedSearch all diff 6 choices state623 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree623
def state627 : MaskPartial ℕ := ⟨[(some (1, 0), 18), (some (1, 4), 6), (some (0, 3), 21), (some (0, 2), 8), (some (0, 1), 2), (some (0, 0), 20), (some (0, 4), 1), (none, 0)], 17313858, 16240572⟩
theorem tree627 : encodedSearch all diff 6 choices state627 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state627 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state627 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state627 (some (1, 1)) = [] by decide]
    decide
  rw [hactive]
  simp
def state628 : MaskPartial ℕ := ⟨[(some (1, 4), 6), (some (0, 3), 21), (some (0, 2), 8), (some (0, 1), 2), (some (0, 0), 20), (some (0, 4), 1), (none, 0)], 17313858, 11980212⟩
theorem tree628 : encodedSearch all diff 6 choices state628 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state628 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state628 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [18] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state628 (some (1, 0)) = [5, 18] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 6 choices state627 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree627
end E34C.Mixed25

namespace E34C.Mixed25
def state631 : MaskPartial ℕ := ⟨[(some (0, 3), 21), (some (0, 2), 8), (some (0, 1), 2), (some (0, 0), 20), (some (0, 4), 1), (none, 0)], 17313858, 11927988⟩
theorem tree631 : encodedSearch all diff 6 choices state631 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state631 (some (1, 4)) (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state631 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [6] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state631 (some (1, 4)) = [6, 12, 24] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 6 choices state628 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree628
def state632 : MaskPartial ℕ := ⟨[(some (0, 2), 8), (some (0, 1), 2), (some (0, 0), 20), (some (0, 4), 1), (none, 0)], 17313858, 9830820⟩
theorem tree632 : encodedSearch all diff 6 choices state632 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state632 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state632 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [21] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state632 (some (0, 3)) = [21] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 6 choices state631 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree631
def state635 : MaskPartial ℕ := ⟨[(some (1, 0), 18), (some (1, 4), 6), (some (0, 3), 8), (some (0, 2), 21), (some (0, 1), 2), (some (0, 0), 20), (some (0, 4), 1), (none, 0)], 17313858, 16240572⟩
theorem tree635 : encodedSearch all diff 6 choices state635 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state635 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state635 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state635 (some (1, 1)) = [] by decide]
    decide
  rw [hactive]
  simp
def state636 : MaskPartial ℕ := ⟨[(some (1, 4), 6), (some (0, 3), 8), (some (0, 2), 21), (some (0, 1), 2), (some (0, 0), 20), (some (0, 4), 1), (none, 0)], 17313858, 11980212⟩
theorem tree636 : encodedSearch all diff 6 choices state636 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state636 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state636 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [18] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state636 (some (1, 0)) = [5, 18] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 6 choices state635 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree635
def state639 : MaskPartial ℕ := ⟨[(some (0, 3), 8), (some (0, 2), 21), (some (0, 1), 2), (some (0, 0), 20), (some (0, 4), 1), (none, 0)], 17313858, 11927988⟩
theorem tree639 : encodedSearch all diff 6 choices state639 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state639 (some (1, 4)) (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state639 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [6] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state639 (some (1, 4)) = [6, 12, 24] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 6 choices state636 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree636
def state640 : MaskPartial ℕ := ⟨[(some (0, 2), 21), (some (0, 1), 2), (some (0, 0), 20), (some (0, 4), 1), (none, 0)], 17301570, 11796660⟩
theorem tree640 : encodedSearch all diff 6 choices state640 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state640 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state640 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [8] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state640 (some (0, 3)) = [8] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 6 choices state639 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree639
def state641 : MaskPartial ℕ := ⟨[(some (0, 1), 2), (some (0, 0), 20), (some (0, 4), 1), (none, 0)], 17301570, 9699492⟩
theorem tree641 : encodedSearch all diff 6 choices state641 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state641 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state641 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [8, 21] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state641 (some (0, 2)) = [3, 8, 11, 21] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl
  · change encodedSearch all diff 6 choices state632 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree632
  · change encodedSearch all diff 6 choices state640 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree640
def state643 : MaskPartial ℕ := ⟨[(some (0, 1), 3), (some (0, 0), 20), (some (0, 4), 1), (none, 0)], 25690182, 5374248⟩
theorem tree643 : encodedSearch all diff 6 choices state643 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state643 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state643 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state643 (some (0, 2)) = [22] by decide]
    decide
  rw [hactive]
  simp
end E34C.Mixed25

namespace E34C.Mixed25
def state644 : MaskPartial ℕ := ⟨[(some (0, 1), 4), (some (0, 0), 20), (some (0, 4), 1), (none, 0)], 21495882, 3211824⟩
theorem tree644 : encodedSearch all diff 6 choices state644 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state644 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state644 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state644 (some (0, 2)) = [] by decide]
    decide
  rw [hactive]
  simp
def state647 : MaskPartial ℕ := ⟨[(some (0, 1), 7), (some (0, 0), 20), (some (0, 4), 1), (none, 0)], 17301570, 1323168⟩
theorem tree647 : encodedSearch all diff 6 choices state647 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state647 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state647 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state647 (some (0, 2)) = [21] by decide]
    decide
  rw [hactive]
  simp
def state648 : MaskPartial ℕ := ⟨[(some (0, 2), 14), (some (0, 1), 8), (some (0, 0), 20), (some (0, 4), 1), (none, 0)], 17563842, 1210656⟩
theorem tree648 : encodedSearch all diff 6 choices state648 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state648 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state648 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state648 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state649 : MaskPartial ℕ := ⟨[(some (0, 1), 8), (some (0, 0), 20), (some (0, 4), 1), (none, 0)], 17563842, 1192224⟩
theorem tree649 : encodedSearch all diff 6 choices state649 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state649 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state649 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [14] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state649 (some (0, 2)) = [14] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 6 choices state648 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree648
def state653 : MaskPartial ℕ := ⟨[(some (0, 1), 10), (some (0, 0), 20), (some (0, 4), 1), (none, 0)], 17367618, 1082400⟩
theorem tree653 : encodedSearch all diff 6 choices state653 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state653 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state653 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state653 (some (0, 2)) = [4, 11] by decide]
    decide
  rw [hactive]
  simp
def state656 : MaskPartial ℕ := ⟨[(some (0, 1), 11), (some (0, 0), 20), (some (0, 4), 1), (none, 0)], 17335362, 1133088⟩
theorem tree656 : encodedSearch all diff 6 choices state656 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state656 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state656 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state656 (some (0, 2)) = [5, 21] by decide]
    decide
  rw [hactive]
  simp
def state660 : MaskPartial ℕ := ⟨[(some (0, 1), 15), (some (0, 0), 20), (some (0, 4), 1), (none, 0)], 17320002, 1082400⟩
theorem tree660 : encodedSearch all diff 6 choices state660 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state660 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state660 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state660 (some (0, 2)) = [9, 21] by decide]
    decide
  rw [hactive]
  simp
def state664 : MaskPartial ℕ := ⟨[(some (0, 1), 18), (some (0, 0), 20), (some (0, 4), 1), (none, 0)], 17432898, 9699492⟩
theorem tree664 : encodedSearch all diff 6 choices state664 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state664 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state664 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state664 (some (0, 2)) = [12] by decide]
    decide
  rw [hactive]
  simp
end E34C.Mixed25

namespace E34C.Mixed25
def state666 : MaskPartial ℕ := ⟨[(some (0, 1), 22), (some (0, 0), 20), (some (0, 4), 1), (none, 0)], 19398738, 13631532⟩
theorem tree666 : encodedSearch all diff 6 choices state666 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state666 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state666 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state666 (some (0, 2)) = [16] by decide]
    decide
  rw [hactive]
  simp
def state667 : MaskPartial ℕ := ⟨[(some (0, 0), 20), (some (0, 4), 1), (none, 0)], 17301570, 1048608⟩
theorem tree667 : encodedSearch all diff 6 choices state667 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state667 (some (0, 1)) (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state667 (some (0, 1)) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [2, 3, 4, 7, 8, 10, 11, 15, 18, 22] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state667 (some (0, 1)) = [2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 22] by decide]
    have hc0 : ([2, 3, 4, 5] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state667 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [2, 3, 4] := by decide
    have hc1 : ([7, 8, 9, 10] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state667 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [7, 8, 10] := by decide
    have hc2 : ([11, 12, 15, 16] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state667 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [11, 15] := by decide
    have hc3 : ([17, 18, 22] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state667 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [18, 22] := by decide
    change ([2, 3, 4, 5] ++ [7, 8, 9, 10] ++ [11, 12, 15, 16] ++ [17, 18, 22]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state667 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [2, 3, 4, 7, 8, 10, 11, 15, 18, 22]
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change encodedSearch all diff 6 choices state641 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree641
  · change encodedSearch all diff 6 choices state643 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree643
  · change encodedSearch all diff 6 choices state644 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree644
  · change encodedSearch all diff 6 choices state647 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree647
  · change encodedSearch all diff 6 choices state649 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree649
  · change encodedSearch all diff 6 choices state653 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree653
  · change encodedSearch all diff 6 choices state656 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree656
  · change encodedSearch all diff 6 choices state660 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree660
  · change encodedSearch all diff 6 choices state664 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree664
  · change encodedSearch all diff 6 choices state666 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree666
def state671 : MaskPartial ℕ := ⟨[(some (0, 2), 22), (some (0, 1), 2), (some (0, 0), 21), (some (0, 4), 1), (none, 0)], 17825826, 15204444⟩
theorem tree671 : encodedSearch all diff 6 choices state671 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state671 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state671 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state671 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state672 : MaskPartial ℕ := ⟨[(some (0, 1), 2), (some (0, 0), 21), (some (0, 4), 1), (none, 0)], 17825826, 11010132⟩
theorem tree672 : encodedSearch all diff 6 choices state672 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state672 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state672 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [22] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state672 (some (0, 2)) = [3, 7, 16, 22] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 6 choices state671 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree671
def state673 : MaskPartial ℕ := ⟨[(some (0, 1), 3), (some (0, 0), 21), (some (0, 4), 1), (none, 0)], 26214438, 6553752⟩
theorem tree673 : encodedSearch all diff 6 choices state673 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state673 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state673 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state673 (some (0, 2)) = [] by decide]
    decide
  rw [hactive]
  simp
def state677 : MaskPartial ℕ := ⟨[(some (0, 1), 6), (some (0, 0), 21), (some (0, 4), 1), (none, 0)], 17825826, 2655312⟩
theorem tree677 : encodedSearch all diff 6 choices state677 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state677 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state677 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state677 (some (0, 2)) = [7, 22] by decide]
    decide
  rw [hactive]
  simp
def state678 : MaskPartial ℕ := ⟨[(some (0, 1), 7), (some (0, 0), 21), (some (0, 4), 1), (none, 0)], 18350178, 2377872⟩
theorem tree678 : encodedSearch all diff 6 choices state678 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state678 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state678 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state678 (some (0, 2)) = [] by decide]
    decide
  rw [hactive]
  simp
def state684 : MaskPartial ℕ := ⟨[(some (0, 1), 14), (some (0, 0), 21), (some (0, 4), 1), (none, 0)], 17838114, 2377872⟩
theorem tree684 : encodedSearch all diff 6 choices state684 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state684 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state684 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state684 (some (0, 2)) = [9] by decide]
    decide
  rw [hactive]
  simp
end E34C.Mixed25

namespace E34C.Mixed25
def state687 : MaskPartial ℕ := ⟨[(some (0, 1), 15), (some (0, 0), 21), (some (0, 4), 1), (none, 0)], 17844258, 2655312⟩
theorem tree687 : encodedSearch all diff 6 choices state687 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state687 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state687 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state687 (some (0, 2)) = [10, 16] by decide]
    decide
  rw [hactive]
  simp
def state690 : MaskPartial ℕ := ⟨[(some (0, 1), 17), (some (0, 0), 21), (some (0, 4), 1), (none, 0)], 17891874, 2228496⟩
theorem tree690 : encodedSearch all diff 6 choices state690 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state690 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state690 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state690 (some (0, 2)) = [12, 22] by decide]
    decide
  rw [hactive]
  simp
def state693 : MaskPartial ℕ := ⟨[(some (0, 1), 19), (some (0, 0), 21), (some (0, 4), 1), (none, 0)], 18088098, 11010132⟩
theorem tree693 : encodedSearch all diff 6 choices state693 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state693 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state693 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state693 (some (0, 2)) = [14] by decide]
    decide
  rw [hactive]
  simp
def state695 : MaskPartial ℕ := ⟨[(some (0, 1), 23), (some (0, 0), 21), (some (0, 4), 1), (none, 0)], 22020138, 10485780⟩
theorem tree695 : encodedSearch all diff 6 choices state695 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state695 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state695 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state695 (some (0, 2)) = [18] by decide]
    decide
  rw [hactive]
  simp
def state696 : MaskPartial ℕ := ⟨[(some (0, 0), 21), (some (0, 4), 1), (none, 0)], 17825826, 2097168⟩
theorem tree696 : encodedSearch all diff 6 choices state696 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state696 (some (0, 1)) (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state696 (some (0, 1)) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [2, 3, 6, 7, 14, 15, 17, 19, 23] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state696 (some (0, 1)) = [2, 3, 4, 6, 7, 8, 9, 10, 12, 14, 15, 17, 18, 19, 23] by decide]
    have hc0 : ([2, 3, 4, 6] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state696 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [2, 3, 6] := by decide
    have hc1 : ([7, 8, 9, 10] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state696 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [7] := by decide
    have hc2 : ([12, 14, 15, 17] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state696 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [14, 15, 17] := by decide
    have hc3 : ([18, 19, 23] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state696 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [19, 23] := by decide
    change ([2, 3, 4, 6] ++ [7, 8, 9, 10] ++ [12, 14, 15, 17] ++ [18, 19, 23]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state696 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [2, 3, 6, 7, 14, 15, 17, 19, 23]
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change encodedSearch all diff 6 choices state672 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree672
  · change encodedSearch all diff 6 choices state673 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree673
  · change encodedSearch all diff 6 choices state677 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree677
  · change encodedSearch all diff 6 choices state678 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree678
  · change encodedSearch all diff 6 choices state684 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree684
  · change encodedSearch all diff 6 choices state687 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree687
  · change encodedSearch all diff 6 choices state690 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree690
  · change encodedSearch all diff 6 choices state693 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree693
  · change encodedSearch all diff 6 choices state695 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree695
def state701 : MaskPartial ℕ := ⟨[(some (0, 2), 23), (some (0, 1), 2), (some (0, 0), 22), (some (0, 4), 1), (none, 0)], 18874386, 13631532⟩
theorem tree701 : encodedSearch all diff 6 choices state701 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state701 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state701 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state701 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state702 : MaskPartial ℕ := ⟨[(some (0, 1), 2), (some (0, 0), 22), (some (0, 4), 1), (none, 0)], 18874386, 13631532⟩
theorem tree702 : encodedSearch all diff 6 choices state702 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state702 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state702 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [23] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state702 (some (0, 2)) = [3, 6, 12, 18, 23] by decide]
    have hc0 : ([3, 6, 12, 18] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state702 (some (0, 2)) a) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([23] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state702 (some (0, 2)) a) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [23] := by decide
    change ([3, 6, 12, 18] ++ [23]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state702 (some (0, 2)) a) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [23]
    simp only [List.filter_append, hc0, hc1]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 6 choices state701 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree701
def state703 : MaskPartial ℕ := ⟨[(some (0, 1), 3), (some (0, 0), 22), (some (0, 4), 1), (none, 0)], 27262998, 4718664⟩
theorem tree703 : encodedSearch all diff 6 choices state703 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state703 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state703 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state703 (some (0, 2)) = [] by decide]
    decide
  rw [hactive]
  simp
end E34C.Mixed25

namespace E34C.Mixed25
def state708 : MaskPartial ℕ := ⟨[(some (0, 1), 5), (some (0, 0), 22), (some (0, 4), 1), (none, 0)], 18874386, 5374248⟩
theorem tree708 : encodedSearch all diff 6 choices state708 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state708 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state708 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state708 (some (0, 2)) = [6, 9, 18, 23] by decide]
    decide
  rw [hactive]
  simp
def state709 : MaskPartial ℕ := ⟨[(some (0, 1), 6), (some (0, 0), 22), (some (0, 4), 1), (none, 0)], 19922994, 4784712⟩
theorem tree709 : encodedSearch all diff 6 choices state709 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state709 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state709 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state709 (some (0, 2)) = [] by decide]
    decide
  rw [hactive]
  simp
def state712 : MaskPartial ℕ := ⟨[(some (0, 1), 8), (some (0, 0), 22), (some (0, 4), 1), (none, 0)], 19136658, 4344072⟩
theorem tree712 : encodedSearch all diff 6 choices state712 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state712 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state712 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state712 (some (0, 2)) = [15] by decide]
    decide
  rw [hactive]
  simp
def state713 : MaskPartial ℕ := ⟨[(some (0, 1), 9), (some (0, 0), 22), (some (0, 4), 1), (none, 0)], 19005714, 4272648⟩
theorem tree713 : encodedSearch all diff 6 choices state713 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state713 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state713 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state713 (some (0, 2)) = [] by decide]
    decide
  rw [hactive]
  simp
def state717 : MaskPartial ℕ := ⟨[(some (0, 1), 11), (some (0, 0), 22), (some (0, 4), 1), (none, 0)], 18908178, 4212744⟩
theorem tree717 : encodedSearch all diff 6 choices state717 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state717 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state717 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state717 (some (0, 2)) = [7, 12] by decide]
    decide
  rw [hactive]
  simp
def state720 : MaskPartial ℕ := ⟨[(some (0, 1), 12), (some (0, 0), 22), (some (0, 4), 1), (none, 0)], 18892818, 4240392⟩
theorem tree720 : encodedSearch all diff 6 choices state720 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state720 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state720 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state720 (some (0, 2)) = [8, 23] by decide]
    decide
  rw [hactive]
  simp
def state723 : MaskPartial ℕ := ⟨[(some (0, 1), 14), (some (0, 0), 22), (some (0, 4), 1), (none, 0)], 18886674, 4344072⟩
theorem tree723 : encodedSearch all diff 6 choices state723 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state723 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state723 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state723 (some (0, 2)) = [10, 18] by decide]
    decide
  rw [hactive]
  simp
def state728 : MaskPartial ℕ := ⟨[(some (0, 1), 17), (some (0, 0), 22), (some (0, 4), 1), (none, 0)], 18940434, 5374248⟩
theorem tree728 : encodedSearch all diff 6 choices state728 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state728 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state728 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state728 (some (0, 2)) = [13, 18] by decide]
    decide
  rw [hactive]
  simp
end E34C.Mixed25
