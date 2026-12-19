import Mixed6x2x2Base

namespace E34C.Mixed6x2x2
def state0 : MaskPartial ℕ := ⟨[(some (0, 2), 7), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 2097194, 13631700⟩
theorem tree0 : encodedSearch all diff 6 choices state0 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state0 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state0 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state0 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state3 : MaskPartial ℕ := ⟨[(some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 2097194, 5242964⟩
theorem tree3 : encodedSearch all diff 6 choices state3 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state3 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state3 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [7] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state3 (some (0, 2)) = [7, 9, 23] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 6 choices state0 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree0
def state4 : MaskPartial ℕ := ⟨[(some (0, 2), 11), (some (0, 1), 8), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 131594, 855300⟩
theorem tree4 : encodedSearch all diff 6 choices state4 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state4 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state4 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state4 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state5 : MaskPartial ℕ := ⟨[(some (0, 1), 8), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 131594, 328964⟩
theorem tree5 : encodedSearch all diff 6 choices state5 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state5 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state5 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [11] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state5 (some (0, 2)) = [11] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 6 choices state4 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree4
def state6 : MaskPartial ℕ := ⟨[(some (0, 2), 10), (some (0, 1), 9), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 65802, 921092⟩
theorem tree6 : encodedSearch all diff 6 choices state6 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state6 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state6 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state6 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state7 : MaskPartial ℕ := ⟨[(some (0, 1), 9), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 65802, 657924⟩
theorem tree7 : encodedSearch all diff 6 choices state7 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state7 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state7 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [10] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state7 (some (0, 2)) = [10] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 6 choices state6 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree6
def state9 : MaskPartial ℕ := ⟨[(some (0, 2), 9), (some (0, 1), 10), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 526346, 460548⟩
theorem tree9 : encodedSearch all diff 6 choices state9 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state9 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state9 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state9 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state10 : MaskPartial ℕ := ⟨[(some (0, 2), 17), (some (0, 1), 10), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 526346, 460548⟩
theorem tree10 : encodedSearch all diff 6 choices state10 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state10 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state10 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state10 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
end E34C.Mixed6x2x2

namespace E34C.Mixed6x2x2
def state11 : MaskPartial ℕ := ⟨[(some (0, 1), 10), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 526346, 328964⟩
theorem tree11 : encodedSearch all diff 6 choices state11 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state11 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state11 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [9, 17] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state11 (some (0, 2)) = [4, 9, 17] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl
  · change encodedSearch all diff 6 choices state9 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree9
  · change encodedSearch all diff 6 choices state10 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree10
def state12 : MaskPartial ℕ := ⟨[(some (0, 2), 8), (some (0, 1), 11), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 263178, 723716⟩
theorem tree12 : encodedSearch all diff 6 choices state12 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state12 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state12 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state12 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state13 : MaskPartial ℕ := ⟨[(some (0, 1), 11), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 263178, 657924⟩
theorem tree13 : encodedSearch all diff 6 choices state13 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state13 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state13 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [8] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state13 (some (0, 2)) = [8] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 6 choices state12 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree12
def state14 : MaskPartial ℕ := ⟨[(some (0, 2), 15), (some (0, 1), 12), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 8202, 53252⟩
theorem tree14 : encodedSearch all diff 6 choices state14 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state14 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state14 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state14 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state15 : MaskPartial ℕ := ⟨[(some (0, 1), 12), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 8202, 20484⟩
theorem tree15 : encodedSearch all diff 6 choices state15 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state15 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state15 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [15] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state15 (some (0, 2)) = [15] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 6 choices state14 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree14
def state16 : MaskPartial ℕ := ⟨[(some (0, 0), 2), (some (0, 4), 1), (none, 0)], 10, 4⟩
theorem tree16 : encodedSearch all diff 6 choices state16 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state16 (some (0, 1)) (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state16 (some (0, 1)) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [4, 8, 9, 10, 11, 12] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state16 (some (0, 1)) = [4, 8, 9, 10, 11, 12] by decide]
    have hc0 : ([4, 8, 9, 10] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state16 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [4, 8, 9, 10] := by decide
    have hc1 : ([11, 12] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state16 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [11, 12] := by decide
    change ([4, 8, 9, 10] ++ [11, 12]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state16 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [4, 8, 9, 10, 11, 12]
    simp only [List.filter_append, hc0, hc1]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · change encodedSearch all diff 6 choices state3 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree3
  · change encodedSearch all diff 6 choices state5 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree5
  · change encodedSearch all diff 6 choices state7 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree7
  · change encodedSearch all diff 6 choices state11 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree11
  · change encodedSearch all diff 6 choices state13 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree13
  · change encodedSearch all diff 6 choices state15 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree15
def state17 : MaskPartial ℕ := ⟨[(some (0, 2), 7), (some (0, 1), 2), (some (0, 0), 4), (some (0, 4), 1), (none, 0)], 2097194, 13631700⟩
theorem tree17 : encodedSearch all diff 6 choices state17 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state17 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state17 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state17 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state20 : MaskPartial ℕ := ⟨[(some (0, 1), 2), (some (0, 0), 4), (some (0, 4), 1), (none, 0)], 2097194, 5242964⟩
theorem tree20 : encodedSearch all diff 6 choices state20 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state20 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state20 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [7] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state20 (some (0, 2)) = [7, 9, 23] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 6 choices state17 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree17
end E34C.Mixed6x2x2

namespace E34C.Mixed6x2x2
def state21 : MaskPartial ℕ := ⟨[(some (0, 2), 3), (some (0, 1), 6), (some (0, 0), 4), (some (0, 4), 1), (none, 0)], 10485922, 5242972⟩
theorem tree21 : encodedSearch all diff 6 choices state21 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state21 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state21 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state21 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state22 : MaskPartial ℕ := ⟨[(some (0, 2), 9), (some (0, 1), 6), (some (0, 0), 4), (some (0, 4), 1), (none, 0)], 10485922, 5440340⟩
theorem tree22 : encodedSearch all diff 6 choices state22 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state22 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state22 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state22 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state23 : MaskPartial ℕ := ⟨[(some (0, 2), 11), (some (0, 1), 6), (some (0, 0), 4), (some (0, 4), 1), (none, 0)], 10485922, 6032468⟩
theorem tree23 : encodedSearch all diff 6 choices state23 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state23 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state23 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state23 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state24 : MaskPartial ℕ := ⟨[(some (0, 1), 6), (some (0, 0), 4), (some (0, 4), 1), (none, 0)], 10485922, 5242964⟩
theorem tree24 : encodedSearch all diff 6 choices state24 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state24 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state24 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [3, 9, 11] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state24 (some (0, 2)) = [3, 9, 11] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · change encodedSearch all diff 6 choices state21 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree21
  · change encodedSearch all diff 6 choices state22 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree22
  · change encodedSearch all diff 6 choices state23 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree23
def state25 : MaskPartial ℕ := ⟨[(some (0, 2), 13), (some (0, 1), 8), (some (0, 0), 4), (some (0, 4), 1), (none, 0)], 2228770, 1126672⟩
theorem tree25 : encodedSearch all diff 6 choices state25 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state25 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state25 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state25 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state26 : MaskPartial ℕ := ⟨[(some (0, 1), 8), (some (0, 0), 4), (some (0, 4), 1), (none, 0)], 2228770, 1114384⟩
theorem tree26 : encodedSearch all diff 6 choices state26 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state26 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state26 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [13] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state26 (some (0, 2)) = [13] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 6 choices state25 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree25
def state29 : MaskPartial ℕ := ⟨[(some (0, 2), 15), (some (0, 1), 10), (some (0, 0), 4), (some (0, 4), 1), (none, 0)], 2623522, 5555280⟩
theorem tree29 : encodedSearch all diff 6 choices state29 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state29 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state29 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state29 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state32 : MaskPartial ℕ := ⟨[(some (0, 1), 10), (some (0, 0), 4), (some (0, 4), 1), (none, 0)], 2623522, 5506128⟩
theorem tree32 : encodedSearch all diff 6 choices state32 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state32 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state32 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [15] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state32 (some (0, 2)) = [7, 9, 15, 17, 23] by decide]
    have hc0 : ([7, 9, 15, 17] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state32 (some (0, 2)) a) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [15] := by decide
    have hc1 : ([23] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state32 (some (0, 2)) a) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([7, 9, 15, 17] ++ [23]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state32 (some (0, 2)) a) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [15]
    simp only [List.filter_append, hc0, hc1]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 6 choices state29 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree29
end E34C.Mixed6x2x2

namespace E34C.Mixed6x2x2
def state33 : MaskPartial ℕ := ⟨[(some (0, 2), 9), (some (0, 1), 12), (some (0, 0), 4), (some (0, 4), 1), (none, 0)], 2105378, 1250064⟩
theorem tree33 : encodedSearch all diff 6 choices state33 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state33 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state33 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state33 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state35 : MaskPartial ℕ := ⟨[(some (0, 2), 17), (some (0, 1), 12), (some (0, 0), 4), (some (0, 4), 1), (none, 0)], 2105378, 1250064⟩
theorem tree35 : encodedSearch all diff 6 choices state35 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state35 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state35 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state35 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state36 : MaskPartial ℕ := ⟨[(some (0, 1), 12), (some (0, 0), 4), (some (0, 4), 1), (none, 0)], 2105378, 1118480⟩
theorem tree36 : encodedSearch all diff 6 choices state36 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state36 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state36 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [9, 17] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state36 (some (0, 2)) = [9, 10, 17] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl
  · change encodedSearch all diff 6 choices state33 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree33
  · change encodedSearch all diff 6 choices state35 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree35
def state37 : MaskPartial ℕ := ⟨[(some (0, 2), 16), (some (0, 1), 13), (some (0, 0), 4), (some (0, 4), 1), (none, 0)], 2101282, 1254160⟩
theorem tree37 : encodedSearch all diff 6 choices state37 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state37 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state37 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state37 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state38 : MaskPartial ℕ := ⟨[(some (0, 1), 13), (some (0, 0), 4), (some (0, 4), 1), (none, 0)], 2101282, 1188368⟩
theorem tree38 : encodedSearch all diff 6 choices state38 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state38 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state38 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [16] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state38 (some (0, 2)) = [16] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 6 choices state37 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree37
def state39 : MaskPartial ℕ := ⟨[(some (0, 2), 13), (some (0, 1), 16), (some (0, 0), 4), (some (0, 4), 1), (none, 0)], 2228770, 1126672⟩
theorem tree39 : encodedSearch all diff 6 choices state39 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state39 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state39 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state39 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state40 : MaskPartial ℕ := ⟨[(some (0, 1), 16), (some (0, 0), 4), (some (0, 4), 1), (none, 0)], 2228770, 1118480⟩
theorem tree40 : encodedSearch all diff 6 choices state40 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state40 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state40 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [13] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state40 (some (0, 2)) = [13] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 6 choices state39 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree39
def state41 : MaskPartial ℕ := ⟨[(some (0, 2), 12), (some (0, 1), 17), (some (0, 0), 4), (some (0, 4), 1), (none, 0)], 2162978, 1192464⟩
theorem tree41 : encodedSearch all diff 6 choices state41 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state41 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state41 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state41 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
end E34C.Mixed6x2x2

namespace E34C.Mixed6x2x2
def state42 : MaskPartial ℕ := ⟨[(some (0, 1), 17), (some (0, 0), 4), (some (0, 4), 1), (none, 0)], 2162978, 1188368⟩
theorem tree42 : encodedSearch all diff 6 choices state42 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state42 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state42 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [12] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state42 (some (0, 2)) = [12] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 6 choices state41 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree41
def state43 : MaskPartial ℕ := ⟨[(some (0, 2), 2), (some (0, 1), 20), (some (0, 0), 4), (some (0, 4), 1), (none, 0)], 6291554, 1114396⟩
theorem tree43 : encodedSearch all diff 6 choices state43 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state43 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state43 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state43 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state45 : MaskPartial ℕ := ⟨[(some (0, 2), 9), (some (0, 1), 20), (some (0, 0), 4), (some (0, 4), 1), (none, 0)], 2105378, 1245968⟩
theorem tree45 : encodedSearch all diff 6 choices state45 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state45 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state45 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state45 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state47 : MaskPartial ℕ := ⟨[(some (0, 2), 13), (some (0, 1), 20), (some (0, 0), 4), (some (0, 4), 1), (none, 0)], 2228770, 1126672⟩
theorem tree47 : encodedSearch all diff 6 choices state47 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state47 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state47 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state47 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state48 : MaskPartial ℕ := ⟨[(some (0, 2), 17), (some (0, 1), 20), (some (0, 0), 4), (some (0, 4), 1), (none, 0)], 2105378, 1245968⟩
theorem tree48 : encodedSearch all diff 6 choices state48 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state48 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state48 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state48 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state49 : MaskPartial ℕ := ⟨[(some (0, 1), 20), (some (0, 0), 4), (some (0, 4), 1), (none, 0)], 2097186, 1114384⟩
theorem tree49 : encodedSearch all diff 6 choices state49 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state49 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state49 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [2, 9, 13, 17] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state49 (some (0, 2)) = [2, 6, 9, 10, 13, 17] by decide]
    have hc0 : ([2, 6, 9, 10] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state49 (some (0, 2)) a) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [2, 9] := by decide
    have hc1 : ([13, 17] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state49 (some (0, 2)) a) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [13, 17] := by decide
    change ([2, 6, 9, 10] ++ [13, 17]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state49 (some (0, 2)) a) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [2, 9, 13, 17]
    simp only [List.filter_append, hc0, hc1]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · change encodedSearch all diff 6 choices state43 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree43
  · change encodedSearch all diff 6 choices state45 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree45
  · change encodedSearch all diff 6 choices state47 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree47
  · change encodedSearch all diff 6 choices state48 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree48
def state50 : MaskPartial ℕ := ⟨[(some (0, 0), 4), (some (0, 4), 1), (none, 0)], 2097186, 1048592⟩
theorem tree50 : encodedSearch all diff 6 choices state50 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state50 (some (0, 1)) (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state50 (some (0, 1)) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [2, 6, 8, 10, 12, 13, 16, 17, 20] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state50 (some (0, 1)) = [2, 6, 8, 10, 12, 13, 16, 17, 20] by decide]
    have hc0 : ([2, 6, 8, 10] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state50 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [2, 6, 8, 10] := by decide
    have hc1 : ([12, 13, 16, 17] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state50 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [12, 13, 16, 17] := by decide
    have hc2 : ([20] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state50 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [20] := by decide
    change ([2, 6, 8, 10] ++ [12, 13, 16, 17] ++ [20]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state50 (some (0, 1)) a) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [2, 6, 8, 10, 12, 13, 16, 17, 20]
    simp only [List.filter_append, hc0, hc1, hc2]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change encodedSearch all diff 6 choices state20 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree20
  · change encodedSearch all diff 6 choices state24 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree24
  · change encodedSearch all diff 6 choices state26 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree26
  · change encodedSearch all diff 6 choices state32 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree32
  · change encodedSearch all diff 6 choices state36 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree36
  · change encodedSearch all diff 6 choices state38 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree38
  · change encodedSearch all diff 6 choices state40 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree40
  · change encodedSearch all diff 6 choices state42 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree42
  · change encodedSearch all diff 6 choices state49 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree49
def state51 : MaskPartial ℕ := ⟨[(some (0, 2), 11), (some (0, 1), 2), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 131594, 855300⟩
theorem tree51 : encodedSearch all diff 6 choices state51 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state51 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state51 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state51 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
end E34C.Mixed6x2x2

namespace E34C.Mixed6x2x2
def state52 : MaskPartial ℕ := ⟨[(some (0, 1), 2), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 131594, 328964⟩
theorem tree52 : encodedSearch all diff 6 choices state52 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state52 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state52 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [11] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state52 (some (0, 2)) = [11] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 6 choices state51 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree51
def state53 : MaskPartial ℕ := ⟨[(some (0, 2), 13), (some (0, 1), 4), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 2228770, 1126672⟩
theorem tree53 : encodedSearch all diff 6 choices state53 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state53 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state53 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state53 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state54 : MaskPartial ℕ := ⟨[(some (0, 1), 4), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 2228770, 1114384⟩
theorem tree54 : encodedSearch all diff 6 choices state54 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state54 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state54 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [13] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state54 (some (0, 2)) = [13] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 6 choices state53 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree53
def state55 : MaskPartial ℕ := ⟨[(some (0, 2), 3), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 657922, 328972⟩
theorem tree55 : encodedSearch all diff 6 choices state55 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state55 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state55 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state55 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state56 : MaskPartial ℕ := ⟨[(some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 657922, 328964⟩
theorem tree56 : encodedSearch all diff 6 choices state56 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state56 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state56 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [3] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state56 (some (0, 2)) = [3] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 6 choices state55 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree55
def state57 : MaskPartial ℕ := ⟨[(some (0, 2), 2), (some (0, 1), 16), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 394754, 65804⟩
theorem tree57 : encodedSearch all diff 6 choices state57 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state57 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state57 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state57 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state58 : MaskPartial ℕ := ⟨[(some (0, 1), 16), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 131586, 65792⟩
theorem tree58 : encodedSearch all diff 6 choices state58 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state58 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state58 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [2] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state58 (some (0, 2)) = [2] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 6 choices state57 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree57
def state59 : MaskPartial ℕ := ⟨[(some (0, 0), 8), (some (0, 4), 1), (none, 0)], 131586, 65792⟩
theorem tree59 : encodedSearch all diff 6 choices state59 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state59 (some (0, 1)) (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state59 (some (0, 1)) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [2, 4, 10, 16] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state59 (some (0, 1)) = [2, 4, 10, 16] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · change encodedSearch all diff 6 choices state52 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree52
  · change encodedSearch all diff 6 choices state54 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree54
  · change encodedSearch all diff 6 choices state56 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree56
  · change encodedSearch all diff 6 choices state58 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree58
end E34C.Mixed6x2x2

namespace E34C.Mixed6x2x2
def state60 : MaskPartial ℕ := ⟨[(some (0, 2), 10), (some (0, 1), 2), (some (0, 0), 9), (some (0, 4), 1), (none, 0)], 65802, 921092⟩
theorem tree60 : encodedSearch all diff 6 choices state60 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state60 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state60 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state60 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state61 : MaskPartial ℕ := ⟨[(some (0, 1), 2), (some (0, 0), 9), (some (0, 4), 1), (none, 0)], 65802, 657924⟩
theorem tree61 : encodedSearch all diff 6 choices state61 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state61 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state61 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [10] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state61 (some (0, 2)) = [10] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 6 choices state60 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree60
def state62 : MaskPartial ℕ := ⟨[(some (0, 2), 2), (some (0, 1), 10), (some (0, 0), 9), (some (0, 4), 1), (none, 0)], 592130, 394764⟩
theorem tree62 : encodedSearch all diff 6 choices state62 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state62 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state62 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state62 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state63 : MaskPartial ℕ := ⟨[(some (0, 1), 10), (some (0, 0), 9), (some (0, 4), 1), (none, 0)], 592130, 394760⟩
theorem tree63 : encodedSearch all diff 6 choices state63 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state63 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state63 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [2] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state63 (some (0, 2)) = [2] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 6 choices state62 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree62
def state64 : MaskPartial ℕ := ⟨[(some (0, 0), 9), (some (0, 4), 1), (none, 0)], 65794, 131584⟩
theorem tree64 : encodedSearch all diff 6 choices state64 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state64 (some (0, 1)) (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state64 (some (0, 1)) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [2, 10] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state64 (some (0, 1)) = [2, 10] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl
  · change encodedSearch all diff 6 choices state61 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree61
  · change encodedSearch all diff 6 choices state63 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree63
def state65 : MaskPartial ℕ := ⟨[(some (0, 4), 1), (none, 0)], 2, 0⟩
theorem tree65 : encodedSearch all diff 6 choices state65 [some (0, 0), some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state65 (some (0, 0)) (some (0, 1)) [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state65 (some (0, 0)) [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [2, 4, 8, 9] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state65 (some (0, 0)) = [2, 4, 8, 9] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · change encodedSearch all diff 6 choices state16 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree16
  · change encodedSearch all diff 6 choices state50 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree50
  · change encodedSearch all diff 6 choices state59 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree59
  · change encodedSearch all diff 6 choices state64 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree64
def state68 : MaskPartial ℕ := ⟨[(some (0, 1), 2), (some (0, 0), 1), (some (0, 4), 4), (none, 0)], 7340144, 14⟩
theorem tree68 : encodedSearch all diff 6 choices state68 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state68 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state68 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state68 (some (0, 2)) = [7, 23] by decide]
    decide
  rw [hactive]
  simp
def state70 : MaskPartial ℕ := ⟨[(some (0, 1), 6), (some (0, 0), 1), (some (0, 4), 4), (none, 0)], 3145780, 12583106⟩
theorem tree70 : encodedSearch all diff 6 choices state70 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state70 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state70 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state70 (some (0, 2)) = [3] by decide]
    decide
  rw [hactive]
  simp
end E34C.Mixed6x2x2

namespace E34C.Mixed6x2x2
def state71 : MaskPartial ℕ := ⟨[(some (0, 2), 12), (some (0, 1), 8), (some (0, 0), 1), (some (0, 4), 4), (none, 0)], 3153968, 201474⟩
theorem tree71 : encodedSearch all diff 6 choices state71 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state71 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state71 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state71 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state72 : MaskPartial ℕ := ⟨[(some (0, 2), 13), (some (0, 1), 8), (some (0, 0), 1), (some (0, 4), 4), (none, 0)], 3149872, 205570⟩
theorem tree72 : encodedSearch all diff 6 choices state72 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state72 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state72 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state72 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state73 : MaskPartial ℕ := ⟨[(some (0, 1), 8), (some (0, 0), 1), (some (0, 4), 4), (none, 0)], 3145776, 197378⟩
theorem tree73 : encodedSearch all diff 6 choices state73 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state73 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state73 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [12, 13] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state73 (some (0, 2)) = [12, 13] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl
  · change encodedSearch all diff 6 choices state71 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree71
  · change encodedSearch all diff 6 choices state72 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree72
def state75 : MaskPartial ℕ := ⟨[(some (0, 2), 12), (some (0, 1), 9), (some (0, 0), 1), (some (0, 4), 4), (none, 0)], 3153968, 201474⟩
theorem tree75 : encodedSearch all diff 6 choices state75 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state75 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state75 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state75 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state76 : MaskPartial ℕ := ⟨[(some (0, 2), 13), (some (0, 1), 9), (some (0, 0), 1), (some (0, 4), 4), (none, 0)], 3149872, 205570⟩
theorem tree76 : encodedSearch all diff 6 choices state76 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state76 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state76 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state76 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state77 : MaskPartial ℕ := ⟨[(some (0, 1), 9), (some (0, 0), 1), (some (0, 4), 4), (none, 0)], 3145776, 197378⟩
theorem tree77 : encodedSearch all diff 6 choices state77 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state77 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state77 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [12, 13] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state77 (some (0, 2)) = [6, 12, 13] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl
  · change encodedSearch all diff 6 choices state75 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree75
  · change encodedSearch all diff 6 choices state76 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree76
def state79 : MaskPartial ℕ := ⟨[(some (0, 2), 17), (some (0, 1), 12), (some (0, 0), 1), (some (0, 4), 4), (none, 0)], 3211568, 143874⟩
theorem tree79 : encodedSearch all diff 6 choices state79 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state79 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state79 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state79 (some (0, 3)) = [] by decide]
    decide
  rw [hactive]
  simp
def state80 : MaskPartial ℕ := ⟨[(some (0, 1), 12), (some (0, 0), 1), (some (0, 4), 4), (none, 0)], 3211568, 12290⟩
theorem tree80 : encodedSearch all diff 6 choices state80 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 6 choices state80 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 6 choices state80 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [17] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 6 choices state80 (some (0, 2)) = [17] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 6 choices state79 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree79
end E34C.Mixed6x2x2
