import High4AutoTree20Bundle

namespace E34C.High4Auto
def state1695 : MaskPartial ℕ := ⟨[(some (1, 0), 5), (some (1, 4), 19), (some (0, 3), 27), (some (0, 2), 11), (some (0, 1), 2), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 38339082, 1829137844⟩
theorem tree1695 : encodedSearch all diff 19 choices state1695 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1695 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1695 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1695 (some (1, 1)) = [7, 15, 31] by decide]
    decide
  rw [hactive]
  simp
def state1699 : MaskPartial ℕ := ⟨[(some (1, 0), 6), (some (1, 4), 19), (some (0, 3), 27), (some (0, 2), 11), (some (0, 1), 2), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 36241930, 1829137876⟩
theorem tree1699 : encodedSearch all diff 19 choices state1699 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1699 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1699 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1699 (some (1, 1)) = [4, 12, 28] by decide]
    decide
  rw [hactive]
  simp
def state1703 : MaskPartial ℕ := ⟨[(some (1, 0), 7), (some (1, 4), 19), (some (0, 3), 27), (some (0, 2), 11), (some (0, 1), 2), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 35193354, 2634456548⟩
theorem tree1703 : encodedSearch all diff 19 choices state1703 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1703 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1703 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1703 (some (1, 1)) = [5, 13, 29] by decide]
    decide
  rw [hactive]
  simp
def state1711 : MaskPartial ℕ := ⟨[(some (1, 0), 20), (some (1, 4), 19), (some (0, 3), 27), (some (0, 2), 11), (some (0, 1), 2), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 34144906, 2641796356⟩
theorem tree1711 : encodedSearch all diff 19 choices state1711 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1711 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1711 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1711 (some (1, 1)) = [14, 22, 30] by decide]
    decide
  rw [hactive]
  simp
def state1715 : MaskPartial ℕ := ⟨[(some (1, 0), 21), (some (1, 4), 19), (some (0, 3), 27), (some (0, 2), 11), (some (0, 1), 2), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 34144842, 1840672004⟩
theorem tree1715 : encodedSearch all diff 19 choices state1715 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1715 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1715 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1715 (some (1, 1)) = [15, 23, 31] by decide]
    decide
  rw [hactive]
  simp
def state1719 : MaskPartial ℕ := ⟨[(some (1, 0), 22), (some (1, 4), 19), (some (0, 3), 27), (some (0, 2), 11), (some (0, 1), 2), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 34144810, 1842769156⟩
theorem tree1719 : encodedSearch all diff 19 choices state1719 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1719 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1719 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1719 (some (1, 1)) = [12, 20, 28] by decide]
    decide
  rw [hactive]
  simp
def state1723 : MaskPartial ℕ := ⟨[(some (1, 0), 23), (some (1, 4), 19), (some (0, 3), 27), (some (0, 2), 11), (some (0, 1), 2), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 34144794, 2649136388⟩
theorem tree1723 : encodedSearch all diff 19 choices state1723 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1723 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1723 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1723 (some (1, 1)) = [13, 21, 29] by decide]
    decide
  rw [hactive]
  simp
def state1728 : MaskPartial ℕ := ⟨[(some (1, 4), 19), (some (0, 3), 27), (some (0, 2), 11), (some (0, 1), 2), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 34144778, 218500356⟩
theorem tree1728 : encodedSearch all diff 19 choices state1728 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1728 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1728 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [4, 5, 6, 7, 20, 21, 22, 23] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1728 (some (1, 0)) = [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31] by decide]
    have hc0 : ([4, 5, 6, 7] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1728 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [4, 5, 6, 7] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1728 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([20, 21, 22, 23] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1728 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [20, 21, 22, 23] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1728 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([4, 5, 6, 7] ++ [12, 13, 14, 15] ++ [20, 21, 22, 23] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1728 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [4, 5, 6, 7, 20, 21, 22, 23]
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state1691 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1691
  · change encodedSearch all diff 19 choices state1695 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1695
  · change encodedSearch all diff 19 choices state1699 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1699
  · change encodedSearch all diff 19 choices state1703 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1703
  · change encodedSearch all diff 19 choices state1711 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1711
  · change encodedSearch all diff 19 choices state1715 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1715
  · change encodedSearch all diff 19 choices state1719 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1719
  · change encodedSearch all diff 19 choices state1723 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1723
end E34C.High4Auto

namespace E34C.High4Auto
def state1739 : MaskPartial ℕ := ⟨[(some (1, 0), 12), (some (1, 4), 25), (some (0, 3), 27), (some (0, 2), 11), (some (0, 1), 2), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 36241930, 2105965972⟩
theorem tree1739 : encodedSearch all diff 19 choices state1739 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1739 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1739 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1739 (some (1, 1)) = [6, 22] by decide]
    decide
  rw [hactive]
  simp
def state1742 : MaskPartial ℕ := ⟨[(some (1, 0), 13), (some (1, 4), 25), (some (0, 3), 27), (some (0, 2), 11), (some (0, 1), 2), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 35193354, 3175529828⟩
theorem tree1742 : encodedSearch all diff 19 choices state1742 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1742 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1742 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1742 (some (1, 1)) = [7, 23] by decide]
    decide
  rw [hactive]
  simp
def state1745 : MaskPartial ℕ := ⟨[(some (1, 0), 14), (some (1, 4), 25), (some (0, 3), 27), (some (0, 2), 11), (some (0, 1), 2), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 42533386, 3710311780⟩
theorem tree1745 : encodedSearch all diff 19 choices state1745 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1745 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1745 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1745 (some (1, 1)) = [4, 20] by decide]
    decide
  rw [hactive]
  simp
def state1748 : MaskPartial ℕ := ⟨[(some (1, 0), 15), (some (1, 4), 25), (some (0, 3), 27), (some (0, 2), 11), (some (0, 1), 2), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 38339082, 3977702804⟩
theorem tree1748 : encodedSearch all diff 19 choices state1748 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1748 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1748 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1748 (some (1, 1)) = [5, 21] by decide]
    decide
  rw [hactive]
  simp
def state1755 : MaskPartial ℕ := ⟨[(some (1, 0), 28), (some (1, 4), 25), (some (0, 3), 27), (some (0, 2), 11), (some (0, 1), 2), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 34144810, 2107014532⟩
theorem tree1755 : encodedSearch all diff 19 choices state1755 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1755 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1755 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1755 (some (1, 1)) = [6, 22] by decide]
    decide
  rw [hactive]
  simp
def state1758 : MaskPartial ℕ := ⟨[(some (1, 0), 29), (some (1, 4), 25), (some (0, 3), 27), (some (0, 2), 11), (some (0, 1), 2), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 34144794, 3177626948⟩
theorem tree1758 : encodedSearch all diff 19 choices state1758 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1758 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1758 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1758 (some (1, 1)) = [7, 23] by decide]
    decide
  rw [hactive]
  simp
def state1761 : MaskPartial ℕ := ⟨[(some (1, 0), 30), (some (1, 4), 25), (some (0, 3), 27), (some (0, 2), 11), (some (0, 1), 2), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 34144906, 3714506020⟩
theorem tree1761 : encodedSearch all diff 19 choices state1761 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1761 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1761 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1761 (some (1, 1)) = [4, 20] by decide]
    decide
  rw [hactive]
  simp
def state1764 : MaskPartial ℕ := ⟨[(some (1, 0), 31), (some (1, 4), 25), (some (0, 3), 27), (some (0, 2), 11), (some (0, 1), 2), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 34144842, 3986091284⟩
theorem tree1764 : encodedSearch all diff 19 choices state1764 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1764 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1764 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1764 (some (1, 1)) = [5, 21] by decide]
    decide
  rw [hactive]
  simp
end E34C.High4Auto

namespace E34C.High4Auto
def state1765 : MaskPartial ℕ := ⟨[(some (1, 4), 25), (some (0, 3), 27), (some (0, 2), 11), (some (0, 1), 2), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 34144778, 218500356⟩
theorem tree1765 : encodedSearch all diff 19 choices state1765 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1765 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1765 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [12, 13, 14, 15, 28, 29, 30, 31] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1765 (some (1, 0)) = [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31] by decide]
    have hc0 : ([4, 5, 6, 7] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1765 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1765 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [12, 13, 14, 15] := by decide
    have hc2 : ([20, 21, 22, 23] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1765 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1765 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [28, 29, 30, 31] := by decide
    change ([4, 5, 6, 7] ++ [12, 13, 14, 15] ++ [20, 21, 22, 23] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1765 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [12, 13, 14, 15, 28, 29, 30, 31]
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state1739 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1739
  · change encodedSearch all diff 19 choices state1742 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1742
  · change encodedSearch all diff 19 choices state1745 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1745
  · change encodedSearch all diff 19 choices state1748 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1748
  · change encodedSearch all diff 19 choices state1755 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1755
  · change encodedSearch all diff 19 choices state1758 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1758
  · change encodedSearch all diff 19 choices state1761 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1761
  · change encodedSearch all diff 19 choices state1764 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1764
def state1770 : MaskPartial ℕ := ⟨[(some (0, 3), 27), (some (0, 2), 11), (some (0, 1), 2), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 34144778, 218107140⟩
theorem tree1770 : encodedSearch all diff 19 choices state1770 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1770 (some (1, 4)) (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1770 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [16, 19, 25] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1770 (some (1, 4)) = [4, 5, 6, 7, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 25, 28, 29, 30, 31] by decide]
    have hc0 : ([4, 5, 6, 7] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1770 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1770 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([16, 19, 20, 21] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1770 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [16, 19] := by decide
    have hc3 : ([22, 23, 25, 28] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1770 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [25] := by decide
    have hc4 : ([29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1770 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([4, 5, 6, 7] ++ [12, 13, 14, 15] ++ [16, 19, 20, 21] ++ [22, 23, 25, 28] ++ [29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1770 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [16, 19, 25]
    simp only [List.filter_append, hc0, hc1, hc2, hc3, hc4]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state1687 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1687
  · change encodedSearch all diff 19 choices state1728 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1728
  · change encodedSearch all diff 19 choices state1765 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1765
def state1771 : MaskPartial ℕ := ⟨[(some (0, 2), 11), (some (0, 1), 2), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 33554954, 218107140⟩
theorem tree1771 : encodedSearch all diff 19 choices state1771 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1771 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1771 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [27] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1771 (some (0, 3)) = [4, 12, 27] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 19 choices state1770 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree1770
def state1780 : MaskPartial ℕ := ⟨[(some (0, 2), 12), (some (0, 1), 2), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 1107313178, 889206020⟩
theorem tree1780 : encodedSearch all diff 19 choices state1780 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1780 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1780 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1780 (some (0, 3)) = [7, 11, 13, 19, 23, 27, 28, 29] by decide]
    have hc0 : ([7, 11, 13, 19] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1780 (some (0, 3)) a) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([23, 27, 28, 29] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1780 (some (0, 3)) a) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([7, 11, 13, 19] ++ [23, 27, 28, 29]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1780 (some (0, 3)) a) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1]
    rfl
  rw [hactive]
  simp
def state1782 : MaskPartial ℕ := ⟨[(some (0, 2), 17), (some (0, 1), 2), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 34079242, 84083972⟩
theorem tree1782 : encodedSearch all diff 19 choices state1782 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1782 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1782 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1782 (some (0, 3)) = [4] by decide]
    decide
  rw [hactive]
  simp
def state1785 : MaskPartial ℕ := ⟨[(some (0, 2), 19), (some (0, 1), 2), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 167905802, 84673796⟩
theorem tree1785 : encodedSearch all diff 19 choices state1785 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1785 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1785 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1785 (some (0, 3)) = [4, 12] by decide]
    decide
  rw [hactive]
  simp
def state1803 : MaskPartial ℕ := ⟨[(some (1, 4), 16), (some (0, 3), 11), (some (0, 2), 27), (some (0, 1), 2), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 34144778, 218500356⟩
theorem tree1803 : encodedSearch all diff 19 choices state1803 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1803 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1803 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1803 (some (1, 0)) = [4, 5, 6, 7, 20, 21, 22, 23] by decide]
    have hc0 : ([4, 5, 6, 7] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1803 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([20, 21, 22, 23] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1803 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([4, 5, 6, 7] ++ [20, 21, 22, 23]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1803 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1]
    rfl
  rw [hactive]
  simp
def state1807 : MaskPartial ℕ := ⟨[(some (1, 0), 4), (some (1, 4), 19), (some (0, 3), 11), (some (0, 2), 27), (some (0, 1), 2), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 42533386, 2634456436⟩
theorem tree1807 : encodedSearch all diff 19 choices state1807 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1807 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1807 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1807 (some (1, 1)) = [6, 14, 30] by decide]
    decide
  rw [hactive]
  simp
end E34C.High4Auto

namespace E34C.High4Auto
def state1811 : MaskPartial ℕ := ⟨[(some (1, 0), 5), (some (1, 4), 19), (some (0, 3), 11), (some (0, 2), 27), (some (0, 1), 2), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 38339082, 1829137844⟩
theorem tree1811 : encodedSearch all diff 19 choices state1811 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1811 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1811 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1811 (some (1, 1)) = [7, 15, 31] by decide]
    decide
  rw [hactive]
  simp
def state1815 : MaskPartial ℕ := ⟨[(some (1, 0), 6), (some (1, 4), 19), (some (0, 3), 11), (some (0, 2), 27), (some (0, 1), 2), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 36241930, 1829137876⟩
theorem tree1815 : encodedSearch all diff 19 choices state1815 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1815 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1815 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1815 (some (1, 1)) = [4, 12, 28] by decide]
    decide
  rw [hactive]
  simp
def state1819 : MaskPartial ℕ := ⟨[(some (1, 0), 7), (some (1, 4), 19), (some (0, 3), 11), (some (0, 2), 27), (some (0, 1), 2), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 35193354, 2634456548⟩
theorem tree1819 : encodedSearch all diff 19 choices state1819 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1819 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1819 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1819 (some (1, 1)) = [5, 13, 29] by decide]
    decide
  rw [hactive]
  simp
def state1827 : MaskPartial ℕ := ⟨[(some (1, 0), 20), (some (1, 4), 19), (some (0, 3), 11), (some (0, 2), 27), (some (0, 1), 2), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 34144906, 2641796356⟩
theorem tree1827 : encodedSearch all diff 19 choices state1827 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1827 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1827 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1827 (some (1, 1)) = [14, 22, 30] by decide]
    decide
  rw [hactive]
  simp
def state1831 : MaskPartial ℕ := ⟨[(some (1, 0), 21), (some (1, 4), 19), (some (0, 3), 11), (some (0, 2), 27), (some (0, 1), 2), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 34144842, 1840672004⟩
theorem tree1831 : encodedSearch all diff 19 choices state1831 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1831 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1831 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1831 (some (1, 1)) = [15, 23, 31] by decide]
    decide
  rw [hactive]
  simp
def state1835 : MaskPartial ℕ := ⟨[(some (1, 0), 22), (some (1, 4), 19), (some (0, 3), 11), (some (0, 2), 27), (some (0, 1), 2), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 34144810, 1842769156⟩
theorem tree1835 : encodedSearch all diff 19 choices state1835 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1835 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1835 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1835 (some (1, 1)) = [12, 20, 28] by decide]
    decide
  rw [hactive]
  simp
def state1839 : MaskPartial ℕ := ⟨[(some (1, 0), 23), (some (1, 4), 19), (some (0, 3), 11), (some (0, 2), 27), (some (0, 1), 2), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 34144794, 2649136388⟩
theorem tree1839 : encodedSearch all diff 19 choices state1839 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1839 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1839 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1839 (some (1, 1)) = [13, 21, 29] by decide]
    decide
  rw [hactive]
  simp
def state1844 : MaskPartial ℕ := ⟨[(some (1, 4), 19), (some (0, 3), 11), (some (0, 2), 27), (some (0, 1), 2), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 34144778, 218500356⟩
theorem tree1844 : encodedSearch all diff 19 choices state1844 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1844 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1844 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [4, 5, 6, 7, 20, 21, 22, 23] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1844 (some (1, 0)) = [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31] by decide]
    have hc0 : ([4, 5, 6, 7] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1844 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [4, 5, 6, 7] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1844 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([20, 21, 22, 23] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1844 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [20, 21, 22, 23] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1844 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([4, 5, 6, 7] ++ [12, 13, 14, 15] ++ [20, 21, 22, 23] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state1844 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [4, 5, 6, 7, 20, 21, 22, 23]
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state1807 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1807
  · change encodedSearch all diff 19 choices state1811 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1811
  · change encodedSearch all diff 19 choices state1815 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1815
  · change encodedSearch all diff 19 choices state1819 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1819
  · change encodedSearch all diff 19 choices state1827 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1827
  · change encodedSearch all diff 19 choices state1831 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1831
  · change encodedSearch all diff 19 choices state1835 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1835
  · change encodedSearch all diff 19 choices state1839 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree1839
end E34C.High4Auto

namespace E34C.High4Auto
def state1855 : MaskPartial ℕ := ⟨[(some (1, 0), 12), (some (1, 4), 25), (some (0, 3), 11), (some (0, 2), 27), (some (0, 1), 2), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 36241930, 2105965972⟩
theorem tree1855 : encodedSearch all diff 19 choices state1855 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1855 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1855 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1855 (some (1, 1)) = [6, 22] by decide]
    decide
  rw [hactive]
  simp
def state1858 : MaskPartial ℕ := ⟨[(some (1, 0), 13), (some (1, 4), 25), (some (0, 3), 11), (some (0, 2), 27), (some (0, 1), 2), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 35193354, 3175529828⟩
theorem tree1858 : encodedSearch all diff 19 choices state1858 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1858 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1858 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1858 (some (1, 1)) = [7, 23] by decide]
    decide
  rw [hactive]
  simp
def state1861 : MaskPartial ℕ := ⟨[(some (1, 0), 14), (some (1, 4), 25), (some (0, 3), 11), (some (0, 2), 27), (some (0, 1), 2), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 42533386, 3710311780⟩
theorem tree1861 : encodedSearch all diff 19 choices state1861 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1861 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1861 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1861 (some (1, 1)) = [4, 20] by decide]
    decide
  rw [hactive]
  simp
def state1864 : MaskPartial ℕ := ⟨[(some (1, 0), 15), (some (1, 4), 25), (some (0, 3), 11), (some (0, 2), 27), (some (0, 1), 2), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 38339082, 3977702804⟩
theorem tree1864 : encodedSearch all diff 19 choices state1864 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1864 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1864 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1864 (some (1, 1)) = [5, 21] by decide]
    decide
  rw [hactive]
  simp
def state1871 : MaskPartial ℕ := ⟨[(some (1, 0), 28), (some (1, 4), 25), (some (0, 3), 11), (some (0, 2), 27), (some (0, 1), 2), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 34144810, 2107014532⟩
theorem tree1871 : encodedSearch all diff 19 choices state1871 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1871 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1871 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1871 (some (1, 1)) = [6, 22] by decide]
    decide
  rw [hactive]
  simp
def state1874 : MaskPartial ℕ := ⟨[(some (1, 0), 29), (some (1, 4), 25), (some (0, 3), 11), (some (0, 2), 27), (some (0, 1), 2), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 34144794, 3177626948⟩
theorem tree1874 : encodedSearch all diff 19 choices state1874 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1874 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1874 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1874 (some (1, 1)) = [7, 23] by decide]
    decide
  rw [hactive]
  simp
def state1877 : MaskPartial ℕ := ⟨[(some (1, 0), 30), (some (1, 4), 25), (some (0, 3), 11), (some (0, 2), 27), (some (0, 1), 2), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 34144906, 3714506020⟩
theorem tree1877 : encodedSearch all diff 19 choices state1877 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1877 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1877 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1877 (some (1, 1)) = [4, 20] by decide]
    decide
  rw [hactive]
  simp
def state1880 : MaskPartial ℕ := ⟨[(some (1, 0), 31), (some (1, 4), 25), (some (0, 3), 11), (some (0, 2), 27), (some (0, 1), 2), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 34144842, 3986091284⟩
theorem tree1880 : encodedSearch all diff 19 choices state1880 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state1880 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state1880 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state1880 (some (1, 1)) = [5, 21] by decide]
    decide
  rw [hactive]
  simp
end E34C.High4Auto
