import High4AutoTree35Bundle

namespace E34C.High4Auto
def state2326 : MaskPartial ℕ := ⟨[(some (1, 0), 15), (some (1, 4), 27), (some (0, 3), 3), (some (0, 2), 19), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 168888834, 3574519212⟩
theorem tree2326 : encodedSearch all diff 19 choices state2326 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2326 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2326 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2326 (some (1, 1)) = [12, 13, 29] by decide]
    decide
  rw [hactive]
  simp
def state2334 : MaskPartial ℕ := ⟨[(some (1, 0), 28), (some (1, 4), 27), (some (0, 3), 3), (some (0, 2), 19), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 167840386, 3042882828⟩
theorem tree2334 : encodedSearch all diff 19 choices state2334 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2334 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2334 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2334 (some (1, 1)) = [14, 30, 31] by decide]
    decide
  rw [hactive]
  simp
def state2338 : MaskPartial ℕ := ⟨[(some (1, 0), 29), (some (1, 4), 27), (some (0, 3), 3), (some (0, 2), 19), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 167840322, 1974367500⟩
theorem tree2338 : encodedSearch all diff 19 choices state2338 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2338 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2338 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2338 (some (1, 1)) = [15, 30, 31] by decide]
    decide
  rw [hactive]
  simp
def state2342 : MaskPartial ℕ := ⟨[(some (1, 0), 30), (some (1, 4), 27), (some (0, 3), 3), (some (0, 2), 19), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 167840290, 3848201484⟩
theorem tree2342 : encodedSearch all diff 19 choices state2342 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2342 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2342 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2342 (some (1, 1)) = [12, 28, 29] by decide]
    decide
  rw [hactive]
  simp
def state2346 : MaskPartial ℕ := ⟨[(some (1, 0), 31), (some (1, 4), 27), (some (0, 3), 3), (some (0, 2), 19), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 167840274, 3585004812⟩
theorem tree2346 : encodedSearch all diff 19 choices state2346 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2346 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2346 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2346 (some (1, 1)) = [13, 28, 29] by decide]
    decide
  rw [hactive]
  simp
def state2347 : MaskPartial ℕ := ⟨[(some (1, 4), 27), (some (0, 3), 3), (some (0, 2), 19), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 167840258, 84804876⟩
theorem tree2347 : encodedSearch all diff 19 choices state2347 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2347 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2347 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [12, 13, 14, 15, 28, 29, 30, 31] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2347 (some (1, 0)) = [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31] by decide]
    have hc0 : ([4, 5, 6, 7] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2347 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2347 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [12, 13, 14, 15] := by decide
    have hc2 : ([20, 21, 22, 23] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2347 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2347 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [28, 29, 30, 31] := by decide
    change ([4, 5, 6, 7] ++ [12, 13, 14, 15] ++ [20, 21, 22, 23] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2347 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [12, 13, 14, 15, 28, 29, 30, 31]
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state2314 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2314
  · change encodedSearch all diff 19 choices state2318 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2318
  · change encodedSearch all diff 19 choices state2322 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2322
  · change encodedSearch all diff 19 choices state2326 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2326
  · change encodedSearch all diff 19 choices state2334 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2334
  · change encodedSearch all diff 19 choices state2338 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2338
  · change encodedSearch all diff 19 choices state2342 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2342
  · change encodedSearch all diff 19 choices state2346 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2346
def state2352 : MaskPartial ℕ := ⟨[(some (0, 3), 3), (some (0, 2), 19), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 167840258, 84673804⟩
theorem tree2352 : encodedSearch all diff 19 choices state2352 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2352 (some (1, 4)) (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2352 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [16, 25, 27] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2352 (some (1, 4)) = [4, 5, 6, 7, 12, 13, 14, 15, 16, 20, 21, 22, 23, 25, 27, 28, 29, 30, 31] by decide]
    have hc0 : ([4, 5, 6, 7] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2352 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2352 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([16, 20, 21, 22] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2352 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [16] := by decide
    have hc3 : ([23, 25, 27, 28] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2352 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [25, 27] := by decide
    have hc4 : ([29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2352 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([4, 5, 6, 7] ++ [12, 13, 14, 15] ++ [16, 20, 21, 22] ++ [23, 25, 27, 28] ++ [29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2352 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [16, 25, 27]
    simp only [List.filter_append, hc0, hc1, hc2, hc3, hc4]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state2261 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2261
  · change encodedSearch all diff 19 choices state2306 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2306
  · change encodedSearch all diff 19 choices state2347 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2347
def state2355 : MaskPartial ℕ := ⟨[(some (0, 2), 19), (some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 167774722, 84673796⟩
theorem tree2355 : encodedSearch all diff 19 choices state2355 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2355 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2355 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [3] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2355 (some (0, 3)) = [3, 4, 12] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 19 choices state2352 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree2352
end E34C.High4Auto

namespace E34C.High4Auto
def state2356 : MaskPartial ℕ := ⟨[(some (0, 1), 10), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 167774722, 83887364⟩
theorem tree2356 : encodedSearch all diff 19 choices state2356 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2356 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2356 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [3, 12, 17, 19] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2356 (some (0, 2)) = [3, 4, 12, 17, 19] by decide]
    have hc0 : ([3, 4, 12, 17] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2356 (some (0, 2)) a) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [3, 12, 17] := by decide
    have hc1 : ([19] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2356 (some (0, 2)) a) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [19] := by decide
    change ([3, 4, 12, 17] ++ [19]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2356 (some (0, 2)) a) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [3, 12, 17, 19]
    simp only [List.filter_append, hc0, hc1]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state2116 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2116
  · change encodedSearch all diff 19 choices state2126 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2126
  · change encodedSearch all diff 19 choices state2244 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2244
  · change encodedSearch all diff 19 choices state2355 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2355
def state2365 : MaskPartial ℕ := ⟨[(some (0, 3), 3), (some (0, 2), 2), (some (0, 1), 16), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 235802114, 16843020⟩
theorem tree2365 : encodedSearch all diff 19 choices state2365 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2365 (some (1, 4)) (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2365 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2365 (some (1, 4)) = [4, 5, 6, 7, 20, 21, 22, 23] by decide]
    have hc0 : ([4, 5, 6, 7] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2365 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([20, 21, 22, 23] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2365 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([4, 5, 6, 7] ++ [20, 21, 22, 23]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2365 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1]
    rfl
  rw [hactive]
  simp
def state2367 : MaskPartial ℕ := ⟨[(some (0, 2), 2), (some (0, 1), 16), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 101058050, 16843020⟩
theorem tree2367 : encodedSearch all diff 19 choices state2367 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2367 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2367 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [3] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2367 (some (0, 3)) = [3, 4] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 19 choices state2365 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree2365
def state2368 : MaskPartial ℕ := ⟨[(some (0, 1), 16), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 33686018, 16843008⟩
theorem tree2368 : encodedSearch all diff 19 choices state2368 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2368 (some (0, 2)) (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2368 (some (0, 2)) [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [2] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2368 (some (0, 2)) = [2] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  subst a
  change encodedSearch all diff 19 choices state2367 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree2367
def state2385 : MaskPartial ℕ := ⟨[(some (0, 3), 3), (some (0, 2), 2), (some (0, 1), 24), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 234884610, 16843020⟩
theorem tree2385 : encodedSearch all diff 19 choices state2385 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2385 (some (1, 4)) (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2385 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2385 (some (1, 4)) = [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31] by decide]
    have hc0 : ([4, 5, 6, 7] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2385 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2385 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([20, 21, 22, 23] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2385 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2385 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([4, 5, 6, 7] ++ [12, 13, 14, 15] ++ [20, 21, 22, 23] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2385 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  simp
def state2399 : MaskPartial ℕ := ⟨[(some (1, 0), 12), (some (1, 4), 10), (some (0, 3), 17), (some (0, 2), 2), (some (0, 1), 24), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 101189186, 2031581468⟩
theorem tree2399 : encodedSearch all diff 19 choices state2399 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2399 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2399 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2399 (some (1, 1)) = [15, 28, 29] by decide]
    decide
  rw [hactive]
  simp
def state2403 : MaskPartial ℕ := ⟨[(some (1, 0), 13), (some (1, 4), 10), (some (0, 3), 17), (some (0, 2), 2), (some (0, 1), 24), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 101189250, 3106388268⟩
theorem tree2403 : encodedSearch all diff 19 choices state2403 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2403 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2403 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2403 (some (1, 1)) = [14, 28, 29] by decide]
    decide
  rw [hactive]
  simp
def state2407 : MaskPartial ℕ := ⟨[(some (1, 0), 14), (some (1, 4), 10), (some (0, 3), 17), (some (0, 2), 2), (some (0, 1), 24), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 101189138, 3645364556⟩
theorem tree2407 : encodedSearch all diff 19 choices state2407 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2407 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2407 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2407 (some (1, 1)) = [13, 30, 31] by decide]
    decide
  rw [hactive]
  simp
end E34C.High4Auto

namespace E34C.High4Auto
def state2411 : MaskPartial ℕ := ⟨[(some (1, 0), 15), (some (1, 4), 10), (some (0, 3), 17), (some (0, 2), 2), (some (0, 1), 24), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 101189154, 3917998476⟩
theorem tree2411 : encodedSearch all diff 19 choices state2411 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2411 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2411 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2411 (some (1, 1)) = [12, 30, 31] by decide]
    decide
  rw [hactive]
  simp
def state2419 : MaskPartial ℕ := ⟨[(some (1, 0), 28), (some (1, 4), 10), (some (0, 3), 17), (some (0, 2), 2), (some (0, 1), 24), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 105383426, 2031581468⟩
theorem tree2419 : encodedSearch all diff 19 choices state2419 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2419 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2419 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2419 (some (1, 1)) = [12, 13, 31] by decide]
    decide
  rw [hactive]
  simp
def state2423 : MaskPartial ℕ := ⟨[(some (1, 0), 29), (some (1, 4), 10), (some (0, 3), 17), (some (0, 2), 2), (some (0, 1), 24), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 109577730, 3106388268⟩
theorem tree2423 : encodedSearch all diff 19 choices state2423 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2423 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2423 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2423 (some (1, 1)) = [12, 13, 30] by decide]
    decide
  rw [hactive]
  simp
def state2427 : MaskPartial ℕ := ⟨[(some (1, 0), 30), (some (1, 4), 10), (some (0, 3), 17), (some (0, 2), 2), (some (0, 1), 24), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 102237698, 3645364556⟩
theorem tree2427 : encodedSearch all diff 19 choices state2427 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2427 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2427 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2427 (some (1, 1)) = [14, 15, 29] by decide]
    decide
  rw [hactive]
  simp
def state2431 : MaskPartial ℕ := ⟨[(some (1, 0), 31), (some (1, 4), 10), (some (0, 3), 17), (some (0, 2), 2), (some (0, 1), 24), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 103286274, 3917998476⟩
theorem tree2431 : encodedSearch all diff 19 choices state2431 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2431 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2431 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2431 (some (1, 1)) = [14, 15, 28] by decide]
    decide
  rw [hactive]
  simp
def state2432 : MaskPartial ℕ := ⟨[(some (1, 4), 10), (some (0, 3), 17), (some (0, 2), 2), (some (0, 1), 24), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 101189122, 151456012⟩
theorem tree2432 : encodedSearch all diff 19 choices state2432 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2432 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2432 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [12, 13, 14, 15, 28, 29, 30, 31] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2432 (some (1, 0)) = [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31] by decide]
    have hc0 : ([4, 5, 6, 7] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2432 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2432 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [12, 13, 14, 15] := by decide
    have hc2 : ([20, 21, 22, 23] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2432 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2432 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [28, 29, 30, 31] := by decide
    change ([4, 5, 6, 7] ++ [12, 13, 14, 15] ++ [20, 21, 22, 23] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2432 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [12, 13, 14, 15, 28, 29, 30, 31]
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state2399 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2399
  · change encodedSearch all diff 19 choices state2403 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2403
  · change encodedSearch all diff 19 choices state2407 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2407
  · change encodedSearch all diff 19 choices state2411 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2411
  · change encodedSearch all diff 19 choices state2419 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2419
  · change encodedSearch all diff 19 choices state2423 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2423
  · change encodedSearch all diff 19 choices state2427 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2427
  · change encodedSearch all diff 19 choices state2431 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2431
def state2453 : MaskPartial ℕ := ⟨[(some (1, 4), 19), (some (0, 3), 17), (some (0, 2), 2), (some (0, 1), 24), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 101189122, 151456012⟩
theorem tree2453 : encodedSearch all diff 19 choices state2453 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2453 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2453 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2453 (some (1, 0)) = [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31] by decide]
    have hc0 : ([4, 5, 6, 7] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2453 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2453 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([20, 21, 22, 23] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2453 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2453 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([4, 5, 6, 7] ++ [12, 13, 14, 15] ++ [20, 21, 22, 23] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2453 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  simp
def state2465 : MaskPartial ℕ := ⟨[(some (1, 0), 12), (some (1, 4), 26), (some (0, 3), 17), (some (0, 2), 2), (some (0, 1), 24), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 105383426, 2031581468⟩
theorem tree2465 : encodedSearch all diff 19 choices state2465 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2465 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2465 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2465 (some (1, 1)) = [15, 28, 29] by decide]
    decide
  rw [hactive]
  simp
end E34C.High4Auto

namespace E34C.High4Auto
def state2469 : MaskPartial ℕ := ⟨[(some (1, 0), 13), (some (1, 4), 26), (some (0, 3), 17), (some (0, 2), 2), (some (0, 1), 24), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 109577730, 3106388268⟩
theorem tree2469 : encodedSearch all diff 19 choices state2469 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2469 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2469 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2469 (some (1, 1)) = [14, 28, 29] by decide]
    decide
  rw [hactive]
  simp
def state2473 : MaskPartial ℕ := ⟨[(some (1, 0), 14), (some (1, 4), 26), (some (0, 3), 17), (some (0, 2), 2), (some (0, 1), 24), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 102237698, 3645364556⟩
theorem tree2473 : encodedSearch all diff 19 choices state2473 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2473 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2473 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2473 (some (1, 1)) = [13, 30, 31] by decide]
    decide
  rw [hactive]
  simp
def state2477 : MaskPartial ℕ := ⟨[(some (1, 0), 15), (some (1, 4), 26), (some (0, 3), 17), (some (0, 2), 2), (some (0, 1), 24), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 103286274, 3917998476⟩
theorem tree2477 : encodedSearch all diff 19 choices state2477 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2477 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2477 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2477 (some (1, 1)) = [12, 30, 31] by decide]
    decide
  rw [hactive]
  simp
def state2485 : MaskPartial ℕ := ⟨[(some (1, 0), 28), (some (1, 4), 26), (some (0, 3), 17), (some (0, 2), 2), (some (0, 1), 24), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 101189186, 2031581468⟩
theorem tree2485 : encodedSearch all diff 19 choices state2485 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2485 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2485 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2485 (some (1, 1)) = [12, 13, 31] by decide]
    decide
  rw [hactive]
  simp
def state2489 : MaskPartial ℕ := ⟨[(some (1, 0), 29), (some (1, 4), 26), (some (0, 3), 17), (some (0, 2), 2), (some (0, 1), 24), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 101189250, 3106388268⟩
theorem tree2489 : encodedSearch all diff 19 choices state2489 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2489 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2489 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2489 (some (1, 1)) = [12, 13, 30] by decide]
    decide
  rw [hactive]
  simp
def state2493 : MaskPartial ℕ := ⟨[(some (1, 0), 30), (some (1, 4), 26), (some (0, 3), 17), (some (0, 2), 2), (some (0, 1), 24), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 101189138, 3645364556⟩
theorem tree2493 : encodedSearch all diff 19 choices state2493 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2493 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2493 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2493 (some (1, 1)) = [14, 15, 29] by decide]
    decide
  rw [hactive]
  simp
def state2497 : MaskPartial ℕ := ⟨[(some (1, 0), 31), (some (1, 4), 26), (some (0, 3), 17), (some (0, 2), 2), (some (0, 1), 24), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 101189154, 3917998476⟩
theorem tree2497 : encodedSearch all diff 19 choices state2497 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2497 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2497 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2497 (some (1, 1)) = [14, 15, 28] by decide]
    decide
  rw [hactive]
  simp
def state2498 : MaskPartial ℕ := ⟨[(some (1, 4), 26), (some (0, 3), 17), (some (0, 2), 2), (some (0, 1), 24), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 101189122, 151456012⟩
theorem tree2498 : encodedSearch all diff 19 choices state2498 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2498 (some (1, 0)) (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2498 (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [12, 13, 14, 15, 28, 29, 30, 31] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2498 (some (1, 0)) = [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31] by decide]
    have hc0 : ([4, 5, 6, 7] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2498 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2498 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [12, 13, 14, 15] := by decide
    have hc2 : ([20, 21, 22, 23] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2498 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2498 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [28, 29, 30, 31] := by decide
    change ([4, 5, 6, 7] ++ [12, 13, 14, 15] ++ [20, 21, 22, 23] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2498 (some (1, 0)) a) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [12, 13, 14, 15, 28, 29, 30, 31]
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state2465 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2465
  · change encodedSearch all diff 19 choices state2469 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2469
  · change encodedSearch all diff 19 choices state2473 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2473
  · change encodedSearch all diff 19 choices state2477 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2477
  · change encodedSearch all diff 19 choices state2485 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2485
  · change encodedSearch all diff 19 choices state2489 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2489
  · change encodedSearch all diff 19 choices state2493 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2493
  · change encodedSearch all diff 19 choices state2497 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2497
end E34C.High4Auto

namespace E34C.High4Auto
def state2503 : MaskPartial ℕ := ⟨[(some (0, 3), 17), (some (0, 2), 2), (some (0, 1), 24), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 101189122, 16974092⟩
theorem tree2503 : encodedSearch all diff 19 choices state2503 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2503 (some (1, 4)) (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2503 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [10, 19, 26] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2503 (some (1, 4)) = [4, 5, 6, 7, 10, 12, 13, 14, 15, 19, 20, 21, 22, 23, 26, 28, 29, 30, 31] by decide]
    have hc0 : ([4, 5, 6, 7] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2503 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([10, 12, 13, 14] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2503 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [10] := by decide
    have hc2 : ([15, 19, 20, 21] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2503 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [19] := by decide
    have hc3 : ([22, 23, 26, 28] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2503 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [26] := by decide
    have hc4 : ([29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2503 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([4, 5, 6, 7] ++ [10, 12, 13, 14] ++ [15, 19, 20, 21] ++ [22, 23, 26, 28] ++ [29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2503 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [10, 19, 26]
    simp only [List.filter_append, hc0, hc1, hc2, hc3, hc4]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state2432 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2432
  · change encodedSearch all diff 19 choices state2453 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2453
  · change encodedSearch all diff 19 choices state2498 [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2498
def state2520 : MaskPartial ℕ := ⟨[(some (0, 3), 19), (some (0, 2), 2), (some (0, 1), 24), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 235015682, 17629452⟩
theorem tree2520 : encodedSearch all diff 19 choices state2520 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2520 (some (1, 4)) (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2520 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2520 (some (1, 4)) = [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31] by decide]
    have hc0 : ([4, 5, 6, 7] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2520 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2520 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([20, 21, 22, 23] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2520 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2520 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([4, 5, 6, 7] ++ [12, 13, 14, 15] ++ [20, 21, 22, 23] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2520 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  simp
def state2521 : MaskPartial ℕ := ⟨[(some (0, 2), 2), (some (0, 1), 24), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 100664834, 16843020⟩
theorem tree2521 : encodedSearch all diff 19 choices state2521 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2521 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2521 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [3, 17, 19] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2521 (some (0, 3)) = [3, 4, 12, 17, 19] by decide]
    have hc0 : ([3, 4, 12, 17] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2521 (some (0, 3)) a) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [3, 17] := by decide
    have hc1 : ([19] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2521 (some (0, 3)) a) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [19] := by decide
    change ([3, 4, 12, 17] ++ [19]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2521 (some (0, 3)) a) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [3, 17, 19]
    simp only [List.filter_append, hc0, hc1]
    rfl
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · change encodedSearch all diff 19 choices state2385 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2385
  · change encodedSearch all diff 19 choices state2503 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2503
  · change encodedSearch all diff 19 choices state2520 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2520
def state2539 : MaskPartial ℕ := ⟨[(some (0, 3), 11), (some (0, 2), 10), (some (0, 1), 24), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 34341390, 218172672⟩
theorem tree2539 : encodedSearch all diff 19 choices state2539 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2539 (some (1, 4)) (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2539 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2539 (some (1, 4)) = [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31] by decide]
    have hc0 : ([4, 5, 6, 7] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2539 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2539 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([20, 21, 22, 23] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2539 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2539 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([4, 5, 6, 7] ++ [12, 13, 14, 15] ++ [20, 21, 22, 23] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2539 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  simp
def state2557 : MaskPartial ℕ := ⟨[(some (0, 3), 27), (some (0, 2), 10), (some (0, 1), 24), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 34472462, 218172672⟩
theorem tree2557 : encodedSearch all diff 19 choices state2557 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2557 (some (1, 4)) (some (1, 0)) [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2557 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2557 (some (1, 4)) = [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31] by decide]
    have hc0 : ([4, 5, 6, 7] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2557 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc1 : ([12, 13, 14, 15] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2557 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc2 : ([20, 21, 22, 23] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2557 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    have hc3 : ([28, 29, 30, 31] : List ℕ).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2557 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = [] := by decide
    change ([4, 5, 6, 7] ++ [12, 13, 14, 15] ++ [20, 21, 22, 23] ++ [28, 29, 30, 31]).filter (fun a : ℕ => encodedCrossPrune all diff (encodedExtend diff state2557 (some (1, 4)) a) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = []
    simp only [List.filter_append, hc0, hc1, hc2, hc3]
    rfl
  rw [hactive]
  simp
def state2558 : MaskPartial ℕ := ⟨[(some (0, 2), 10), (some (0, 1), 24), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 33817094, 218172672⟩
theorem tree2558 : encodedSearch all diff 19 choices state2558 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2558 (some (0, 3)) (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2558 (some (0, 3)) [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [11, 27] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2558 (some (0, 3)) = [4, 11, 12, 27] by decide]
    decide
  rw [hactive]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl
  · change encodedSearch all diff 19 choices state2539 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2539
  · change encodedSearch all diff 19 choices state2557 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
    exact tree2557
def state2570 : MaskPartial ℕ := ⟨[(some (1, 0), 12), (some (1, 4), 10), (some (0, 3), 2), (some (0, 2), 17), (some (0, 1), 24), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 101189186, 2031581468⟩
theorem tree2570 : encodedSearch all diff 19 choices state2570 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2570 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2570 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2570 (some (1, 1)) = [15, 28, 29] by decide]
    decide
  rw [hactive]
  simp
def state2574 : MaskPartial ℕ := ⟨[(some (1, 0), 13), (some (1, 4), 10), (some (0, 3), 2), (some (0, 2), 17), (some (0, 1), 24), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 101189250, 3106388268⟩
theorem tree2574 : encodedSearch all diff 19 choices state2574 [some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  apply encodedSearch_false_of_active all diff 19 choices state2574 (some (1, 1)) (some (1, 2)) [some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
  have hactive : encodedActiveChoices all diff 19 choices state2574 (some (1, 1)) [some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = [] := by
    rw [encodedActiveChoices_eq_filter]
    rw [show encodedValidChoices all diff 19 choices state2574 (some (1, 1)) = [14, 28, 29] by decide]
    decide
  rw [hactive]
  simp
end E34C.High4Auto
