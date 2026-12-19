import Mixed27CertPart12Bundle

namespace E34C.Mixed27
def state2108 : MaskPartial ℕ := ⟨[(some (0, 0), 17), (some (0, 4), 1), (none, 0)], 67176450, 132096⟩
def boundary2108 : List Boundary := [(state2075, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2082, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2089, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2092, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2096, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2102, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2107, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert2108 : SearchTree := .node [(2, .node [(3, .node []), (18, .node []), (23, .node [])]), (3, .node []), (4, .node []), (5, .node []), (7, .node [(18, .node []), (23, .node [])]), (8, .node []), (10, .node []), (12, .node [(13, .node []), (18, .node []), (23, .node [])]), (13, .node []), (15, .node [(4, .node [])]), (19, .hole 0), (20, .hole 1), (21, .hole 2), (22, .hole 3), (23, .hole 4), (24, .hole 5), (25, .hole 6)]
set_option maxRecDepth 10000 in
theorem tree2108 : encodedSearch all diff 9 choices state2108 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2108 ?_ 20 state2108 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2108 ?_
  · intro b hb
    simp only [boundary2108, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2075
    · exact tree2082
    · exact tree2089
    · exact tree2092
    · exact tree2096
    · exact tree2102
    · exact tree2107
  · decide
def state2196 : MaskPartial ℕ := ⟨[(some (0, 1), 16), (some (0, 0), 18), (some (0, 4), 1), (none, 0)], 67277826, 33884676⟩
def boundary2196 : List Boundary := []
def cert2196 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree2196 : encodedSearch all diff 9 choices state2196 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2196 ?_ 20 state2196 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2196 ?_
  · intro b hb
    simp [boundary2196] at hb
  · decide
def state2200 : MaskPartial ℕ := ⟨[(some (0, 1), 20), (some (0, 0), 18), (some (0, 4), 1), (none, 0)], 67765506, 34865796⟩
def boundary2200 : List Boundary := []
def cert2200 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree2200 : encodedSearch all diff 9 choices state2200 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2200 ?_ 20 state2200 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2200 ?_
  · intro b hb
    simp [boundary2200] at hb
  · decide
def state2207 : MaskPartial ℕ := ⟨[(some (0, 1), 21), (some (0, 0), 18), (some (0, 4), 1), (none, 0)], 68289666, 19137096⟩
def boundary2207 : List Boundary := []
def cert2207 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree2207 : encodedSearch all diff 9 choices state2207 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2207 ?_ 20 state2207 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2207 ?_
  · intro b hb
    simp [boundary2207] at hb
  · decide
def state2215 : MaskPartial ℕ := ⟨[(some (0, 1), 22), (some (0, 0), 18), (some (0, 4), 1), (none, 0)], 69338178, 12845616⟩
def boundary2215 : List Boundary := []
def cert2215 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree2215 : encodedSearch all diff 9 choices state2215 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2215 ?_ 20 state2215 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2215 ?_
  · intro b hb
    simp [boundary2215] at hb
  · decide
def state2223 : MaskPartial ℕ := ⟨[(some (0, 1), 24), (some (0, 0), 18), (some (0, 4), 1), (none, 0)], 75629586, 19137096⟩
def boundary2223 : List Boundary := []
def cert2223 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree2223 : encodedSearch all diff 9 choices state2223 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2223 ?_ 20 state2223 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2223 ?_
  · intro b hb
    simp [boundary2223] at hb
  · decide
def state2229 : MaskPartial ℕ := ⟨[(some (0, 1), 25), (some (0, 0), 18), (some (0, 4), 1), (none, 0)], 84018186, 34865796⟩
def boundary2229 : List Boundary := []
def cert2229 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree2229 : encodedSearch all diff 9 choices state2229 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2229 ?_ 20 state2229 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2229 ?_
  · intro b hb
    simp [boundary2229] at hb
  · decide
end E34C.Mixed27

namespace E34C.Mixed27
def state2230 : MaskPartial ℕ := ⟨[(some (0, 0), 18), (some (0, 4), 1), (none, 0)], 67240962, 262656⟩
def boundary2230 : List Boundary := [(state2196, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2200, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2207, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2215, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2223, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2229, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert2230 : SearchTree := .node [(2, .node [(3, .node []), (12, .node []), (19, .node [])]), (3, .node []), (4, .node []), (5, .node []), (6, .node [(7, .node [])]), (7, .node [(12, .node [])]), (9, .node []), (11, .node [(12, .node [])]), (12, .node [(7, .node [])]), (13, .node []), (15, .node [(5, .node [])]), (16, .hole 0), (20, .hole 1), (21, .hole 2), (22, .hole 3), (24, .hole 4), (25, .hole 5)]
set_option maxRecDepth 10000 in
theorem tree2230 : encodedSearch all diff 9 choices state2230 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2230 ?_ 20 state2230 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2230 ?_
  · intro b hb
    simp only [boundary2230, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2196
    · exact tree2200
    · exact tree2207
    · exact tree2215
    · exact tree2223
    · exact tree2229
  · decide
def state2309 : MaskPartial ℕ := ⟨[(some (0, 1), 17), (some (0, 0), 19), (some (0, 4), 1), (none, 0)], 67439106, 34211076⟩
def boundary2309 : List Boundary := []
def cert2309 : SearchTree := .node [(8, .node [])]
set_option maxRecDepth 10000 in
theorem tree2309 : encodedSearch all diff 9 choices state2309 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2309 ?_ 20 state2309 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2309 ?_
  · intro b hb
    simp [boundary2309] at hb
  · decide
def state2314 : MaskPartial ℕ := ⟨[(some (0, 1), 21), (some (0, 0), 19), (some (0, 4), 1), (none, 0)], 68420226, 36176196⟩
def boundary2314 : List Boundary := []
def cert2314 : SearchTree := .node [(12, .node [])]
set_option maxRecDepth 10000 in
theorem tree2314 : encodedSearch all diff 9 choices state2314 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2314 ?_ 20 state2314 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2314 ?_
  · intro b hb
    simp [boundary2314] at hb
  · decide
def state2318 : MaskPartial ℕ := ⟨[(some (0, 1), 22), (some (0, 0), 19), (some (0, 4), 1), (none, 0)], 69468738, 21496104⟩
def boundary2318 : List Boundary := []
def cert2318 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree2318 : encodedSearch all diff 9 choices state2318 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2318 ?_ 20 state2318 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2318 ?_
  · intro b hb
    simp [boundary2318] at hb
  · decide
def state2325 : MaskPartial ℕ := ⟨[(some (0, 1), 23), (some (0, 0), 19), (some (0, 4), 1), (none, 0)], 71565858, 8913168⟩
def boundary2325 : List Boundary := []
def cert2325 : SearchTree := .node [(14, .node []), (24, .node [])]
set_option maxRecDepth 10000 in
theorem tree2325 : encodedSearch all diff 9 choices state2325 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2325 ?_ 20 state2325 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2325 ?_
  · intro b hb
    simp [boundary2325] at hb
  · decide
def state2332 : MaskPartial ℕ := ⟨[(some (0, 1), 24), (some (0, 0), 19), (some (0, 4), 1), (none, 0)], 75760146, 21496104⟩
def boundary2332 : List Boundary := []
def cert2332 : SearchTree := .node [(15, .node []), (20, .node [])]
set_option maxRecDepth 10000 in
theorem tree2332 : encodedSearch all diff 9 choices state2332 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2332 ?_ 20 state2332 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2332 ?_
  · intro b hb
    simp [boundary2332] at hb
  · decide
def state2338 : MaskPartial ℕ := ⟨[(some (0, 1), 25), (some (0, 0), 19), (some (0, 4), 1), (none, 0)], 84148746, 36176196⟩
def boundary2338 : List Boundary := []
def cert2338 : SearchTree := .node [(16, .node []), (22, .node [])]
set_option maxRecDepth 10000 in
theorem tree2338 : encodedSearch all diff 9 choices state2338 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2338 ?_ 20 state2338 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2338 ?_
  · intro b hb
    simp [boundary2338] at hb
  · decide
end E34C.Mixed27

namespace E34C.Mixed27
def state2339 : MaskPartial ℕ := ⟨[(some (0, 0), 19), (some (0, 4), 1), (none, 0)], 67371522, 524544⟩
def boundary2339 : List Boundary := [(state2309, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2314, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2318, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2325, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2332, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2338, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert2339 : SearchTree := .node [(2, .node [(3, .node []), (20, .node [])]), (3, .node [(21, .node [])]), (4, .node []), (5, .node []), (6, .node [(24, .node [])]), (7, .node [(25, .node [])]), (8, .node []), (11, .node [(20, .node [])]), (12, .node []), (13, .node []), (15, .node [(6, .node [])]), (16, .node []), (17, .hole 0), (21, .hole 1), (22, .hole 2), (23, .hole 3), (24, .hole 4), (25, .hole 5)]
set_option maxRecDepth 10000 in
theorem tree2339 : encodedSearch all diff 9 choices state2339 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2339 ?_ 20 state2339 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2339 ?_
  · intro b hb
    simp only [boundary2339, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2309
    · exact tree2314
    · exact tree2318
    · exact tree2325
    · exact tree2332
    · exact tree2338
  · decide
def state2408 : MaskPartial ℕ := ⟨[(some (0, 1), 13), (some (0, 0), 20), (some (0, 4), 1), (none, 0)], 67670274, 1073280⟩
def boundary2408 : List Boundary := []
def cert2408 : SearchTree := .node [(21, .node [])]
set_option maxRecDepth 10000 in
theorem tree2408 : encodedSearch all diff 9 choices state2408 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2408 ?_ 20 state2408 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2408 ?_
  · intro b hb
    simp [boundary2408] at hb
  · decide
def state2416 : MaskPartial ℕ := ⟨[(some (0, 1), 15), (some (0, 0), 20), (some (0, 4), 1), (none, 0)], 67657986, 5279904⟩
def boundary2416 : List Boundary := []
def cert2416 : SearchTree := .node [(7, .node [])]
set_option maxRecDepth 10000 in
theorem tree2416 : encodedSearch all diff 9 choices state2416 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2416 ?_ 20 state2416 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2416 ?_
  · intro b hb
    simp [boundary2416] at hb
  · decide
def state2427 : MaskPartial ℕ := ⟨[(some (0, 1), 17), (some (0, 0), 20), (some (0, 4), 1), (none, 0)], 67700994, 17958024⟩
def boundary2427 : List Boundary := []
def cert2427 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree2427 : encodedSearch all diff 9 choices state2427 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2427 ?_ 20 state2427 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2427 ?_
  · intro b hb
    simp [boundary2427] at hb
  · decide
def state2431 : MaskPartial ℕ := ⟨[(some (0, 1), 18), (some (0, 0), 20), (some (0, 4), 1), (none, 0)], 67765506, 34865796⟩
def boundary2431 : List Boundary := []
def cert2431 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree2431 : encodedSearch all diff 9 choices state2431 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2431 ?_ 20 state2431 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2431 ?_
  · intro b hb
    simp [boundary2431] at hb
  · decide
def state2437 : MaskPartial ℕ := ⟨[(some (0, 1), 22), (some (0, 0), 20), (some (0, 4), 1), (none, 0)], 69730626, 38797476⟩
def boundary2437 : List Boundary := []
def cert2437 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree2437 : encodedSearch all diff 9 choices state2437 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2437 ?_ 20 state2437 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2437 ?_
  · intro b hb
    simp [boundary2437] at hb
  · decide
def state2442 : MaskPartial ℕ := ⟨[(some (0, 1), 23), (some (0, 0), 20), (some (0, 4), 1), (none, 0)], 71827746, 26214552⟩
def boundary2442 : List Boundary := []
def cert2442 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree2442 : encodedSearch all diff 9 choices state2442 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2442 ?_ 20 state2442 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2442 ?_
  · intro b hb
    simp [boundary2442] at hb
  · decide
def state2447 : MaskPartial ℕ := ⟨[(some (0, 1), 25), (some (0, 0), 20), (some (0, 4), 1), (none, 0)], 84410634, 38797476⟩
def boundary2447 : List Boundary := []
def cert2447 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree2447 : encodedSearch all diff 9 choices state2447 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2447 ?_ 20 state2447 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2447 ?_
  · intro b hb
    simp [boundary2447] at hb
  · decide
end E34C.Mixed27

namespace E34C.Mixed27
def state2448 : MaskPartial ℕ := ⟨[(some (0, 0), 20), (some (0, 4), 1), (none, 0)], 67633410, 1048704⟩
def boundary2448 : List Boundary := [(state2408, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2416, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2427, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2431, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2437, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2442, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2447, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert2448 : SearchTree := .node [(2, .node [(3, .node []), (12, .node []), (21, .node [])]), (3, .node [(11, .node [])]), (4, .node []), (5, .node []), (6, .node []), (7, .node []), (9, .node [(21, .node [])]), (10, .node [(11, .node [])]), (11, .node [(3, .node []), (12, .node []), (21, .node [])]), (13, .hole 0), (15, .hole 1), (16, .node []), (17, .hole 2), (18, .hole 3), (22, .hole 4), (23, .hole 5), (25, .hole 6)]
set_option maxRecDepth 10000 in
theorem tree2448 : encodedSearch all diff 9 choices state2448 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2448 ?_ 20 state2448 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2448 ?_
  · intro b hb
    simp only [boundary2448, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2408
    · exact tree2416
    · exact tree2427
    · exact tree2431
    · exact tree2437
    · exact tree2442
    · exact tree2447
  · decide
def state2546 : MaskPartial ℕ := ⟨[(some (0, 1), 17), (some (0, 0), 21), (some (0, 4), 1), (none, 0)], 68225154, 10617936⟩
def boundary2546 : List Boundary := []
def cert2546 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree2546 : encodedSearch all diff 9 choices state2546 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2546 ?_ 20 state2546 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2546 ?_
  · intro b hb
    simp [boundary2546] at hb
  · decide
def state2553 : MaskPartial ℕ := ⟨[(some (0, 1), 18), (some (0, 0), 21), (some (0, 4), 1), (none, 0)], 68289666, 19137096⟩
def boundary2553 : List Boundary := []
def cert2553 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree2553 : encodedSearch all diff 9 choices state2553 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2553 ?_ 20 state2553 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2553 ?_
  · intro b hb
    simp [boundary2553] at hb
  · decide
def state2558 : MaskPartial ℕ := ⟨[(some (0, 1), 19), (some (0, 0), 21), (some (0, 4), 1), (none, 0)], 68420226, 36176196⟩
def boundary2558 : List Boundary := []
def cert2558 : SearchTree := .node [(12, .node [])]
set_option maxRecDepth 10000 in
theorem tree2558 : encodedSearch all diff 9 choices state2558 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2558 ?_ 20 state2558 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2558 ?_
  · intro b hb
    simp [boundary2558] at hb
  · decide
def state2563 : MaskPartial ℕ := ⟨[(some (0, 1), 23), (some (0, 0), 21), (some (0, 4), 1), (none, 0)], 72351906, 44040276⟩
def boundary2563 : List Boundary := []
def cert2563 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree2563 : encodedSearch all diff 9 choices state2563 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2563 ?_ 20 state2563 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2563 ?_
  · intro b hb
    simp [boundary2563] at hb
  · decide
def state2570 : MaskPartial ℕ := ⟨[(some (0, 1), 24), (some (0, 0), 21), (some (0, 4), 1), (none, 0)], 76546194, 18874440⟩
def boundary2570 : List Boundary := []
def cert2570 : SearchTree := .node [(25, .node [])]
set_option maxRecDepth 10000 in
theorem tree2570 : encodedSearch all diff 9 choices state2570 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2570 ?_ 20 state2570 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2570 ?_
  · intro b hb
    simp [boundary2570] at hb
  · decide
def state2575 : MaskPartial ℕ := ⟨[(some (0, 1), 25), (some (0, 0), 21), (some (0, 4), 1), (none, 0)], 84934794, 44040276⟩
def boundary2575 : List Boundary := []
def cert2575 : SearchTree := .node [(22, .node [])]
set_option maxRecDepth 10000 in
theorem tree2575 : encodedSearch all diff 9 choices state2575 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2575 ?_ 20 state2575 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2575 ?_
  · intro b hb
    simp [boundary2575] at hb
  · decide
end E34C.Mixed27
