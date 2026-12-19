import Mixed27CertPart20Bundle

namespace E34C.Mixed27
def state3058 : MaskPartial ℕ := ⟨[(some (0, 0), 25), (some (0, 4), 1), (none, 0)], 83886090, 33554436⟩
def boundary3058 : List Boundary := [(state3032, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3038, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3044, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3049, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3054, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3057, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert3058 : SearchTree := .node [(2, .node [(5, .node []), (22, .node [])]), (4, .node [(5, .node []), (7, .node []), (22, .node [])]), (5, .node []), (6, .node []), (7, .node []), (8, .node []), (9, .node []), (10, .node [(7, .node [])]), (11, .node []), (12, .node []), (15, .node [(12, .node [])]), (16, .node []), (17, .hole 0), (18, .hole 1), (19, .hole 2), (20, .hole 3), (21, .hole 4), (23, .hole 5)]
set_option maxRecDepth 10000 in
theorem tree3058 : encodedSearch all diff 9 choices state3058 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3058 ?_ 20 state3058 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3058 ?_
  · intro b hb
    simp only [boundary3058, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3032
    · exact tree3038
    · exact tree3044
    · exact tree3049
    · exact tree3054
    · exact tree3057
  · decide
def state3059 : MaskPartial ℕ := ⟨[(some (0, 4), 1), (none, 0)], 67108866, 0⟩
def boundary3059 : List Boundary := [(state377, [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state540, [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state659, [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state777, [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state897, [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1006, [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1157, [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1278, [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1387, [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1495, [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1612, [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1739, [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1898, [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2002, [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2108, [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2230, [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2339, [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2448, [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2576, [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2680, [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2815, [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2943, [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3058, [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert3059 : SearchTree := .node [(2, .hole 0), (3, .hole 1), (4, .hole 2), (5, .hole 3), (6, .hole 4), (7, .hole 5), (8, .hole 6), (9, .hole 7), (10, .hole 8), (11, .hole 9), (12, .hole 10), (13, .hole 11), (15, .hole 12), (16, .hole 13), (17, .hole 14), (18, .hole 15), (19, .hole 16), (20, .hole 17), (21, .hole 18), (22, .hole 19), (23, .hole 20), (24, .hole 21), (25, .hole 22)]
set_option maxRecDepth 10000 in
theorem tree3059 : encodedSearch all diff 9 choices state3059 [some (0, 0), some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3059 ?_ 20 state3059 [some (0, 0), some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3059 ?_
  · intro b hb
    simp only [boundary3059, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree377
    · exact tree540
    · exact tree659
    · exact tree777
    · exact tree897
    · exact tree1006
    · exact tree1157
    · exact tree1278
    · exact tree1387
    · exact tree1495
    · exact tree1612
    · exact tree1739
    · exact tree1898
    · exact tree2002
    · exact tree2108
    · exact tree2230
    · exact tree2339
    · exact tree2448
    · exact tree2576
    · exact tree2680
    · exact tree2815
    · exact tree2943
    · exact tree3058
  · decide
def state3156 : MaskPartial ℕ := ⟨[(some (0, 1), 17), (some (0, 0), 1), (some (0, 4), 3), (none, 0)], 50356236, 67308546⟩
def boundary3156 : List Boundary := []
def cert3156 : SearchTree := .node [(4, .node [])]
set_option maxRecDepth 10000 in
theorem tree3156 : encodedSearch all diff 9 choices state3156 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3156 ?_ 20 state3156 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3156 ?_
  · intro b hb
    simp [boundary3156] at hb
  · decide
def state3165 : MaskPartial ℕ := ⟨[(some (0, 1), 18), (some (0, 0), 1), (some (0, 4), 3), (none, 0)], 50368524, 67503618⟩
def boundary3165 : List Boundary := []
def cert3165 : SearchTree := .node [(16, .node [])]
set_option maxRecDepth 10000 in
theorem tree3165 : encodedSearch all diff 9 choices state3165 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3165 ?_ 20 state3165 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3165 ?_
  · intro b hb
    simp [boundary3165] at hb
  · decide
def state3180 : MaskPartial ℕ := ⟨[(some (0, 1), 20), (some (0, 0), 1), (some (0, 4), 3), (none, 0)], 50463756, 68682114⟩
def boundary3180 : List Boundary := []
def cert3180 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree3180 : encodedSearch all diff 9 choices state3180 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3180 ?_ 20 state3180 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3180 ?_
  · intro b hb
    simp [boundary3180] at hb
  · decide
def state3187 : MaskPartial ℕ := ⟨[(some (0, 1), 21), (some (0, 0), 1), (some (0, 4), 3), (none, 0)], 50594316, 70254786⟩
def boundary3187 : List Boundary := []
def cert3187 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree3187 : encodedSearch all diff 9 choices state3187 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3187 ?_ 20 state3187 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3187 ?_
  · intro b hb
    simp [boundary3187] at hb
  · decide
def state3191 : MaskPartial ℕ := ⟨[(some (0, 1), 22), (some (0, 0), 1), (some (0, 4), 3), (none, 0)], 50856204, 73400418⟩
def boundary3191 : List Boundary := []
def cert3191 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree3191 : encodedSearch all diff 9 choices state3191 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3191 ?_ 20 state3191 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3191 ?_
  · intro b hb
    simp [boundary3191] at hb
  · decide
def state3198 : MaskPartial ℕ := ⟨[(some (0, 1), 23), (some (0, 0), 1), (some (0, 4), 3), (none, 0)], 51380364, 79691826⟩
def boundary3198 : List Boundary := []
def cert3198 : SearchTree := .node [(26, .node [])]
set_option maxRecDepth 10000 in
theorem tree3198 : encodedSearch all diff 9 choices state3198 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3198 ?_ 20 state3198 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3198 ?_
  · intro b hb
    simp [boundary3198] at hb
  · decide
end E34C.Mixed27

namespace E34C.Mixed27
def state3199 : MaskPartial ℕ := ⟨[(some (0, 0), 1), (some (0, 4), 3), (none, 0)], 50331660, 67108866⟩
def boundary3199 : List Boundary := [(state3156, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3165, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3180, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3187, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3191, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3198, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert3199 : SearchTree := .node [(5, .node [(7, .node []), (8, .node []), (26, .node [])]), (6, .node [(4, .node []), (26, .node [])]), (7, .node []), (8, .node []), (9, .node [(7, .node [])]), (10, .node []), (11, .node []), (12, .node []), (13, .node []), (14, .node [(17, .node [])]), (16, .node []), (17, .hole 0), (18, .hole 1), (19, .node []), (20, .hole 2), (21, .hole 3), (22, .hole 4), (23, .hole 5)]
set_option maxRecDepth 10000 in
theorem tree3199 : encodedSearch all diff 9 choices state3199 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3199 ?_ 20 state3199 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3199 ?_
  · intro b hb
    simp only [boundary3199, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3156
    · exact tree3165
    · exact tree3180
    · exact tree3187
    · exact tree3191
    · exact tree3198
  · decide
def state3301 : MaskPartial ℕ := ⟨[(some (0, 1), 19), (some (0, 0), 2), (some (0, 4), 3), (none, 0)], 83953674, 34211076⟩
def boundary3301 : List Boundary := []
def cert3301 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree3301 : encodedSearch all diff 9 choices state3301 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3301 ?_ 20 state3301 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3301 ?_
  · intro b hb
    simp [boundary3301] at hb
  · decide
def state3307 : MaskPartial ℕ := ⟨[(some (0, 1), 20), (some (0, 0), 2), (some (0, 4), 3), (none, 0)], 84018186, 34865796⟩
def boundary3307 : List Boundary := []
def cert3307 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree3307 : encodedSearch all diff 9 choices state3307 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3307 ?_ 20 state3307 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3307 ?_
  · intro b hb
    simp [boundary3307] at hb
  · decide
def state3313 : MaskPartial ℕ := ⟨[(some (0, 1), 21), (some (0, 0), 2), (some (0, 4), 3), (none, 0)], 84148746, 36176196⟩
def boundary3313 : List Boundary := []
def cert3313 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree3313 : encodedSearch all diff 9 choices state3313 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3313 ?_ 20 state3313 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3313 ?_
  · intro b hb
    simp [boundary3313] at hb
  · decide
def state3321 : MaskPartial ℕ := ⟨[(some (0, 1), 22), (some (0, 0), 2), (some (0, 4), 3), (none, 0)], 84410634, 38797476⟩
def boundary3321 : List Boundary := []
def cert3321 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree3321 : encodedSearch all diff 9 choices state3321 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3321 ?_ 20 state3321 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3321 ?_
  · intro b hb
    simp [boundary3321] at hb
  · decide
def state3325 : MaskPartial ℕ := ⟨[(some (0, 1), 23), (some (0, 0), 2), (some (0, 4), 3), (none, 0)], 84934794, 44040276⟩
def boundary3325 : List Boundary := []
def cert3325 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree3325 : encodedSearch all diff 9 choices state3325 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3325 ?_ 20 state3325 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3325 ?_
  · intro b hb
    simp [boundary3325] at hb
  · decide
def state3328 : MaskPartial ℕ := ⟨[(some (0, 1), 25), (some (0, 0), 2), (some (0, 4), 3), (none, 0)], 88080426, 41943060⟩
def boundary3328 : List Boundary := []
def cert3328 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree3328 : encodedSearch all diff 9 choices state3328 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3328 ?_ 20 state3328 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3328 ?_
  · intro b hb
    simp [boundary3328] at hb
  · decide
end E34C.Mixed27

namespace E34C.Mixed27
def state3329 : MaskPartial ℕ := ⟨[(some (0, 0), 2), (some (0, 4), 3), (none, 0)], 83886090, 33554436⟩
def boundary3329 : List Boundary := [(state3301, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3307, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3313, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3321, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3325, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3328, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert3329 : SearchTree := .node [(4, .node [(5, .node []), (7, .node [])]), (6, .node [(5, .node []), (7, .node []), (9, .node [])]), (7, .node []), (8, .node [(7, .node [])]), (9, .node []), (10, .node []), (11, .node []), (12, .node []), (13, .node []), (14, .node []), (17, .node []), (18, .node [(17, .node [])]), (19, .hole 0), (20, .hole 1), (21, .hole 2), (22, .hole 3), (23, .hole 4), (25, .hole 5)]
set_option maxRecDepth 10000 in
theorem tree3329 : encodedSearch all diff 9 choices state3329 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3329 ?_ 20 state3329 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3329 ?_
  · intro b hb
    simp only [boundary3329, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3301
    · exact tree3307
    · exact tree3313
    · exact tree3321
    · exact tree3325
    · exact tree3328
  · decide
def state3419 : MaskPartial ℕ := ⟨[(some (0, 1), 16), (some (0, 0), 4), (some (0, 4), 3), (none, 0)], 83910666, 8493072⟩
def boundary3419 : List Boundary := []
def cert3419 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree3419 : encodedSearch all diff 9 choices state3419 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3419 ?_ 20 state3419 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3419 ?_
  · intro b hb
    simp [boundary3419] at hb
  · decide
def state3426 : MaskPartial ℕ := ⟨[(some (0, 1), 18), (some (0, 0), 4), (some (0, 4), 3), (none, 0)], 83922954, 8675856⟩
def boundary3426 : List Boundary := []
def cert3426 : SearchTree := .node [(19, .node [])]
set_option maxRecDepth 10000 in
theorem tree3426 : encodedSearch all diff 9 choices state3426 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3426 ?_ 20 state3426 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3426 ?_
  · intro b hb
    simp [boundary3426] at hb
  · decide
def state3432 : MaskPartial ℕ := ⟨[(some (0, 1), 19), (some (0, 0), 4), (some (0, 4), 3), (none, 0)], 83953674, 8950032⟩
def boundary3432 : List Boundary := []
def cert3432 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree3432 : encodedSearch all diff 9 choices state3432 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3432 ?_ 20 state3432 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3432 ?_
  · intro b hb
    simp [boundary3432] at hb
  · decide
def state3440 : MaskPartial ℕ := ⟨[(some (0, 1), 20), (some (0, 0), 4), (some (0, 4), 3), (none, 0)], 84018186, 9504912⟩
def boundary3440 : List Boundary := []
def cert3440 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree3440 : encodedSearch all diff 9 choices state3440 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3440 ?_ 20 state3440 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3440 ?_
  · intro b hb
    simp [boundary3440] at hb
  · decide
def state3446 : MaskPartial ℕ := ⟨[(some (0, 1), 21), (some (0, 0), 4), (some (0, 4), 3), (none, 0)], 84148746, 10617936⟩
def boundary3446 : List Boundary := []
def cert3446 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree3446 : encodedSearch all diff 9 choices state3446 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3446 ?_ 20 state3446 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3446 ?_
  · intro b hb
    simp [boundary3446] at hb
  · decide
def state3454 : MaskPartial ℕ := ⟨[(some (0, 1), 22), (some (0, 0), 4), (some (0, 4), 3), (none, 0)], 84410634, 12845616⟩
def boundary3454 : List Boundary := []
def cert3454 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree3454 : encodedSearch all diff 9 choices state3454 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3454 ?_ 20 state3454 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3454 ?_
  · intro b hb
    simp [boundary3454] at hb
  · decide
def state3459 : MaskPartial ℕ := ⟨[(some (0, 1), 23), (some (0, 0), 4), (some (0, 4), 3), (none, 0)], 84934794, 8913168⟩
def boundary3459 : List Boundary := []
def cert3459 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree3459 : encodedSearch all diff 9 choices state3459 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3459 ?_ 20 state3459 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3459 ?_
  · intro b hb
    simp [boundary3459] at hb
  · decide
def state3463 : MaskPartial ℕ := ⟨[(some (0, 1), 25), (some (0, 0), 4), (some (0, 4), 3), (none, 0)], 88080426, 44040276⟩
def boundary3463 : List Boundary := []
def cert3463 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree3463 : encodedSearch all diff 9 choices state3463 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3463 ?_ 20 state3463 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3463 ?_
  · intro b hb
    simp [boundary3463] at hb
  · decide
end E34C.Mixed27

namespace E34C.Mixed27
def state3464 : MaskPartial ℕ := ⟨[(some (0, 0), 4), (some (0, 4), 3), (none, 0)], 83886090, 8388624⟩
def boundary3464 : List Boundary := [(state3419, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3426, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3432, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3440, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3446, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3454, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3459, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3463, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert3464 : SearchTree := .node [(2, .node [(5, .node []), (7, .node [])]), (6, .node [(5, .node []), (7, .node []), (9, .node [])]), (8, .node [(7, .node [(9, .node [])]), (9, .node [(7, .node [])])]), (9, .node [(7, .node [])]), (10, .node []), (11, .node []), (12, .node []), (13, .node []), (14, .node []), (16, .hole 0), (18, .hole 1), (19, .hole 2), (20, .hole 3), (21, .hole 4), (22, .hole 5), (23, .hole 6), (25, .hole 7)]
set_option maxRecDepth 10000 in
theorem tree3464 : encodedSearch all diff 9 choices state3464 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3464 ?_ 20 state3464 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3464 ?_
  · intro b hb
    simp only [boundary3464, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3419
    · exact tree3426
    · exact tree3432
    · exact tree3440
    · exact tree3446
    · exact tree3454
    · exact tree3459
    · exact tree3463
  · decide
def state3543 : MaskPartial ℕ := ⟨[(some (0, 1), 17), (some (0, 0), 5), (some (0, 4), 3), (none, 0)], 50356236, 4363296⟩
def boundary3543 : List Boundary := []
def cert3543 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree3543 : encodedSearch all diff 9 choices state3543 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3543 ?_ 20 state3543 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3543 ?_
  · intro b hb
    simp [boundary3543] at hb
  · decide
def state3550 : MaskPartial ℕ := ⟨[(some (0, 1), 18), (some (0, 0), 5), (some (0, 4), 3), (none, 0)], 50368524, 4481568⟩
def boundary3550 : List Boundary := []
def cert3550 : SearchTree := .node [(20, .node [])]
set_option maxRecDepth 10000 in
theorem tree3550 : encodedSearch all diff 9 choices state3550 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3550 ?_ 20 state3550 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3550 ?_
  · intro b hb
    simp [boundary3550] at hb
  · decide
def state3557 : MaskPartial ℕ := ⟨[(some (0, 1), 19), (some (0, 0), 5), (some (0, 4), 3), (none, 0)], 50399244, 4743456⟩
def boundary3557 : List Boundary := []
def cert3557 : SearchTree := .node [(8, .node [])]
set_option maxRecDepth 10000 in
theorem tree3557 : encodedSearch all diff 9 choices state3557 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3557 ?_ 20 state3557 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3557 ?_
  · intro b hb
    simp [boundary3557] at hb
  · decide
def state3563 : MaskPartial ℕ := ⟨[(some (0, 1), 20), (some (0, 0), 5), (some (0, 4), 3), (none, 0)], 50463756, 5279904⟩
def boundary3563 : List Boundary := []
def cert3563 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree3563 : encodedSearch all diff 9 choices state3563 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3563 ?_ 20 state3563 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3563 ?_
  · intro b hb
    simp [boundary3563] at hb
  · decide
def state3570 : MaskPartial ℕ := ⟨[(some (0, 1), 21), (some (0, 0), 5), (some (0, 4), 3), (none, 0)], 50594316, 6359136⟩
def boundary3570 : List Boundary := []
def cert3570 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree3570 : encodedSearch all diff 9 choices state3570 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3570 ?_ 20 state3570 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3570 ?_
  · intro b hb
    simp [boundary3570] at hb
  · decide
def state3575 : MaskPartial ℕ := ⟨[(some (0, 1), 22), (some (0, 0), 5), (some (0, 4), 3), (none, 0)], 50856204, 4326432⟩
def boundary3575 : List Boundary := []
def cert3575 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree3575 : encodedSearch all diff 9 choices state3575 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3575 ?_ 20 state3575 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3575 ?_
  · intro b hb
    simp [boundary3575] at hb
  · decide
def state3580 : MaskPartial ℕ := ⟨[(some (0, 1), 23), (some (0, 0), 5), (some (0, 4), 3), (none, 0)], 51380364, 12845616⟩
def boundary3580 : List Boundary := []
def cert3580 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree3580 : encodedSearch all diff 9 choices state3580 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3580 ?_ 20 state3580 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3580 ?_
  · intro b hb
    simp [boundary3580] at hb
  · decide
def state3584 : MaskPartial ℕ := ⟨[(some (0, 1), 26), (some (0, 0), 5), (some (0, 4), 3), (none, 0)], 58720284, 73400418⟩
def boundary3584 : List Boundary := []
def cert3584 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree3584 : encodedSearch all diff 9 choices state3584 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3584 ?_ 20 state3584 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3584 ?_
  · intro b hb
    simp [boundary3584] at hb
  · decide
end E34C.Mixed27
