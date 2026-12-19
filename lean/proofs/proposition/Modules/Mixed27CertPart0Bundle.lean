import Mixed27Base

namespace E34C.Mixed27
def state122 : MaskPartial ℕ := ⟨[(some (0, 2), 22), (some (0, 1), 8), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 68182146, 40370532⟩
def boundary122 : List Boundary := []
def cert122 : SearchTree := .node [(9, .node [(13, .node [(6, .node [])]), (20, .node [(6, .node []), (19, .node [])]), (26, .node [(6, .node []), (12, .node [])])])]
set_option maxRecDepth 10000 in
theorem tree122 : encodedSearch all diff 9 choices state122 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary122 ?_ 20 state122 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert122 ?_
  · intro b hb
    simp [boundary122] at hb
  · decide
def state125 : MaskPartial ℕ := ⟨[(some (0, 1), 8), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 68157570, 36176196⟩
def boundary125 : List Boundary := [(state122, [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert125 : SearchTree := .node [(5, .node []), (9, .node [(22, .node [(13, .node [(6, .node [])]), (20, .node [(6, .node []), (19, .node [])]), (26, .node [(6, .node []), (12, .node [])])])]), (22, .hole 0)]
set_option maxRecDepth 10000 in
theorem tree125 : encodedSearch all diff 9 choices state125 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary125 ?_ 20 state125 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert125 ?_
  · intro b hb
    simp only [boundary125, List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree122
  · decide
def state154 : MaskPartial ℕ := ⟨[(some (0, 1), 10), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 67371522, 34211076⟩
def boundary154 : List Boundary := []
def cert154 : SearchTree := .node [(3, .node []), (11, .node [])]
set_option maxRecDepth 10000 in
theorem tree154 : encodedSearch all diff 9 choices state154 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary154 ?_ 20 state154 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert154 ?_
  · intro b hb
    simp [boundary154] at hb
  · decide
def state168 : MaskPartial ℕ := ⟨[(some (0, 1), 11), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 67240962, 33884676⟩
def boundary168 : List Boundary := []
def cert168 : SearchTree := .node [(3, .node []), (12, .node []), (21, .node [])]
set_option maxRecDepth 10000 in
theorem tree168 : encodedSearch all diff 9 choices state168 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary168 ?_ 20 state168 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert168 ?_
  · intro b hb
    simp [boundary168] at hb
  · decide
def state183 : MaskPartial ℕ := ⟨[(some (0, 1), 12), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 67176450, 33723396⟩
def boundary183 : List Boundary := []
def cert183 : SearchTree := .node [(3, .node []), (7, .node []), (13, .node []), (18, .node []), (23, .node [])]
set_option maxRecDepth 10000 in
theorem tree183 : encodedSearch all diff 9 choices state183 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary183 ?_ 20 state183 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert183 ?_
  · intro b hb
    simp [boundary183] at hb
  · decide
def state199 : MaskPartial ℕ := ⟨[(some (0, 1), 13), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 67145730, 33646596⟩
def boundary199 : List Boundary := []
def cert199 : SearchTree := .node [(3, .node []), (14, .node [])]
set_option maxRecDepth 10000 in
theorem tree199 : encodedSearch all diff 9 choices state199 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary199 ?_ 20 state199 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert199 ?_
  · intro b hb
    simp [boundary199] at hb
  · decide
end E34C.Mixed27

namespace E34C.Mixed27
def state227 : MaskPartial ℕ := ⟨[(some (0, 1), 17), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 67176450, 33723396⟩
def boundary227 : List Boundary := []
def cert227 : SearchTree := .node [(3, .node []), (18, .node []), (23, .node [])]
set_option maxRecDepth 10000 in
theorem tree227 : encodedSearch all diff 9 choices state227 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary227 ?_ 20 state227 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert227 ?_
  · intro b hb
    simp [boundary227] at hb
  · decide
def state244 : MaskPartial ℕ := ⟨[(some (0, 1), 18), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 67240962, 33884676⟩
def boundary244 : List Boundary := []
def cert244 : SearchTree := .node [(3, .node []), (12, .node []), (19, .node [])]
set_option maxRecDepth 10000 in
theorem tree244 : encodedSearch all diff 9 choices state244 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary244 ?_ 20 state244 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert244 ?_
  · intro b hb
    simp [boundary244] at hb
  · decide
def state258 : MaskPartial ℕ := ⟨[(some (0, 1), 19), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 67371522, 34211076⟩
def boundary258 : List Boundary := []
def cert258 : SearchTree := .node [(3, .node []), (20, .node [])]
set_option maxRecDepth 10000 in
theorem tree258 : encodedSearch all diff 9 choices state258 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary258 ?_ 20 state258 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert258 ?_
  · intro b hb
    simp [boundary258] at hb
  · decide
def state272 : MaskPartial ℕ := ⟨[(some (0, 1), 20), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 67633410, 34865796⟩
def boundary272 : List Boundary := []
def cert272 : SearchTree := .node [(3, .node []), (12, .node []), (21, .node [])]
set_option maxRecDepth 10000 in
theorem tree272 : encodedSearch all diff 9 choices state272 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary272 ?_ 20 state272 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert272 ?_
  · intro b hb
    simp [boundary272] at hb
  · decide
def state288 : MaskPartial ℕ := ⟨[(some (0, 1), 21), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 68157570, 36176196⟩
def boundary288 : List Boundary := []
def cert288 : SearchTree := .node [(3, .node []), (14, .node []), (22, .node [])]
set_option maxRecDepth 10000 in
theorem tree288 : encodedSearch all diff 9 choices state288 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary288 ?_ 20 state288 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert288 ?_
  · intro b hb
    simp [boundary288] at hb
  · decide
def state303 : MaskPartial ℕ := ⟨[(some (0, 1), 22), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 69206082, 38797476⟩
def boundary303 : List Boundary := []
def cert303 : SearchTree := .node [(8, .node []), (16, .node []), (23, .node [])]
set_option maxRecDepth 10000 in
theorem tree303 : encodedSearch all diff 9 choices state303 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary303 ?_ 20 state303 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert303 ?_
  · intro b hb
    simp [boundary303] at hb
  · decide
def state341 : MaskPartial ℕ := ⟨[(some (0, 1), 23), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 71303202, 44040276⟩
def boundary341 : List Boundary := []
def cert341 : SearchTree := .node [(7, .node [(18, .node [(11, .node []), (16, .node [])])]), (18, .node [(7, .node [(11, .node []), (16, .node [])])]), (24, .node [])]
set_option maxRecDepth 10000 in
theorem tree341 : encodedSearch all diff 9 choices state341 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary341 ?_ 20 state341 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert341 ?_
  · intro b hb
    simp [boundary341] at hb
  · decide
def state359 : MaskPartial ℕ := ⟨[(some (0, 1), 24), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 75497490, 54525996⟩
def boundary359 : List Boundary := []
def cert359 : SearchTree := .node [(3, .node []), (6, .node []), (25, .node [])]
set_option maxRecDepth 10000 in
theorem tree359 : encodedSearch all diff 9 choices state359 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary359 ?_ 20 state359 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert359 ?_
  · intro b hb
    simp [boundary359] at hb
  · decide
def state376 : MaskPartial ℕ := ⟨[(some (0, 1), 25), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 83886090, 41943060⟩
def boundary376 : List Boundary := []
def cert376 : SearchTree := .node [(5, .node []), (22, .node [])]
set_option maxRecDepth 10000 in
theorem tree376 : encodedSearch all diff 9 choices state376 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary376 ?_ 20 state376 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert376 ?_
  · intro b hb
    simp [boundary376] at hb
  · decide
end E34C.Mixed27

namespace E34C.Mixed27
def state377 : MaskPartial ℕ := ⟨[(some (0, 0), 2), (some (0, 4), 1), (none, 0)], 67108866, 33554436⟩
def boundary377 : List Boundary := [(state125, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state154, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state168, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state183, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state199, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state227, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state244, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state258, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state272, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state288, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state303, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state341, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state359, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state376, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert377 : SearchTree := .node [(4, .node [(5, .node []), (7, .node []), (17, .node [])]), (5, .node [(6, .node []), (25, .node [])]), (6, .node [(7, .node []), (24, .node [])]), (7, .node [(3, .node []), (8, .node []), (18, .node []), (23, .node [])]), (8, .hole 0), (9, .node [(10, .node [])]), (10, .hole 1), (11, .hole 2), (12, .hole 3), (13, .hole 4), (16, .node [(17, .node [])]), (17, .hole 5), (18, .hole 6), (19, .hole 7), (20, .hole 8), (21, .hole 9), (22, .hole 10), (23, .hole 11), (24, .hole 12), (25, .hole 13)]
set_option maxRecDepth 10000 in
theorem tree377 : encodedSearch all diff 9 choices state377 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary377 ?_ 20 state377 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert377 ?_
  · intro b hb
    simp only [boundary377, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree125
    · exact tree154
    · exact tree168
    · exact tree183
    · exact tree199
    · exact tree227
    · exact tree244
    · exact tree258
    · exact tree272
    · exact tree288
    · exact tree303
    · exact tree341
    · exact tree359
    · exact tree376
  · decide
def state476 : MaskPartial ℕ := ⟨[(some (0, 1), 15), (some (0, 0), 3), (some (0, 4), 1), (none, 0)], 100687878, 16814088⟩
def boundary476 : List Boundary := []
def cert476 : SearchTree := .node [(4, .node []), (16, .node [(17, .node [(25, .node [(11, .node []), (12, .node [(24, .node [])]), (24, .node [(12, .node [])])])])]), (17, .node [(16, .node [(25, .node [(11, .node []), (12, .node [(24, .node [])]), (24, .node [(12, .node [])])])])])]
set_option maxRecDepth 10000 in
theorem tree476 : encodedSearch all diff 9 choices state476 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary476 ?_ 20 state476 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert476 ?_
  · intro b hb
    simp [boundary476] at hb
  · decide
def state494 : MaskPartial ℕ := ⟨[(some (0, 1), 18), (some (0, 0), 3), (some (0, 4), 1), (none, 0)], 100795398, 17076744⟩
def boundary494 : List Boundary := []
def cert494 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree494 : encodedSearch all diff 9 choices state494 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary494 ?_ 20 state494 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert494 ?_
  · intro b hb
    simp [boundary494] at hb
  · decide
end E34C.Mixed27

namespace E34C.Mixed27
def state502 : MaskPartial ℕ := ⟨[(some (0, 1), 19), (some (0, 0), 3), (some (0, 4), 1), (none, 0)], 100925958, 17369352⟩
def boundary502 : List Boundary := []
def cert502 : SearchTree := .node [(21, .node [])]
set_option maxRecDepth 10000 in
theorem tree502 : encodedSearch all diff 9 choices state502 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary502 ?_ 20 state502 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert502 ?_
  · intro b hb
    simp [boundary502] at hb
  · decide
def state511 : MaskPartial ℕ := ⟨[(some (0, 1), 20), (some (0, 0), 3), (some (0, 4), 1), (none, 0)], 101187846, 17958024⟩
def boundary511 : List Boundary := []
def cert511 : SearchTree := .node [(11, .node [])]
set_option maxRecDepth 10000 in
theorem tree511 : encodedSearch all diff 9 choices state511 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary511 ?_ 20 state511 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert511 ?_
  · intro b hb
    simp [boundary511] at hb
  · decide
def state519 : MaskPartial ℕ := ⟨[(some (0, 1), 21), (some (0, 0), 3), (some (0, 4), 1), (none, 0)], 101712006, 19137096⟩
def boundary519 : List Boundary := []
def cert519 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree519 : encodedSearch all diff 9 choices state519 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary519 ?_ 20 state519 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert519 ?_
  · intro b hb
    simp [boundary519] at hb
  · decide
def state528 : MaskPartial ℕ := ⟨[(some (0, 1), 22), (some (0, 0), 3), (some (0, 4), 1), (none, 0)], 102760518, 21496104⟩
def boundary528 : List Boundary := []
def cert528 : SearchTree := .node [(24, .node [])]
set_option maxRecDepth 10000 in
theorem tree528 : encodedSearch all diff 9 choices state528 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary528 ?_ 20 state528 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert528 ?_
  · intro b hb
    simp [boundary528] at hb
  · decide
def state535 : MaskPartial ℕ := ⟨[(some (0, 1), 23), (some (0, 0), 3), (some (0, 4), 1), (none, 0)], 104857638, 26214552⟩
def boundary535 : List Boundary := []
def cert535 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree535 : encodedSearch all diff 9 choices state535 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary535 ?_ 20 state535 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert535 ?_
  · intro b hb
    simp [boundary535] at hb
  · decide
def state539 : MaskPartial ℕ := ⟨[(some (0, 1), 24), (some (0, 0), 3), (some (0, 4), 1), (none, 0)], 109051926, 18874440⟩
def boundary539 : List Boundary := []
def cert539 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree539 : encodedSearch all diff 9 choices state539 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary539 ?_ 20 state539 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert539 ?_
  · intro b hb
    simp [boundary539] at hb
  · decide
def state540 : MaskPartial ℕ := ⟨[(some (0, 0), 3), (some (0, 4), 1), (none, 0)], 100663302, 16777224⟩
def boundary540 : List Boundary := [(state476, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state494, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state502, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state511, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state519, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state528, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state535, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state539, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert540 : SearchTree := .node [(6, .node [(4, .node []), (7, .node []), (8, .node [])]), (7, .node [(5, .node []), (9, .node [])]), (8, .node []), (9, .node []), (10, .node [(12, .node [])]), (11, .node [(20, .node [])]), (12, .node []), (13, .node []), (15, .hole 0), (16, .node [(4, .node []), (18, .node [])]), (17, .node []), (18, .hole 1), (19, .hole 2), (20, .hole 3), (21, .hole 4), (22, .hole 5), (23, .hole 6), (24, .hole 7)]
set_option maxRecDepth 10000 in
theorem tree540 : encodedSearch all diff 9 choices state540 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary540 ?_ 20 state540 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert540 ?_
  · intro b hb
    simp only [boundary540, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree476
    · exact tree494
    · exact tree502
    · exact tree511
    · exact tree519
    · exact tree528
    · exact tree535
    · exact tree539
  · decide
def state629 : MaskPartial ℕ := ⟨[(some (0, 1), 20), (some (0, 0), 4), (some (0, 4), 1), (none, 0)], 84410634, 9504912⟩
def boundary629 : List Boundary := []
def cert629 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree629 : encodedSearch all diff 9 choices state629 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary629 ?_ 20 state629 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert629 ?_
  · intro b hb
    simp [boundary629] at hb
  · decide
def state633 : MaskPartial ℕ := ⟨[(some (0, 1), 21), (some (0, 0), 4), (some (0, 4), 1), (none, 0)], 84934794, 10617936⟩
def boundary633 : List Boundary := []
def cert633 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree633 : encodedSearch all diff 9 choices state633 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary633 ?_ 20 state633 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert633 ?_
  · intro b hb
    simp [boundary633] at hb
  · decide
def state638 : MaskPartial ℕ := ⟨[(some (0, 1), 22), (some (0, 0), 4), (some (0, 4), 1), (none, 0)], 85983306, 12845616⟩
def boundary638 : List Boundary := []
def cert638 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree638 : encodedSearch all diff 9 choices state638 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary638 ?_ 20 state638 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert638 ?_
  · intro b hb
    simp [boundary638] at hb
  · decide
def state643 : MaskPartial ℕ := ⟨[(some (0, 1), 23), (some (0, 0), 4), (some (0, 4), 1), (none, 0)], 88080426, 8913168⟩
def boundary643 : List Boundary := []
def cert643 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree643 : encodedSearch all diff 9 choices state643 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary643 ?_ 20 state643 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert643 ?_
  · intro b hb
    simp [boundary643] at hb
  · decide
def state658 : MaskPartial ℕ := ⟨[(some (0, 1), 25), (some (0, 0), 4), (some (0, 4), 1), (none, 0)], 83886090, 44040276⟩
def boundary658 : List Boundary := []
def cert658 : SearchTree := .node [(5, .node []), (7, .node []), (22, .node [])]
set_option maxRecDepth 10000 in
theorem tree658 : encodedSearch all diff 9 choices state658 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary658 ?_ 20 state658 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert658 ?_
  · intro b hb
    simp [boundary658] at hb
  · decide
end E34C.Mixed27
