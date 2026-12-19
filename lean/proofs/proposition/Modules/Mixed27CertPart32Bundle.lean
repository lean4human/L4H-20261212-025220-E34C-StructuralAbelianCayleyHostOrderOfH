import Mixed27CertPart28Bundle

namespace E34C.Mixed27
def state4076 : MaskPartial ℕ := ⟨[(some (0, 0), 18), (some (0, 4), 3), (none, 0)], 16814088, 262656⟩
def boundary4076 : List Boundary := []
def cert4076 : SearchTree := .node [(1, .node [(16, .node [])]), (2, .node [(17, .node [])]), (4, .node [(19, .node [])]), (5, .node [(20, .node [])]), (7, .node [(22, .node [])]), (8, .node [(13, .node []), (23, .node [])]), (9, .node [])]
set_option maxRecDepth 10000 in
theorem tree4076 : encodedSearch all diff 9 choices state4076 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary4076 ?_ 20 state4076 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert4076 ?_
  · intro b hb
    simp [boundary4076] at hb
  · decide
def state4120 : MaskPartial ℕ := ⟨[(some (0, 0), 21), (some (0, 4), 3), (none, 0)], 17039880, 2097216⟩
def boundary4120 : List Boundary := []
def cert4120 : SearchTree := .node [(1, .node []), (2, .node []), (4, .node []), (5, .node []), (6, .node []), (7, .node []), (8, .node [])]
set_option maxRecDepth 10000 in
theorem tree4120 : encodedSearch all diff 9 choices state4120 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary4120 ?_ 20 state4120 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert4120 ?_
  · intro b hb
    simp [boundary4120] at hb
  · decide
def state4121 : MaskPartial ℕ := ⟨[(some (0, 4), 3), (none, 0)], 16777224, 0⟩
def boundary4121 : List Boundary := [(state3199, [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3329, [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3464, [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3585, [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3692, [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3807, [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3927, [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state4030, [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state4076, [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state4120, [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert4121 : SearchTree := .node [(1, .hole 0), (2, .hole 1), (4, .hole 2), (5, .hole 3), (6, .hole 4), (7, .hole 5), (8, .hole 6), (9, .node [(1, .node [(7, .node [])]), (2, .node []), (4, .node [(7, .node [])]), (5, .node [(7, .node []), (8, .node []), (11, .node [])]), (7, .node []), (8, .node []), (18, .node [])]), (12, .hole 7), (18, .hole 8), (21, .hole 9)]
set_option maxRecDepth 10000 in
theorem tree4121 : encodedSearch all diff 9 choices state4121 [some (0, 0), some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary4121 ?_ 20 state4121 [some (0, 0), some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert4121 ?_
  · intro b hb
    simp only [boundary4121, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3199
    · exact tree3329
    · exact tree3464
    · exact tree3585
    · exact tree3692
    · exact tree3807
    · exact tree3927
    · exact tree4030
    · exact tree4076
    · exact tree4120
  · decide
def state4229 : MaskPartial ℕ := ⟨[(some (0, 1), 23), (some (0, 0), 1), (some (0, 4), 9), (none, 0)], 811776, 79691826⟩
def boundary4229 : List Boundary := []
def cert4229 : SearchTree := .node [(10, .node [])]
set_option maxRecDepth 10000 in
theorem tree4229 : encodedSearch all diff 9 choices state4229 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary4229 ?_ 20 state4229 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert4229 ?_
  · intro b hb
    simp [boundary4229] at hb
  · decide
def state4235 : MaskPartial ℕ := ⟨[(some (0, 1), 24), (some (0, 0), 1), (some (0, 4), 9), (none, 0)], 824064, 92274714⟩
def boundary4235 : List Boundary := []
def cert4235 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree4235 : encodedSearch all diff 9 choices state4235 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary4235 ?_ 20 state4235 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert4235 ?_
  · intro b hb
    simp [boundary4235] at hb
  · decide
end E34C.Mixed27

namespace E34C.Mixed27
def state4241 : MaskPartial ℕ := ⟨[(some (0, 1), 25), (some (0, 0), 1), (some (0, 4), 9), (none, 0)], 854784, 117440526⟩
def boundary4241 : List Boundary := []
def cert4241 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree4241 : encodedSearch all diff 9 choices state4241 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary4241 ?_ 20 state4241 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert4241 ?_
  · intro b hb
    simp [boundary4241] at hb
  · decide
def state4246 : MaskPartial ℕ := ⟨[(some (0, 1), 26), (some (0, 0), 1), (some (0, 4), 9), (none, 0)], 919296, 100663302⟩
def boundary4246 : List Boundary := []
def cert4246 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree4246 : encodedSearch all diff 9 choices state4246 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary4246 ?_ 20 state4246 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert4246 ?_
  · intro b hb
    simp [boundary4246] at hb
  · decide
def state4247 : MaskPartial ℕ := ⟨[(some (0, 0), 1), (some (0, 4), 9), (none, 0)], 787200, 67108866⟩
def boundary4247 : List Boundary := [(state4229, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state4235, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state4241, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state4246, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert4247 : SearchTree := .node [(2, .node [(10, .node [])]), (3, .node []), (4, .node []), (6, .node []), (7, .node []), (11, .node [(20, .node [])]), (12, .node []), (13, .node []), (14, .node [(23, .node [])]), (15, .node []), (16, .node []), (17, .node [(10, .node []), (26, .node [])]), (21, .node []), (22, .node []), (23, .hole 0), (24, .hole 1), (25, .hole 2), (26, .hole 3)]
set_option maxRecDepth 10000 in
theorem tree4247 : encodedSearch all diff 9 choices state4247 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary4247 ?_ 20 state4247 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert4247 ?_
  · intro b hb
    simp only [boundary4247, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree4229
    · exact tree4235
    · exact tree4241
    · exact tree4246
  · decide
def state4347 : MaskPartial ℕ := ⟨[(some (0, 1), 21), (some (0, 0), 2), (some (0, 4), 9), (none, 0)], 1348224, 36176196⟩
def boundary4347 : List Boundary := []
def cert4347 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree4347 : encodedSearch all diff 9 choices state4347 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary4347 ?_ 20 state4347 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert4347 ?_
  · intro b hb
    simp [boundary4347] at hb
  · decide
def state4354 : MaskPartial ℕ := ⟨[(some (0, 1), 23), (some (0, 0), 2), (some (0, 4), 9), (none, 0)], 1335936, 44040276⟩
def boundary4354 : List Boundary := []
def cert4354 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree4354 : encodedSearch all diff 9 choices state4354 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary4354 ?_ 20 state4354 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert4354 ?_
  · intro b hb
    simp [boundary4354] at hb
  · decide
def state4360 : MaskPartial ℕ := ⟨[(some (0, 1), 24), (some (0, 0), 2), (some (0, 4), 9), (none, 0)], 1348224, 54525996⟩
def boundary4360 : List Boundary := []
def cert4360 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree4360 : encodedSearch all diff 9 choices state4360 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary4360 ?_ 20 state4360 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert4360 ?_
  · intro b hb
    simp [boundary4360] at hb
  · decide
def state4365 : MaskPartial ℕ := ⟨[(some (0, 1), 25), (some (0, 0), 2), (some (0, 4), 9), (none, 0)], 1378944, 41943060⟩
def boundary4365 : List Boundary := []
def cert4365 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree4365 : encodedSearch all diff 9 choices state4365 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary4365 ?_ 20 state4365 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert4365 ?_
  · intro b hb
    simp [boundary4365] at hb
  · decide
def state4372 : MaskPartial ℕ := ⟨[(some (0, 1), 26), (some (0, 0), 2), (some (0, 4), 9), (none, 0)], 1443456, 117440526⟩
def boundary4372 : List Boundary := []
def cert4372 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree4372 : encodedSearch all diff 9 choices state4372 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary4372 ?_ 20 state4372 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert4372 ?_
  · intro b hb
    simp [boundary4372] at hb
  · decide
end E34C.Mixed27

namespace E34C.Mixed27
def state4373 : MaskPartial ℕ := ⟨[(some (0, 0), 2), (some (0, 4), 9), (none, 0)], 1311360, 33554436⟩
def boundary4373 : List Boundary := [(state4347, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state4354, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state4360, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state4365, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state4372, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert4373 : SearchTree := .node [(1, .node [(10, .node [])]), (3, .node []), (4, .node [(11, .node [])]), (5, .node []), (6, .node []), (8, .node []), (10, .node [(11, .node [])]), (12, .node []), (13, .node [(22, .node [])]), (14, .node []), (15, .node []), (16, .node [(11, .node []), (25, .node [])]), (17, .node []), (21, .hole 0), (23, .hole 1), (24, .hole 2), (25, .hole 3), (26, .hole 4)]
set_option maxRecDepth 10000 in
theorem tree4373 : encodedSearch all diff 9 choices state4373 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary4373 ?_ 20 state4373 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert4373 ?_
  · intro b hb
    simp only [boundary4373, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree4347
    · exact tree4354
    · exact tree4360
    · exact tree4365
    · exact tree4372
  · decide
def state4474 : MaskPartial ℕ := ⟨[(some (0, 4), 9), (none, 0)], 262656, 0⟩
def boundary4474 : List Boundary := [(state4247, [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state4373, [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert4474 : SearchTree := .node [(1, .hole 0), (2, .hole 1), (3, .node [(1, .node []), (2, .node []), (4, .node []), (5, .node []), (7, .node []), (8, .node []), (15, .node [(24, .node [])])]), (6, .node [(1, .node []), (2, .node []), (4, .node []), (5, .node []), (7, .node []), (8, .node []), (12, .node [(15, .node [])])])]
set_option maxRecDepth 10000 in
theorem tree4474 : encodedSearch all diff 9 choices state4474 [some (0, 0), some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary4474 ?_ 20 state4474 [some (0, 0), some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert4474 ?_
  · intro b hb
    simp only [boundary4474, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree4247
    · exact tree4373
  · decide
def state4475 : MaskPartial ℕ := ⟨[(none, 0)], 0, 0⟩
def boundary4475 : List Boundary := [(state3059, [some (0, 0), some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state4121, [some (0, 0), some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state4474, [some (0, 0), some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert4475 : SearchTree := .node [(1, .hole 0), (3, .hole 1), (9, .hole 2)]
set_option maxRecDepth 10000 in
theorem tree4475 : encodedSearch all diff 9 choices state4475 [some (0, 4), some (0, 0), some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary4475 ?_ 20 state4475 [some (0, 4), some (0, 0), some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert4475 ?_
  · intro b hb
    simp only [boundary4475, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree3059
    · exact tree4121
    · exact tree4474
  · decide
end E34C.Mixed27
