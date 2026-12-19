import Mixed4x4x2CertPart16Bundle

namespace E34C.Mixed4x4x2
def state4958 : MaskPartial ℕ := ⟨[(some (0, 1), 16), (some (0, 0), 8), (some (0, 4), 4), (none, 0)], 269488144, 16843008⟩
def boundary4958 : List Boundary := []
def cert4958 : SearchTree := .node [(1, .node [(5, .node [])]), (2, .node [(6, .node [])])]
set_option maxRecDepth 10000 in
theorem tree4958 : encodedSearch all diff 19 choices state4958 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary4958 ?_ 20 state4958 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert4958 ?_
  · intro b hb
    simp [boundary4958] at hb
  · decide
def state5169 : MaskPartial ℕ := ⟨[(some (0, 2), 20), (some (0, 1), 24), (some (0, 0), 8), (some (0, 4), 4), (none, 0)], 268439568, 17891584⟩
def boundary5169 : List Boundary := []
def cert5169 : SearchTree := .node [(1, .node [(9, .node []), (21, .node []), (25, .node [])]), (2, .node [])]
set_option maxRecDepth 10000 in
theorem tree5169 : encodedSearch all diff 19 choices state5169 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary5169 ?_ 20 state5169 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert5169 ?_
  · intro b hb
    simp [boundary5169] at hb
  · decide
def state5170 : MaskPartial ℕ := ⟨[(some (0, 1), 24), (some (0, 0), 8), (some (0, 4), 4), (none, 0)], 268439568, 16843008⟩
def boundary5170 : List Boundary := [(state5169, [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert5170 : SearchTree := .node [(1, .node [(5, .node []), (20, .node [(9, .node []), (21, .node []), (25, .node [])]), (21, .node [])]), (2, .node [(6, .node []), (20, .node []), (22, .node [])]), (9, .node [(13, .node []), (29, .node [])]), (10, .node [(14, .node []), (30, .node [])]), (20, .hole 0)]
set_option maxRecDepth 10000 in
theorem tree5170 : encodedSearch all diff 19 choices state5170 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary5170 ?_ 20 state5170 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert5170 ?_
  · intro b hb
    simp only [boundary5170, List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5169
  · decide
end E34C.Mixed4x4x2

namespace E34C.Mixed4x4x2
def state5171 : MaskPartial ℕ := ⟨[(some (0, 0), 8), (some (0, 4), 4), (none, 0)], 268439568, 16777472⟩
def boundary5171 : List Boundary := [(state4924, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state4958, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state5170, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert5171 : SearchTree := .node [(1, .node [(2, .node []), (13, .node [(29, .node [(16, .node []), (21, .node []), (28, .node [])])]), (20, .node []), (21, .node []), (29, .node [(13, .node [(16, .node []), (21, .node []), (28, .node [])])])]), (9, .hole 0), (10, .node [(22, .node [])]), (16, .hole 1), (24, .hole 2)]
set_option maxRecDepth 10000 in
theorem tree5171 : encodedSearch all diff 19 choices state5171 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary5171 ?_ 20 state5171 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert5171 ?_
  · intro b hb
    simp only [boundary5171, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree4924
    · exact tree4958
    · exact tree5170
  · decide
def state5236 : MaskPartial ℕ := ⟨[(some (0, 4), 4), (none, 0)], 16, 0⟩
def boundary5236 : List Boundary := [(state4680, [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state5171, [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert5236 : SearchTree := .node [(1, .hole 0), (8, .hole 1), (16, .node [(1, .node [(2, .node [(6, .node []), (21, .node []), (23, .node [])]), (21, .node [(2, .node [])])]), (8, .node [(1, .node [(5, .node [])]), (2, .node [(6, .node [])])])])]
set_option maxRecDepth 10000 in
theorem tree5236 : encodedSearch all diff 19 choices state5236 [some (0, 0), some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary5236 ?_ 20 state5236 [some (0, 0), some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert5236 ?_
  · intro b hb
    simp only [boundary5236, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree4680
    · exact tree5171
  · decide
def state5237 : MaskPartial ℕ := ⟨[(none, 0)], 0, 0⟩
def boundary5237 : List Boundary := [(state1272, [some (0, 0), some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state4444, [some (0, 0), some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state5236, [some (0, 0), some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert5237 : SearchTree := .node [(1, .hole 0), (2, .hole 1), (4, .hole 2)]
set_option maxRecDepth 10000 in
theorem tree5237 : encodedSearch all diff 19 choices state5237 [some (0, 4), some (0, 0), some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary5237 ?_ 20 state5237 [some (0, 4), some (0, 0), some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert5237 ?_
  · intro b hb
    simp only [boundary5237, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree1272
    · exact tree4444
    · exact tree5236
  · decide
end E34C.Mixed4x4x2
