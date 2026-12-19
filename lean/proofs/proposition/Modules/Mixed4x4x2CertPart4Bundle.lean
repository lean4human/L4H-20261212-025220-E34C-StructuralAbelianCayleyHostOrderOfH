import Mixed4x4x2CertPart0Bundle

namespace E34C.Mixed4x4x2
def state1077 : MaskPartial ℕ := ⟨[(some (0, 0), 4), (some (0, 4), 1), (none, 0)], 34, 16⟩
def boundary1077 : List Boundary := [(state1055, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1076, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert1077 : SearchTree := .node [(2, .node [(8, .node []), (16, .node [(17, .node [])]), (17, .node [(16, .node [])])]), (8, .node [(13, .node [(29, .node [(16, .node []), (21, .node []), (25, .node [])])]), (17, .node []), (21, .node []), (29, .node [(13, .node [(16, .node []), (21, .node []), (25, .node [])])])]), (16, .hole 0), (17, .hole 1)]
set_option maxRecDepth 10000 in
theorem tree1077 : encodedSearch all diff 19 choices state1077 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary1077 ?_ 20 state1077 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1077 ?_
  · intro b hb
    simp only [boundary1077, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree1055
    · exact tree1076
  · decide
def state1270 : MaskPartial ℕ := ⟨[(some (0, 1), 17), (some (0, 0), 5), (some (0, 4), 1), (none, 0)], 65554, 1179680⟩
def boundary1270 : List Boundary := []
def cert1270 : SearchTree := .node [(10, .node [(11, .node []), (31, .node [])]), (21, .node [])]
set_option maxRecDepth 10000 in
theorem tree1270 : encodedSearch all diff 19 choices state1270 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary1270 ?_ 20 state1270 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1270 ?_
  · intro b hb
    simp [boundary1270] at hb
  · decide
end E34C.Mixed4x4x2

namespace E34C.Mixed4x4x2
def state1271 : MaskPartial ℕ := ⟨[(some (0, 0), 5), (some (0, 4), 1), (none, 0)], 18, 32⟩
def boundary1271 : List Boundary := [(state1270, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert1271 : SearchTree := .node [(8, .node [(10, .node []), (12, .node [(28, .node [(16, .node []), (20, .node []), (25, .node [])])]), (17, .node []), (20, .node []), (28, .node [(12, .node [(16, .node []), (20, .node []), (25, .node [])])])]), (16, .node [(10, .node [(11, .node []), (30, .node [])]), (20, .node [])]), (17, .hole 0)]
set_option maxRecDepth 10000 in
theorem tree1271 : encodedSearch all diff 19 choices state1271 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary1271 ?_ 20 state1271 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1271 ?_
  · intro b hb
    simp only [boundary1271, List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1270
  · decide
def state1272 : MaskPartial ℕ := ⟨[(some (0, 4), 1), (none, 0)], 2, 0⟩
def boundary1272 : List Boundary := [(state954, [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1077, [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1271, [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert1272 : SearchTree := .node [(2, .hole 0), (4, .hole 1), (5, .hole 2)]
set_option maxRecDepth 10000 in
theorem tree1272 : encodedSearch all diff 19 choices state1272 [some (0, 0), some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary1272 ?_ 20 state1272 [some (0, 0), some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1272 ?_
  · intro b hb
    simp only [boundary1272, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree954
    · exact tree1077
    · exact tree1271
  · decide
def state1450 : MaskPartial ℕ := ⟨[(some (0, 1), 8), (some (0, 0), 1), (some (0, 4), 2), (none, 0)], 67125452, 50332418⟩
def boundary1450 : List Boundary := []
def cert1450 : SearchTree := .node [(12, .node []), (13, .node []), (15, .node [])]
set_option maxRecDepth 10000 in
theorem tree1450 : encodedSearch all diff 19 choices state1450 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary1450 ?_ 20 state1450 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1450 ?_
  · intro b hb
    simp [boundary1450] at hb
  · decide
def state1512 : MaskPartial ℕ := ⟨[(some (0, 1), 16), (some (0, 0), 1), (some (0, 4), 2), (none, 0)], 4456652, 196610⟩
def boundary1512 : List Boundary := []
def cert1512 : SearchTree := .node [(19, .node [(21, .node []), (23, .node [])]), (21, .node [(19, .node []), (23, .node [])]), (23, .node [(19, .node []), (21, .node [])])]
set_option maxRecDepth 10000 in
theorem tree1512 : encodedSearch all diff 19 choices state1512 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary1512 ?_ 20 state1512 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1512 ?_
  · intro b hb
    simp [boundary1512] at hb
  · decide
end E34C.Mixed4x4x2

namespace E34C.Mixed4x4x2
def state1601 : MaskPartial ℕ := ⟨[(some (0, 1), 17), (some (0, 0), 1), (some (0, 4), 2), (none, 0)], 8913100, 196610⟩
def boundary1601 : List Boundary := []
def cert1601 : SearchTree := .node [(8, .node []), (18, .node [(20, .node []), (22, .node [])]), (20, .node [(18, .node []), (22, .node [])]), (22, .node [(18, .node []), (20, .node [])])]
set_option maxRecDepth 10000 in
theorem tree1601 : encodedSearch all diff 19 choices state1601 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary1601 ?_ 20 state1601 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1601 ?_
  · intro b hb
    simp [boundary1601] at hb
  · decide
def state1661 : MaskPartial ℕ := ⟨[(some (0, 1), 18), (some (0, 0), 1), (some (0, 4), 2), (none, 0)], 65740, 13369346⟩
def boundary1661 : List Boundary := []
def cert1661 : SearchTree := .node [(17, .node [(20, .node []), (21, .node [])]), (20, .node [(17, .node [])]), (21, .node [(17, .node [])])]
set_option maxRecDepth 10000 in
theorem tree1661 : encodedSearch all diff 19 choices state1661 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary1661 ?_ 20 state1661 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1661 ?_
  · intro b hb
    simp [boundary1661] at hb
  · decide
def state1691 : MaskPartial ℕ := ⟨[(some (0, 1), 19), (some (0, 0), 1), (some (0, 4), 2), (none, 0)], 131276, 13369346⟩
def boundary1691 : List Boundary := []
def cert1691 : SearchTree := .node [(16, .node [(20, .node []), (21, .node [])]), (20, .node [(16, .node [])]), (21, .node [(16, .node [])])]
set_option maxRecDepth 10000 in
theorem tree1691 : encodedSearch all diff 19 choices state1691 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary1691 ?_ 20 state1691 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1691 ?_
  · intro b hb
    simp [boundary1691] at hb
  · decide
end E34C.Mixed4x4x2

namespace E34C.Mixed4x4x2
def state1692 : MaskPartial ℕ := ⟨[(some (0, 0), 1), (some (0, 4), 2), (none, 0)], 204, 2⟩
def boundary1692 : List Boundary := [(state1450, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1512, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1601, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1661, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1691, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert1692 : SearchTree := .node [(4, .node [(8, .node []), (16, .node []), (17, .node [])]), (5, .node [(8, .node []), (16, .node [(18, .node []), (22, .node [])]), (17, .node [(19, .node []), (23, .node [])]), (18, .node [(16, .node []), (20, .node [])]), (19, .node [(17, .node []), (21, .node [])])]), (8, .hole 0), (16, .hole 1), (17, .hole 2), (18, .hole 3), (19, .hole 4)]
set_option maxRecDepth 10000 in
theorem tree1692 : encodedSearch all diff 19 choices state1692 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary1692 ?_ 20 state1692 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1692 ?_
  · intro b hb
    simp only [boundary1692, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree1450
    · exact tree1512
    · exact tree1601
    · exact tree1661
    · exact tree1691
  · decide
def state1890 : MaskPartial ℕ := ⟨[(some (0, 1), 7), (some (0, 0), 3), (some (0, 4), 2), (none, 0)], 102, 152⟩
def boundary1890 : List Boundary := []
def cert1890 : SearchTree := .node [(8, .node []), (16, .node [(18, .node []), (22, .node [])]), (17, .node [(19, .node []), (23, .node [])]), (18, .node [(16, .node []), (20, .node [])]), (19, .node [(17, .node []), (21, .node [])])]
set_option maxRecDepth 10000 in
theorem tree1890 : encodedSearch all diff 19 choices state1890 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary1890 ?_ 20 state1890 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1890 ?_
  · intro b hb
    simp [boundary1890] at hb
  · decide
end E34C.Mixed4x4x2
