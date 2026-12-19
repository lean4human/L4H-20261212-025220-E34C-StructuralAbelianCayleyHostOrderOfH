import Mixed4x4x2Base

namespace E34C.Mixed4x4x2
def state230 : MaskPartial ℕ := ⟨[(some (0, 2), 17), (some (0, 1), 6), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 8913034, 196692⟩
def boundary230 : List Boundary := []
def cert230 : SearchTree := .node [(5, .node [(19, .node []), (20, .node []), (23, .node [])]), (16, .node []), (20, .node [])]
set_option maxRecDepth 10000 in
theorem tree230 : encodedSearch all diff 19 choices state230 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary230 ?_ 20 state230 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert230 ?_
  · intro b hb
    simp [boundary230] at hb
  · decide
def state267 : MaskPartial ℕ := ⟨[(some (0, 2), 18), (some (0, 1), 6), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 1114250, 13369428⟩
def boundary267 : List Boundary := []
def cert267 : SearchTree := .node [(19, .node []), (23, .node [])]
set_option maxRecDepth 10000 in
theorem tree267 : encodedSearch all diff 19 choices state267 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary267 ?_ 20 state267 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert267 ?_
  · intro b hb
    simp [boundary267] at hb
  · decide
def state304 : MaskPartial ℕ := ⟨[(some (0, 2), 19), (some (0, 1), 6), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 2228362, 13369428⟩
def boundary304 : List Boundary := []
def cert304 : SearchTree := .node [(18, .node []), (22, .node [])]
set_option maxRecDepth 10000 in
theorem tree304 : encodedSearch all diff 19 choices state304 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary304 ?_ 20 state304 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert304 ?_
  · intro b hb
    simp [boundary304] at hb
  · decide
def state305 : MaskPartial ℕ := ⟨[(some (0, 1), 6), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 138, 84⟩
def boundary305 : List Boundary := [(state230, [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state267, [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state304, [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert305 : SearchTree := .node [(5, .node [(16, .node [(18, .node []), (21, .node []), (22, .node [])]), (17, .node [(19, .node []), (20, .node []), (23, .node [])])]), (8, .node []), (16, .node [(5, .node [(18, .node []), (21, .node []), (22, .node [])]), (17, .node []), (21, .node [])]), (17, .hole 0), (18, .hole 1), (19, .hole 2)]
set_option maxRecDepth 10000 in
theorem tree305 : encodedSearch all diff 19 choices state305 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary305 ?_ 20 state305 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert305 ?_
  · intro b hb
    simp only [boundary305, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree230
    · exact tree267
    · exact tree304
  · decide
end E34C.Mixed4x4x2

namespace E34C.Mixed4x4x2
def state430 : MaskPartial ℕ := ⟨[(some (0, 1), 16), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 131210, 4522052⟩
def boundary430 : List Boundary := []
def cert430 : SearchTree := .node [(5, .node []), (19, .node [(23, .node [(4, .node []), (7, .node []), (21, .node [])])]), (21, .node []), (23, .node [(19, .node [(4, .node []), (7, .node []), (21, .node [])])])]
set_option maxRecDepth 10000 in
theorem tree430 : encodedSearch all diff 19 choices state430 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary430 ?_ 20 state430 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert430 ?_
  · intro b hb
    simp [boundary430] at hb
  · decide
def state565 : MaskPartial ℕ := ⟨[(some (0, 1), 17), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 65674, 9044036⟩
def boundary565 : List Boundary := []
def cert565 : SearchTree := .node [(5, .node []), (10, .node []), (18, .node [(22, .node [(4, .node []), (7, .node []), (20, .node [])])]), (20, .node []), (22, .node [(18, .node [(4, .node []), (7, .node []), (20, .node [])])])]
set_option maxRecDepth 10000 in
theorem tree565 : encodedSearch all diff 19 choices state565 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary565 ?_ 20 state565 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert565 ?_
  · intro b hb
    simp [boundary565] at hb
  · decide
def state838 : MaskPartial ℕ := ⟨[(some (0, 2), 21), (some (0, 1), 18), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 8913034, 7667780⟩
def boundary838 : List Boundary := []
def cert838 : SearchTree := .node [(17, .node [(4, .node []), (7, .node []), (23, .node [])])]
set_option maxRecDepth 10000 in
theorem tree838 : encodedSearch all diff 19 choices state838 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary838 ?_ 20 state838 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert838 ?_
  · intro b hb
    simp [boundary838] at hb
  · decide
end E34C.Mixed4x4x2

namespace E34C.Mixed4x4x2
def state839 : MaskPartial ℕ := ⟨[(some (0, 1), 18), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 8913034, 4522052⟩
def boundary839 : List Boundary := [(state838, [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert839 : SearchTree := .node [(5, .node [(17, .node [(7, .node []), (20, .node []), (23, .node [])])]), (10, .node []), (17, .node [(5, .node [(7, .node []), (20, .node []), (23, .node [])]), (21, .node [(4, .node []), (7, .node []), (23, .node [])])]), (21, .hole 0)]
set_option maxRecDepth 10000 in
theorem tree839 : encodedSearch all diff 19 choices state839 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary839 ?_ 20 state839 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert839 ?_
  · intro b hb
    simp only [boundary839, List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree838
  · decide
def state952 : MaskPartial ℕ := ⟨[(some (0, 2), 20), (some (0, 1), 19), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 4456586, 12189764⟩
def boundary952 : List Boundary := []
def cert952 : SearchTree := .node [(16, .node [(4, .node []), (7, .node []), (22, .node [])])]
set_option maxRecDepth 10000 in
theorem tree952 : encodedSearch all diff 19 choices state952 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary952 ?_ 20 state952 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert952 ?_
  · intro b hb
    simp [boundary952] at hb
  · decide
def state953 : MaskPartial ℕ := ⟨[(some (0, 1), 19), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 4456586, 9044036⟩
def boundary953 : List Boundary := [(state952, [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert953 : SearchTree := .node [(5, .node [(16, .node [(7, .node []), (21, .node []), (22, .node [])])]), (10, .node []), (16, .node [(5, .node [(7, .node []), (21, .node []), (22, .node [])]), (20, .node [(4, .node []), (7, .node []), (22, .node [])])]), (20, .hole 0)]
set_option maxRecDepth 10000 in
theorem tree953 : encodedSearch all diff 19 choices state953 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary953 ?_ 20 state953 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert953 ?_
  · intro b hb
    simp only [boundary953, List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree952
  · decide
end E34C.Mixed4x4x2

namespace E34C.Mixed4x4x2
def state954 : MaskPartial ℕ := ⟨[(some (0, 0), 2), (some (0, 4), 1), (none, 0)], 138, 68⟩
def boundary954 : List Boundary := [(state305, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state430, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state565, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state839, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state953, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert954 : SearchTree := .node [(4, .node [(8, .node []), (16, .node [(17, .node [])]), (17, .node [(16, .node [])])]), (6, .hole 0), (8, .node [(5, .node []), (11, .node []), (12, .node []), (15, .node []), (17, .node []), (18, .node []), (27, .node [])]), (16, .hole 1), (17, .hole 2), (18, .hole 3), (19, .hole 4)]
set_option maxRecDepth 10000 in
theorem tree954 : encodedSearch all diff 19 choices state954 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary954 ?_ 20 state954 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert954 ?_
  · intro b hb
    simp only [boundary954, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree305
    · exact tree430
    · exact tree565
    · exact tree839
    · exact tree953
  · decide
def state1055 : MaskPartial ℕ := ⟨[(some (0, 1), 16), (some (0, 0), 4), (some (0, 4), 1), (none, 0)], 131106, 1114128⟩
def boundary1055 : List Boundary := []
def cert1055 : SearchTree := .node [(10, .node [(11, .node []), (31, .node [])]), (21, .node [])]
set_option maxRecDepth 10000 in
theorem tree1055 : encodedSearch all diff 19 choices state1055 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary1055 ?_ 20 state1055 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1055 ?_
  · intro b hb
    simp [boundary1055] at hb
  · decide
def state1076 : MaskPartial ℕ := ⟨[(some (0, 1), 17), (some (0, 0), 4), (some (0, 4), 1), (none, 0)], 65570, 2228240⟩
def boundary1076 : List Boundary := []
def cert1076 : SearchTree := .node [(10, .node [(11, .node []), (30, .node [])]), (20, .node [])]
set_option maxRecDepth 10000 in
theorem tree1076 : encodedSearch all diff 19 choices state1076 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary1076 ?_ 20 state1076 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1076 ?_
  · intro b hb
    simp [boundary1076] at hb
  · decide
end E34C.Mixed4x4x2
