import Mixed4x4x2CertPart4Bundle

namespace E34C.Mixed4x4x2
def state2015 : MaskPartial ℕ := ⟨[(some (0, 1), 8), (some (0, 0), 3), (some (0, 4), 2), (none, 0)], 67125318, 151028104⟩
def boundary2015 : List Boundary := []
def cert2015 : SearchTree := .node [(5, .node []), (7, .node []), (9, .node [(29, .node [(20, .node []), (21, .node [(19, .node [])]), (26, .node [(24, .node [])])])]), (10, .node []), (22, .node []), (29, .node [(9, .node [(20, .node []), (21, .node [(19, .node [])]), (26, .node [(24, .node [])])])])]
set_option maxRecDepth 10000 in
theorem tree2015 : encodedSearch all diff 19 choices state2015 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary2015 ?_ 20 state2015 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2015 ?_
  · intro b hb
    simp [boundary2015] at hb
  · decide
def state2089 : MaskPartial ℕ := ⟨[(some (0, 1), 17), (some (0, 0), 3), (some (0, 4), 2), (none, 0)], 8912966, 4587656⟩
def boundary2089 : List Boundary := []
def cert2089 : SearchTree := .node [(5, .node [(16, .node [])]), (16, .node [(5, .node []), (20, .node [])]), (20, .node [(16, .node [])])]
set_option maxRecDepth 10000 in
theorem tree2089 : encodedSearch all diff 19 choices state2089 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary2089 ?_ 20 state2089 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2089 ?_
  · intro b hb
    simp [boundary2089] at hb
  · decide
def state2307 : MaskPartial ℕ := ⟨[(some (0, 2), 23), (some (0, 1), 18), (some (0, 0), 3), (some (0, 4), 2), (none, 0)], 1114214, 15597704⟩
def boundary2307 : List Boundary := []
def cert2307 : SearchTree := .node [(19, .node [])]
set_option maxRecDepth 10000 in
theorem tree2307 : encodedSearch all diff 19 choices state2307 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary2307 ?_ 20 state2307 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2307 ?_
  · intro b hb
    simp [boundary2307] at hb
  · decide
end E34C.Mixed4x4x2

namespace E34C.Mixed4x4x2
def state2308 : MaskPartial ℕ := ⟨[(some (0, 1), 18), (some (0, 0), 3), (some (0, 4), 2), (none, 0)], 65606, 4587656⟩
def boundary2308 : List Boundary := [(state2307, [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert2308 : SearchTree := .node [(5, .node [(7, .node []), (22, .node [])]), (7, .node [(5, .node []), (19, .node []), (20, .node [])]), (19, .node [(7, .node []), (22, .node []), (23, .node [])]), (20, .node [(7, .node []), (22, .node [])]), (22, .node [(5, .node []), (19, .node []), (20, .node [])]), (23, .hole 0)]
set_option maxRecDepth 10000 in
theorem tree2308 : encodedSearch all diff 19 choices state2308 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary2308 ?_ 20 state2308 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2308 ?_
  · intro b hb
    simp only [boundary2308, List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2307
  · decide
def state2577 : MaskPartial ℕ := ⟨[(some (0, 2), 23), (some (0, 1), 19), (some (0, 0), 3), (some (0, 4), 2), (none, 0)], 1179734, 11075720⟩
def boundary2577 : List Boundary := []
def cert2577 : SearchTree := .node [(5, .node []), (18, .node []), (21, .node [])]
set_option maxRecDepth 10000 in
theorem tree2577 : encodedSearch all diff 19 choices state2577 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary2577 ?_ 20 state2577 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2577 ?_
  · intro b hb
    simp [boundary2577] at hb
  · decide
end E34C.Mixed4x4x2

namespace E34C.Mixed4x4x2
def state2578 : MaskPartial ℕ := ⟨[(some (0, 1), 19), (some (0, 0), 3), (some (0, 4), 2), (none, 0)], 131142, 8978568⟩
def boundary2578 : List Boundary := [(state2577, [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert2578 : SearchTree := .node [(5, .node [(7, .node []), (23, .node [])]), (7, .node [(5, .node []), (18, .node []), (21, .node [])]), (10, .node []), (18, .node [(7, .node []), (22, .node []), (23, .node [])]), (21, .node [(7, .node []), (23, .node [])]), (22, .node [(18, .node [])]), (23, .hole 0)]
set_option maxRecDepth 10000 in
theorem tree2578 : encodedSearch all diff 19 choices state2578 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary2578 ?_ 20 state2578 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2578 ?_
  · intro b hb
    simp only [boundary2578, List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2577
  · decide
def state2579 : MaskPartial ℕ := ⟨[(some (0, 0), 3), (some (0, 4), 2), (none, 0)], 70, 136⟩
def boundary2579 : List Boundary := [(state1890, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2015, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2089, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2308, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2578, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert2579 : SearchTree := .node [(4, .node [(5, .node [(16, .node []), (17, .node [])]), (8, .node []), (16, .node [(5, .node [])]), (17, .node [(5, .node [])])]), (7, .hole 0), (8, .hole 1), (16, .node [(5, .node [(17, .node [])]), (17, .node [(5, .node []), (21, .node [])]), (21, .node [(17, .node [])])]), (17, .hole 2), (18, .hole 3), (19, .hole 4)]
set_option maxRecDepth 10000 in
theorem tree2579 : encodedSearch all diff 19 choices state2579 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary2579 ?_ 20 state2579 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2579 ?_
  · intro b hb
    simp only [boundary2579, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree1890
    · exact tree2015
    · exact tree2089
    · exact tree2308
    · exact tree2578
  · decide
end E34C.Mixed4x4x2

namespace E34C.Mixed4x4x2
def state2710 : MaskPartial ℕ := ⟨[(some (0, 1), 8), (some (0, 0), 4), (some (0, 4), 2), (none, 0)], 67125316, 285217040⟩
def boundary2710 : List Boundary := []
def cert2710 : SearchTree := .node [(1, .node []), (9, .node []), (10, .node [(30, .node [])]), (30, .node [(10, .node [])])]
set_option maxRecDepth 10000 in
theorem tree2710 : encodedSearch all diff 19 choices state2710 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary2710 ?_ 20 state2710 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2710 ?_
  · intro b hb
    simp [boundary2710] at hb
  · decide
def state2759 : MaskPartial ℕ := ⟨[(some (0, 1), 18), (some (0, 0), 4), (some (0, 4), 2), (none, 0)], 65604, 4456464⟩
def boundary2759 : List Boundary := []
def cert2759 : SearchTree := .node [(1, .node [(20, .node [])]), (8, .node [(20, .node [])]), (20, .node [(1, .node []), (8, .node [])])]
set_option maxRecDepth 10000 in
theorem tree2759 : encodedSearch all diff 19 choices state2759 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary2759 ?_ 20 state2759 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2759 ?_
  · intro b hb
    simp [boundary2759] at hb
  · decide
def state2760 : MaskPartial ℕ := ⟨[(some (0, 0), 4), (some (0, 4), 2), (none, 0)], 68, 16⟩
def boundary2760 : List Boundary := [(state2710, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2759, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert2760 : SearchTree := .node [(1, .node [(8, .node []), (16, .node []), (17, .node [])]), (3, .node [(5, .node [(16, .node []), (17, .node [])]), (8, .node []), (16, .node [(5, .node [])]), (17, .node [(5, .node [])])]), (8, .hole 0), (16, .node [(1, .node []), (10, .node [])]), (18, .hole 1)]
set_option maxRecDepth 10000 in
theorem tree2760 : encodedSearch all diff 19 choices state2760 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary2760 ?_ 20 state2760 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2760 ?_
  · intro b hb
    simp only [boundary2760, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree2710
    · exact tree2759
  · decide
end E34C.Mixed4x4x2
