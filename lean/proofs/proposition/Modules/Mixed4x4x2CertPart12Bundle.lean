import Mixed4x4x2CertPart8Bundle

namespace E34C.Mixed4x4x2
def state2921 : MaskPartial ℕ := ⟨[(some (0, 1), 3), (some (0, 0), 8), (some (0, 4), 2), (none, 0)], 67125318, 151028104⟩
def boundary2921 : List Boundary := []
def cert2921 : SearchTree := .node [(5, .node []), (7, .node []), (9, .node [(29, .node [(20, .node []), (21, .node [(19, .node [])]), (26, .node [(24, .node [])])])]), (10, .node []), (22, .node []), (29, .node [(9, .node [(20, .node []), (21, .node [(19, .node [])]), (26, .node [(24, .node [])])])])]
set_option maxRecDepth 10000 in
theorem tree2921 : encodedSearch all diff 19 choices state2921 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary2921 ?_ 20 state2921 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2921 ?_
  · intro b hb
    simp [boundary2921] at hb
  · decide
def state3111 : MaskPartial ℕ := ⟨[(some (0, 2), 22), (some (0, 1), 9), (some (0, 0), 8), (some (0, 4), 2), (none, 0)], 201375812, 55837442⟩
def boundary3111 : List Boundary := []
def cert3111 : SearchTree := .node [(3, .node [(21, .node []), (26, .node [(24, .node [])]), (27, .node [(25, .node [])])])]
set_option maxRecDepth 10000 in
theorem tree3111 : encodedSearch all diff 19 choices state3111 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary3111 ?_ 20 state3111 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3111 ?_
  · intro b hb
    simp [boundary3111] at hb
  · decide
def state3147 : MaskPartial ℕ := ⟨[(some (0, 2), 23), (some (0, 1), 9), (some (0, 0), 8), (some (0, 4), 2), (none, 0)], 201375812, 61342466⟩
def boundary3147 : List Boundary := []
def cert3147 : SearchTree := .node [(3, .node [(20, .node []), (26, .node [(24, .node [])]), (27, .node [(25, .node [])])])]
set_option maxRecDepth 10000 in
theorem tree3147 : encodedSearch all diff 19 choices state3147 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary3147 ?_ 20 state3147 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3147 ?_
  · intro b hb
    simp [boundary3147] at hb
  · decide
end E34C.Mixed4x4x2

namespace E34C.Mixed4x4x2
def state3152 : MaskPartial ℕ := ⟨[(some (0, 1), 9), (some (0, 0), 8), (some (0, 4), 2), (none, 0)], 201375812, 50332418⟩
def boundary3152 : List Boundary := [(state3111, [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3147, [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert3152 : SearchTree := .node [(3, .node [(22, .node [(21, .node []), (26, .node [(24, .node [])]), (27, .node [(25, .node [])])]), (23, .node [(20, .node []), (26, .node [(24, .node [])]), (27, .node [(25, .node [])])])]), (10, .node []), (11, .node []), (12, .node []), (13, .node []), (22, .hole 0), (23, .hole 1)]
set_option maxRecDepth 10000 in
theorem tree3152 : encodedSearch all diff 19 choices state3152 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary3152 ?_ 20 state3152 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3152 ?_
  · intro b hb
    simp only [boundary3152, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree3111
    · exact tree3147
  · decide
def state3217 : MaskPartial ℕ := ⟨[(some (0, 1), 12), (some (0, 0), 8), (some (0, 4), 2), (none, 0)], 1140868164, 285217040⟩
def boundary3217 : List Boundary := []
def cert3217 : SearchTree := .node [(9, .node []), (11, .node []), (18, .node []), (22, .node [])]
set_option maxRecDepth 10000 in
theorem tree3217 : encodedSearch all diff 19 choices state3217 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary3217 ?_ 20 state3217 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3217 ?_
  · intro b hb
    simp [boundary3217] at hb
  · decide
def state3255 : MaskPartial ℕ := ⟨[(some (0, 1), 16), (some (0, 0), 8), (some (0, 4), 2), (none, 0)], 71581764, 16843008⟩
def boundary3255 : List Boundary := []
def cert3255 : SearchTree := .node [(10, .node [(30, .node [])]), (30, .node [(10, .node [])])]
set_option maxRecDepth 10000 in
theorem tree3255 : encodedSearch all diff 19 choices state3255 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary3255 ?_ 20 state3255 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3255 ?_
  · intro b hb
    simp [boundary3255] at hb
  · decide
def state3360 : MaskPartial ℕ := ⟨[(some (0, 1), 18), (some (0, 0), 8), (some (0, 4), 2), (none, 0)], 67190852, 1094976768⟩
def boundary3360 : List Boundary := []
def cert3360 : SearchTree := .node [(12, .node [(24, .node [])]), (20, .node [(22, .node []), (24, .node [])]), (22, .node [(20, .node [])]), (24, .node [(12, .node []), (20, .node [])])]
set_option maxRecDepth 10000 in
theorem tree3360 : encodedSearch all diff 19 choices state3360 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary3360 ?_ 20 state3360 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3360 ?_
  · intro b hb
    simp [boundary3360] at hb
  · decide
end E34C.Mixed4x4x2

namespace E34C.Mixed4x4x2
def state3488 : MaskPartial ℕ := ⟨[(some (0, 1), 24), (some (0, 0), 8), (some (0, 4), 2), (none, 0)], 1140868164, 16843008⟩
def boundary3488 : List Boundary := []
def cert3488 : SearchTree := .node [(1, .node []), (9, .node []), (18, .node [(20, .node []), (22, .node [])]), (20, .node [(18, .node []), (22, .node [])]), (22, .node [(18, .node []), (20, .node [])])]
set_option maxRecDepth 10000 in
theorem tree3488 : encodedSearch all diff 19 choices state3488 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary3488 ?_ 20 state3488 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3488 ?_
  · intro b hb
    simp [boundary3488] at hb
  · decide
def state3687 : MaskPartial ℕ := ⟨[(some (0, 2), 22), (some (0, 1), 28), (some (0, 0), 8), (some (0, 4), 2), (none, 0)], 67125316, 290722048⟩
def boundary3687 : List Boundary := []
def cert3687 : SearchTree := .node [(3, .node [(15, .node [(13, .node [])]), (21, .node []), (27, .node [(25, .node [])])]), (18, .node [])]
set_option maxRecDepth 10000 in
theorem tree3687 : encodedSearch all diff 19 choices state3687 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary3687 ?_ 20 state3687 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3687 ?_
  · intro b hb
    simp [boundary3687] at hb
  · decide
def state3765 : MaskPartial ℕ := ⟨[(some (0, 2), 30), (some (0, 1), 28), (some (0, 0), 8), (some (0, 4), 2), (none, 0)], 71581764, 1360008448⟩
def boundary3765 : List Boundary := []
def cert3765 : SearchTree := .node [(12, .node []), (24, .node [])]
set_option maxRecDepth 10000 in
theorem tree3765 : encodedSearch all diff 19 choices state3765 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary3765 ?_ 20 state3765 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3765 ?_
  · intro b hb
    simp [boundary3765] at hb
  · decide
end E34C.Mixed4x4x2

namespace E34C.Mixed4x4x2
def state3766 : MaskPartial ℕ := ⟨[(some (0, 1), 28), (some (0, 0), 8), (some (0, 4), 2), (none, 0)], 67125316, 286265600⟩
def boundary3766 : List Boundary := [(state3687, [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3765, [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert3766 : SearchTree := .node [(3, .node [(22, .node [(15, .node [(13, .node [])]), (21, .node []), (27, .node [(25, .node [])])])]), (9, .node []), (10, .node [(12, .node []), (24, .node [])]), (12, .node [(10, .node []), (30, .node [])]), (18, .node [(22, .node [])]), (22, .hole 0), (24, .node [(10, .node []), (30, .node [])]), (30, .hole 1)]
set_option maxRecDepth 10000 in
theorem tree3766 : encodedSearch all diff 19 choices state3766 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary3766 ?_ 20 state3766 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3766 ?_
  · intro b hb
    simp only [boundary3766, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree3687
    · exact tree3765
  · decide
def state3782 : MaskPartial ℕ := ⟨[(some (0, 0), 8), (some (0, 4), 2), (none, 0)], 67125316, 16777472⟩
def boundary3782 : List Boundary := [(state2921, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3152, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3217, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3255, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3360, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3488, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3766, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert3782 : SearchTree := .node [(1, .node [(12, .node []), (13, .node []), (15, .node [])]), (3, .hole 0), (4, .node [(1, .node []), (9, .node []), (10, .node [(30, .node [])]), (30, .node [(10, .node [])])]), (9, .hole 1), (11, .node [(10, .node []), (13, .node []), (17, .node [])]), (12, .hole 2), (16, .hole 3), (18, .hole 4), (20, .node []), (24, .hole 5), (28, .hole 6), (30, .node [(10, .node []), (24, .node [])])]
set_option maxRecDepth 10000 in
theorem tree3782 : encodedSearch all diff 19 choices state3782 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary3782 ?_ 20 state3782 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3782 ?_
  · intro b hb
    simp only [boundary3782, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2921
    · exact tree3152
    · exact tree3217
    · exact tree3255
    · exact tree3360
    · exact tree3488
    · exact tree3766
  · decide
end E34C.Mixed4x4x2
