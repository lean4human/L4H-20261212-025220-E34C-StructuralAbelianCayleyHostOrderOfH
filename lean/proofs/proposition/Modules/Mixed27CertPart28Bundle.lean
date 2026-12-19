import Mixed27CertPart24Bundle

namespace E34C.Mixed27
def state3585 : MaskPartial ℕ := ⟨[(some (0, 0), 5), (some (0, 4), 3), (none, 0)], 50331660, 4194336⟩
def boundary3585 : List Boundary := [(state3543, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3550, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3557, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3563, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3570, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3575, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3580, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3584, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert3585 : SearchTree := .node [(1, .node [(7, .node []), (8, .node []), (26, .node [])]), (6, .node [(8, .node []), (9, .node [])]), (9, .node [(7, .node []), (8, .node []), (11, .node [])]), (10, .node [(8, .node [])]), (11, .node []), (12, .node []), (13, .node []), (14, .node []), (16, .node [(19, .node [])]), (17, .hole 0), (18, .hole 1), (19, .hole 2), (20, .hole 3), (21, .hole 4), (22, .hole 5), (23, .hole 6), (26, .hole 7)]
set_option maxRecDepth 10000 in
theorem tree3585 : encodedSearch all diff 9 choices state3585 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3585 ?_ 20 state3585 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3585 ?_
  · intro b hb
    simp only [boundary3585, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3543
    · exact tree3550
    · exact tree3557
    · exact tree3563
    · exact tree3570
    · exact tree3575
    · exact tree3580
    · exact tree3584
  · decide
def state3676 : MaskPartial ℕ := ⟨[(some (0, 1), 8), (some (0, 0), 6), (some (0, 4), 3), (none, 0)], 20971560, 36176196⟩
def boundary3676 : List Boundary := []
def cert3676 : SearchTree := .node [(7, .node []), (9, .node []), (11, .node [])]
set_option maxRecDepth 10000 in
theorem tree3676 : encodedSearch all diff 9 choices state3676 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3676 ?_ 20 state3676 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3676 ?_
  · intro b hb
    simp [boundary3676] at hb
  · decide
def state3684 : MaskPartial ℕ := ⟨[(some (0, 1), 12), (some (0, 0), 6), (some (0, 4), 3), (none, 0)], 17039880, 2134080⟩
def boundary3684 : List Boundary := []
def cert3684 : SearchTree := .node [(15, .node [])]
set_option maxRecDepth 10000 in
theorem tree3684 : encodedSearch all diff 9 choices state3684 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3684 ?_ 20 state3684 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3684 ?_
  · intro b hb
    simp [boundary3684] at hb
  · decide
def state3691 : MaskPartial ℕ := ⟨[(some (0, 1), 21), (some (0, 0), 6), (some (0, 4), 3), (none, 0)], 17039880, 2134080⟩
def boundary3691 : List Boundary := []
def cert3691 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree3691 : encodedSearch all diff 9 choices state3691 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3691 ?_ 20 state3691 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3691 ?_
  · intro b hb
    simp [boundary3691] at hb
  · decide
end E34C.Mixed27

namespace E34C.Mixed27
def state3692 : MaskPartial ℕ := ⟨[(some (0, 0), 6), (some (0, 4), 3), (none, 0)], 16777224, 2097216⟩
def boundary3692 : List Boundary := [(state3676, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3684, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3691, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert3692 : SearchTree := .node [(1, .node [(4, .node []), (26, .node [])]), (2, .node [(5, .node []), (7, .node []), (9, .node [])]), (4, .node [(5, .node []), (7, .node []), (9, .node [])]), (5, .node [(8, .node []), (9, .node [])]), (7, .node [(2, .node []), (9, .node []), (10, .node []), (20, .node [])]), (8, .hole 0), (12, .hole 1), (21, .hole 2)]
set_option maxRecDepth 10000 in
theorem tree3692 : encodedSearch all diff 9 choices state3692 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3692 ?_ 20 state3692 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3692 ?_
  · intro b hb
    simp only [boundary3692, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree3676
    · exact tree3684
    · exact tree3691
  · decide
def state3777 : MaskPartial ℕ := ⟨[(some (0, 1), 20), (some (0, 0), 7), (some (0, 4), 3), (none, 0)], 25297944, 1073280⟩
def boundary3777 : List Boundary := []
def cert3777 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree3777 : encodedSearch all diff 9 choices state3777 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3777 ?_ 20 state3777 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3777 ?_
  · intro b hb
    simp [boundary3777] at hb
  · decide
def state3782 : MaskPartial ℕ := ⟨[(some (0, 1), 21), (some (0, 0), 7), (some (0, 4), 3), (none, 0)], 25428504, 3170496⟩
def boundary3782 : List Boundary := []
def cert3782 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree3782 : encodedSearch all diff 9 choices state3782 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3782 ?_ 20 state3782 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3782 ?_
  · intro b hb
    simp [boundary3782] at hb
  · decide
def state3786 : MaskPartial ℕ := ⟨[(some (0, 1), 22), (some (0, 0), 7), (some (0, 4), 3), (none, 0)], 25690392, 5279904⟩
def boundary3786 : List Boundary := []
def cert3786 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree3786 : encodedSearch all diff 9 choices state3786 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3786 ?_ 20 state3786 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3786 ?_
  · intro b hb
    simp [boundary3786] at hb
  · decide
def state3794 : MaskPartial ℕ := ⟨[(some (0, 1), 25), (some (0, 0), 7), (some (0, 4), 3), (none, 0)], 29360184, 34865796⟩
def boundary3794 : List Boundary := []
def cert3794 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree3794 : encodedSearch all diff 9 choices state3794 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3794 ?_ 20 state3794 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3794 ?_
  · intro b hb
    simp [boundary3794] at hb
  · decide
def state3806 : MaskPartial ℕ := ⟨[(some (0, 1), 26), (some (0, 0), 7), (some (0, 4), 3), (none, 0)], 25165848, 68682114⟩
def boundary3806 : List Boundary := []
def cert3806 : SearchTree := .node [(2, .node []), (10, .node []), (11, .node []), (22, .node [])]
set_option maxRecDepth 10000 in
theorem tree3806 : encodedSearch all diff 9 choices state3806 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3806 ?_ 20 state3806 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3806 ?_
  · intro b hb
    simp [boundary3806] at hb
  · decide
end E34C.Mixed27

namespace E34C.Mixed27
def state3807 : MaskPartial ℕ := ⟨[(some (0, 0), 7), (some (0, 4), 3), (none, 0)], 25165848, 1048704⟩
def boundary3807 : List Boundary := [(state3777, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3782, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3786, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3794, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3806, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert3807 : SearchTree := .node [(1, .node []), (2, .node []), (6, .node [(2, .node []), (9, .node []), (10, .node []), (20, .node [])]), (8, .node []), (9, .node []), (12, .node []), (13, .node []), (14, .node [(10, .node [])]), (16, .node []), (17, .node [(20, .node [])]), (18, .node [(22, .node [])]), (19, .node []), (20, .hole 0), (21, .hole 1), (22, .hole 2), (25, .hole 3), (26, .hole 4)]
set_option maxRecDepth 10000 in
theorem tree3807 : encodedSearch all diff 9 choices state3807 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3807 ?_ 20 state3807 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3807 ?_
  · intro b hb
    simp only [boundary3807, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree3777
    · exact tree3782
    · exact tree3786
    · exact tree3794
    · exact tree3806
  · decide
def state3883 : MaskPartial ℕ := ⟨[(some (0, 1), 16), (some (0, 0), 8), (some (0, 4), 3), (none, 0)], 20996136, 592128⟩
def boundary3883 : List Boundary := []
def cert3883 : SearchTree := .node [(11, .node [])]
set_option maxRecDepth 10000 in
theorem tree3883 : encodedSearch all diff 9 choices state3883 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3883 ?_ 20 state3883 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3883 ?_
  · intro b hb
    simp [boundary3883] at hb
  · decide
def state3895 : MaskPartial ℕ := ⟨[(some (0, 1), 18), (some (0, 0), 8), (some (0, 4), 3), (none, 0)], 21008424, 919296⟩
def boundary3895 : List Boundary := []
def cert3895 : SearchTree := .node [(13, .node []), (23, .node [])]
set_option maxRecDepth 10000 in
theorem tree3895 : encodedSearch all diff 9 choices state3895 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3895 ?_ 20 state3895 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3895 ?_
  · intro b hb
    simp [boundary3895] at hb
  · decide
def state3899 : MaskPartial ℕ := ⟨[(some (0, 1), 20), (some (0, 0), 8), (some (0, 4), 3), (none, 0)], 21103656, 1610112⟩
def boundary3899 : List Boundary := []
def cert3899 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree3899 : encodedSearch all diff 9 choices state3899 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3899 ?_ 20 state3899 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3899 ?_
  · intro b hb
    simp [boundary3899] at hb
  · decide
def state3904 : MaskPartial ℕ := ⟨[(some (0, 1), 21), (some (0, 0), 8), (some (0, 4), 3), (none, 0)], 21234216, 2646336⟩
def boundary3904 : List Boundary := []
def cert3904 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree3904 : encodedSearch all diff 9 choices state3904 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3904 ?_ 20 state3904 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3904 ?_
  · intro b hb
    simp [boundary3904] at hb
  · decide
def state3909 : MaskPartial ℕ := ⟨[(some (0, 1), 23), (some (0, 0), 8), (some (0, 4), 3), (none, 0)], 22020264, 8950032⟩
def boundary3909 : List Boundary := []
def cert3909 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree3909 : encodedSearch all diff 9 choices state3909 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3909 ?_ 20 state3909 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3909 ?_
  · intro b hb
    simp [boundary3909] at hb
  · decide
def state3921 : MaskPartial ℕ := ⟨[(some (0, 1), 25), (some (0, 0), 8), (some (0, 4), 3), (none, 0)], 20971560, 34211076⟩
def boundary3921 : List Boundary := []
def cert3921 : SearchTree := .node [(1, .node []), (11, .node []), (13, .node []), (20, .node [])]
set_option maxRecDepth 10000 in
theorem tree3921 : encodedSearch all diff 9 choices state3921 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3921 ?_ 20 state3921 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3921 ?_
  · intro b hb
    simp [boundary3921] at hb
  · decide
def state3926 : MaskPartial ℕ := ⟨[(some (0, 1), 26), (some (0, 0), 8), (some (0, 4), 3), (none, 0)], 29360184, 67896066⟩
def boundary3926 : List Boundary := []
def cert3926 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree3926 : encodedSearch all diff 9 choices state3926 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3926 ?_ 20 state3926 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3926 ?_
  · intro b hb
    simp [boundary3926] at hb
  · decide
end E34C.Mixed27

namespace E34C.Mixed27
def state3927 : MaskPartial ℕ := ⟨[(some (0, 0), 8), (some (0, 4), 3), (none, 0)], 20971560, 524544⟩
def boundary3927 : List Boundary := [(state3883, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3895, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3899, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3904, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3909, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3921, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3926, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert3927 : SearchTree := .node [(1, .node []), (2, .node [(7, .node [])]), (4, .node [(7, .node [(9, .node [])]), (9, .node [(7, .node [])])]), (6, .node [(7, .node []), (9, .node []), (11, .node [])]), (7, .node []), (9, .node []), (10, .node [(13, .node [])]), (12, .node []), (14, .node []), (16, .hole 0), (17, .node []), (18, .hole 1), (20, .hole 2), (21, .hole 3), (23, .hole 4), (25, .hole 5), (26, .hole 6)]
set_option maxRecDepth 10000 in
theorem tree3927 : encodedSearch all diff 9 choices state3927 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3927 ?_ 20 state3927 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3927 ?_
  · intro b hb
    simp only [boundary3927, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3883
    · exact tree3895
    · exact tree3899
    · exact tree3904
    · exact tree3909
    · exact tree3921
    · exact tree3926
  · decide
def state4030 : MaskPartial ℕ := ⟨[(some (0, 0), 12), (some (0, 4), 3), (none, 0)], 17039880, 36864⟩
def boundary4030 : List Boundary := []
def cert4030 : SearchTree := .node [(1, .node []), (2, .node []), (4, .node []), (5, .node []), (6, .node [(15, .node [])]), (7, .node []), (8, .node [])]
set_option maxRecDepth 10000 in
theorem tree4030 : encodedSearch all diff 9 choices state4030 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary4030 ?_ 20 state4030 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert4030 ?_
  · intro b hb
    simp [boundary4030] at hb
  · decide
end E34C.Mixed27
