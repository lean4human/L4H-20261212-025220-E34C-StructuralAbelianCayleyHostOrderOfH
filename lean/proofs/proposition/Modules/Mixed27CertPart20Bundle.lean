import Mixed27CertPart16Bundle

namespace E34C.Mixed27
def state2576 : MaskPartial ℕ := ⟨[(some (0, 0), 21), (some (0, 4), 1), (none, 0)], 68157570, 2097216⟩
def boundary2576 : List Boundary := [(state2546, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2553, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2558, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2563, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2570, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2575, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert2576 : SearchTree := .node [(2, .node [(3, .node []), (14, .node []), (22, .node [])]), (3, .node []), (4, .node []), (5, .node []), (6, .node []), (8, .node [(9, .node [])]), (9, .node [(22, .node [])]), (10, .node []), (12, .node []), (13, .node [(14, .node [])]), (15, .node [(22, .node [])]), (16, .node []), (17, .hole 0), (18, .hole 1), (19, .hole 2), (23, .hole 3), (24, .hole 4), (25, .hole 5)]
set_option maxRecDepth 10000 in
theorem tree2576 : encodedSearch all diff 9 choices state2576 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2576 ?_ 20 state2576 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2576 ?_
  · intro b hb
    simp only [boundary2576, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2546
    · exact tree2553
    · exact tree2558
    · exact tree2563
    · exact tree2570
    · exact tree2575
  · decide
def state2644 : MaskPartial ℕ := ⟨[(some (0, 1), 12), (some (0, 0), 22), (some (0, 4), 1), (none, 0)], 69273666, 4363296⟩
def boundary2644 : List Boundary := []
def cert2644 : SearchTree := .node [(23, .node [])]
set_option maxRecDepth 10000 in
theorem tree2644 : encodedSearch all diff 9 choices state2644 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2644 ?_ 20 state2644 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2644 ?_
  · intro b hb
    simp [boundary2644] at hb
  · decide
def state2654 : MaskPartial ℕ := ⟨[(some (0, 1), 15), (some (0, 0), 22), (some (0, 4), 1), (none, 0)], 69230658, 5279904⟩
def boundary2654 : List Boundary := []
def cert2654 : SearchTree := .node [(9, .node []), (16, .node [])]
set_option maxRecDepth 10000 in
theorem tree2654 : encodedSearch all diff 9 choices state2654 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2654 ?_ 20 state2654 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2654 ?_
  · intro b hb
    simp [boundary2654] at hb
  · decide
def state2657 : MaskPartial ℕ := ⟨[(some (0, 1), 17), (some (0, 0), 22), (some (0, 4), 1), (none, 0)], 69273666, 4326432⟩
def boundary2657 : List Boundary := []
def cert2657 : SearchTree := .node [(23, .node [])]
set_option maxRecDepth 10000 in
theorem tree2657 : encodedSearch all diff 9 choices state2657 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2657 ?_ 20 state2657 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2657 ?_
  · intro b hb
    simp [boundary2657] at hb
  · decide
def state2665 : MaskPartial ℕ := ⟨[(some (0, 1), 18), (some (0, 0), 22), (some (0, 4), 1), (none, 0)], 69338178, 12845616⟩
def boundary2665 : List Boundary := []
def cert2665 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree2665 : encodedSearch all diff 9 choices state2665 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2665 ?_ 20 state2665 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2665 ?_
  · intro b hb
    simp [boundary2665] at hb
  · decide
def state2669 : MaskPartial ℕ := ⟨[(some (0, 1), 19), (some (0, 0), 22), (some (0, 4), 1), (none, 0)], 69468738, 21496104⟩
def boundary2669 : List Boundary := []
def cert2669 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree2669 : encodedSearch all diff 9 choices state2669 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2669 ?_ 20 state2669 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2669 ?_
  · intro b hb
    simp [boundary2669] at hb
  · decide
def state2675 : MaskPartial ℕ := ⟨[(some (0, 1), 20), (some (0, 0), 22), (some (0, 4), 1), (none, 0)], 69730626, 38797476⟩
def boundary2675 : List Boundary := []
def cert2675 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree2675 : encodedSearch all diff 9 choices state2675 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2675 ?_ 20 state2675 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2675 ?_
  · intro b hb
    simp [boundary2675] at hb
  · decide
def state2679 : MaskPartial ℕ := ⟨[(some (0, 1), 24), (some (0, 0), 22), (some (0, 4), 1), (none, 0)], 77594706, 54525996⟩
def boundary2679 : List Boundary := []
def cert2679 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree2679 : encodedSearch all diff 9 choices state2679 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2679 ?_ 20 state2679 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2679 ?_
  · intro b hb
    simp [boundary2679] at hb
  · decide
end E34C.Mixed27

namespace E34C.Mixed27
def state2680 : MaskPartial ℕ := ⟨[(some (0, 0), 22), (some (0, 4), 1), (none, 0)], 69206082, 4194336⟩
def boundary2680 : List Boundary := [(state2644, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2654, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2657, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2665, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2669, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2675, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2679, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert2680 : SearchTree := .node [(2, .node [(8, .node []), (16, .node []), (23, .node [])]), (3, .node [(24, .node [])]), (4, .node []), (5, .node []), (7, .node [(8, .node []), (23, .node [])]), (8, .node [(15, .node [])]), (9, .node [(15, .node [])]), (10, .node []), (11, .node [(12, .node [])]), (12, .hole 0), (13, .node []), (15, .hole 1), (17, .hole 2), (18, .hole 3), (19, .hole 4), (20, .hole 5), (24, .hole 6)]
set_option maxRecDepth 10000 in
theorem tree2680 : encodedSearch all diff 9 choices state2680 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2680 ?_ 20 state2680 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2680 ?_
  · intro b hb
    simp only [boundary2680, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2644
    · exact tree2654
    · exact tree2657
    · exact tree2665
    · exact tree2669
    · exact tree2675
    · exact tree2679
  · decide
def state2769 : MaskPartial ℕ := ⟨[(some (0, 1), 11), (some (0, 0), 23), (some (0, 4), 1), (none, 0)], 71435298, 8493072⟩
def boundary2769 : List Boundary := []
def cert2769 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree2769 : encodedSearch all diff 9 choices state2769 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2769 ?_ 20 state2769 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2769 ?_
  · intro b hb
    simp [boundary2769] at hb
  · decide
def state2775 : MaskPartial ℕ := ⟨[(some (0, 1), 13), (some (0, 0), 23), (some (0, 4), 1), (none, 0)], 71340066, 8545296⟩
def boundary2775 : List Boundary := []
def cert2775 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree2775 : encodedSearch all diff 9 choices state2775 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2775 ?_ 20 state2775 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2775 ?_
  · intro b hb
    simp [boundary2775] at hb
  · decide
def state2783 : MaskPartial ℕ := ⟨[(some (0, 1), 15), (some (0, 0), 23), (some (0, 4), 1), (none, 0)], 71327778, 8950032⟩
def boundary2783 : List Boundary := []
def cert2783 : SearchTree := .node [(10, .node [])]
set_option maxRecDepth 10000 in
theorem tree2783 : encodedSearch all diff 9 choices state2783 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2783 ?_ 20 state2783 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2783 ?_
  · intro b hb
    simp [boundary2783] at hb
  · decide
def state2790 : MaskPartial ℕ := ⟨[(some (0, 1), 16), (some (0, 0), 23), (some (0, 4), 1), (none, 0)], 71340066, 9504912⟩
def boundary2790 : List Boundary := []
def cert2790 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree2790 : encodedSearch all diff 9 choices state2790 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2790 ?_ 20 state2790 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2790 ?_
  · intro b hb
    simp [boundary2790] at hb
  · decide
def state2794 : MaskPartial ℕ := ⟨[(some (0, 1), 17), (some (0, 0), 23), (some (0, 4), 1), (none, 0)], 71370786, 10617936⟩
def boundary2794 : List Boundary := []
def cert2794 : SearchTree := .node [(18, .node [])]
set_option maxRecDepth 10000 in
theorem tree2794 : encodedSearch all diff 9 choices state2794 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2794 ?_ 20 state2794 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2794 ?_
  · intro b hb
    simp [boundary2794] at hb
  · decide
def state2801 : MaskPartial ℕ := ⟨[(some (0, 1), 19), (some (0, 0), 23), (some (0, 4), 1), (none, 0)], 71565858, 8913168⟩
def boundary2801 : List Boundary := []
def cert2801 : SearchTree := .node [(14, .node []), (24, .node [])]
set_option maxRecDepth 10000 in
theorem tree2801 : encodedSearch all diff 9 choices state2801 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2801 ?_ 20 state2801 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2801 ?_
  · intro b hb
    simp [boundary2801] at hb
  · decide
def state2806 : MaskPartial ℕ := ⟨[(some (0, 1), 20), (some (0, 0), 23), (some (0, 4), 1), (none, 0)], 71827746, 26214552⟩
def boundary2806 : List Boundary := []
def cert2806 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree2806 : encodedSearch all diff 9 choices state2806 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2806 ?_ 20 state2806 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2806 ?_
  · intro b hb
    simp [boundary2806] at hb
  · decide
def state2811 : MaskPartial ℕ := ⟨[(some (0, 1), 21), (some (0, 0), 23), (some (0, 4), 1), (none, 0)], 72351906, 44040276⟩
def boundary2811 : List Boundary := []
def cert2811 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree2811 : encodedSearch all diff 9 choices state2811 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2811 ?_ 20 state2811 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2811 ?_
  · intro b hb
    simp [boundary2811] at hb
  · decide
def state2814 : MaskPartial ℕ := ⟨[(some (0, 1), 25), (some (0, 0), 23), (some (0, 4), 1), (none, 0)], 88080426, 41943060⟩
def boundary2814 : List Boundary := []
def cert2814 : SearchTree := .node [(20, .node [])]
set_option maxRecDepth 10000 in
theorem tree2814 : encodedSearch all diff 9 choices state2814 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2814 ?_ 20 state2814 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2814 ?_
  · intro b hb
    simp [boundary2814] at hb
  · decide
end E34C.Mixed27

namespace E34C.Mixed27
def state2815 : MaskPartial ℕ := ⟨[(some (0, 0), 23), (some (0, 4), 1), (none, 0)], 71303202, 8388624⟩
def boundary2815 : List Boundary := [(state2769, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2775, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2783, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2790, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2794, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2801, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2806, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2811, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2814, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert2815 : SearchTree := .node [(2, .node [(7, .node [(18, .node [(11, .node []), (16, .node [])])]), (18, .node [(7, .node [(11, .node []), (16, .node [])])]), (24, .node [])]), (3, .node []), (4, .node []), (6, .node [(7, .node []), (24, .node [])]), (7, .node []), (8, .node []), (9, .node []), (10, .node []), (11, .hole 0), (13, .hole 1), (15, .hole 2), (16, .hole 3), (17, .hole 4), (19, .hole 5), (20, .hole 6), (21, .hole 7), (25, .hole 8)]
set_option maxRecDepth 10000 in
theorem tree2815 : encodedSearch all diff 9 choices state2815 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2815 ?_ 20 state2815 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2815 ?_
  · intro b hb
    simp only [boundary2815, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2769
    · exact tree2775
    · exact tree2783
    · exact tree2790
    · exact tree2794
    · exact tree2801
    · exact tree2806
    · exact tree2811
    · exact tree2814
  · decide
def state2905 : MaskPartial ℕ := ⟨[(some (0, 1), 15), (some (0, 0), 24), (some (0, 4), 1), (none, 0)], 75522066, 17076744⟩
def boundary2905 : List Boundary := []
def cert2905 : SearchTree := .node [(11, .node [])]
set_option maxRecDepth 10000 in
theorem tree2905 : encodedSearch all diff 9 choices state2905 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2905 ?_ 20 state2905 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2905 ?_
  · intro b hb
    simp [boundary2905] at hb
  · decide
def state2910 : MaskPartial ℕ := ⟨[(some (0, 1), 16), (some (0, 0), 24), (some (0, 4), 1), (none, 0)], 75534354, 17369352⟩
def boundary2910 : List Boundary := []
def cert2910 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree2910 : encodedSearch all diff 9 choices state2910 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2910 ?_ 20 state2910 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2910 ?_
  · intro b hb
    simp [boundary2910] at hb
  · decide
def state2916 : MaskPartial ℕ := ⟨[(some (0, 1), 17), (some (0, 0), 24), (some (0, 4), 1), (none, 0)], 75565074, 17958024⟩
def boundary2916 : List Boundary := []
def cert2916 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree2916 : encodedSearch all diff 9 choices state2916 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2916 ?_ 20 state2916 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2916 ?_
  · intro b hb
    simp [boundary2916] at hb
  · decide
def state2924 : MaskPartial ℕ := ⟨[(some (0, 1), 18), (some (0, 0), 24), (some (0, 4), 1), (none, 0)], 75629586, 19137096⟩
def boundary2924 : List Boundary := []
def cert2924 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree2924 : encodedSearch all diff 9 choices state2924 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2924 ?_ 20 state2924 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2924 ?_
  · intro b hb
    simp [boundary2924] at hb
  · decide
def state2931 : MaskPartial ℕ := ⟨[(some (0, 1), 19), (some (0, 0), 24), (some (0, 4), 1), (none, 0)], 75760146, 21496104⟩
def boundary2931 : List Boundary := []
def cert2931 : SearchTree := .node [(15, .node []), (20, .node [])]
set_option maxRecDepth 10000 in
theorem tree2931 : encodedSearch all diff 9 choices state2931 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2931 ?_ 20 state2931 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2931 ?_
  · intro b hb
    simp [boundary2931] at hb
  · decide
def state2938 : MaskPartial ℕ := ⟨[(some (0, 1), 21), (some (0, 0), 24), (some (0, 4), 1), (none, 0)], 76546194, 18874440⟩
def boundary2938 : List Boundary := []
def cert2938 : SearchTree := .node [(25, .node [])]
set_option maxRecDepth 10000 in
theorem tree2938 : encodedSearch all diff 9 choices state2938 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2938 ?_ 20 state2938 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2938 ?_
  · intro b hb
    simp [boundary2938] at hb
  · decide
def state2942 : MaskPartial ℕ := ⟨[(some (0, 1), 22), (some (0, 0), 24), (some (0, 4), 1), (none, 0)], 77594706, 54525996⟩
def boundary2942 : List Boundary := []
def cert2942 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree2942 : encodedSearch all diff 9 choices state2942 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2942 ?_ 20 state2942 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2942 ?_
  · intro b hb
    simp [boundary2942] at hb
  · decide
end E34C.Mixed27

namespace E34C.Mixed27
def state2943 : MaskPartial ℕ := ⟨[(some (0, 0), 24), (some (0, 4), 1), (none, 0)], 75497490, 16777224⟩
def boundary2943 : List Boundary := [(state2905, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2910, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2916, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2924, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2931, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2938, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2942, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert2943 : SearchTree := .node [(2, .node [(3, .node []), (6, .node []), (25, .node [])]), (3, .node []), (5, .node [(6, .node []), (25, .node [])]), (6, .node []), (7, .node []), (8, .node []), (9, .node []), (10, .node [(6, .node [])]), (11, .node []), (12, .node [(13, .node [])]), (13, .node [(25, .node [])]), (15, .hole 0), (16, .hole 1), (17, .hole 2), (18, .hole 3), (19, .hole 4), (21, .hole 5), (22, .hole 6)]
set_option maxRecDepth 10000 in
theorem tree2943 : encodedSearch all diff 9 choices state2943 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2943 ?_ 20 state2943 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2943 ?_
  · intro b hb
    simp only [boundary2943, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2905
    · exact tree2910
    · exact tree2916
    · exact tree2924
    · exact tree2931
    · exact tree2938
    · exact tree2942
  · decide
def state3032 : MaskPartial ℕ := ⟨[(some (0, 1), 17), (some (0, 0), 25), (some (0, 4), 1), (none, 0)], 83953674, 34211076⟩
def boundary3032 : List Boundary := []
def cert3032 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree3032 : encodedSearch all diff 9 choices state3032 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3032 ?_ 20 state3032 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3032 ?_
  · intro b hb
    simp [boundary3032] at hb
  · decide
def state3038 : MaskPartial ℕ := ⟨[(some (0, 1), 18), (some (0, 0), 25), (some (0, 4), 1), (none, 0)], 84018186, 34865796⟩
def boundary3038 : List Boundary := []
def cert3038 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree3038 : encodedSearch all diff 9 choices state3038 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3038 ?_ 20 state3038 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3038 ?_
  · intro b hb
    simp [boundary3038] at hb
  · decide
def state3044 : MaskPartial ℕ := ⟨[(some (0, 1), 19), (some (0, 0), 25), (some (0, 4), 1), (none, 0)], 84148746, 36176196⟩
def boundary3044 : List Boundary := []
def cert3044 : SearchTree := .node [(16, .node []), (22, .node [])]
set_option maxRecDepth 10000 in
theorem tree3044 : encodedSearch all diff 9 choices state3044 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3044 ?_ 20 state3044 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3044 ?_
  · intro b hb
    simp [boundary3044] at hb
  · decide
def state3049 : MaskPartial ℕ := ⟨[(some (0, 1), 20), (some (0, 0), 25), (some (0, 4), 1), (none, 0)], 84410634, 38797476⟩
def boundary3049 : List Boundary := []
def cert3049 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree3049 : encodedSearch all diff 9 choices state3049 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3049 ?_ 20 state3049 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3049 ?_
  · intro b hb
    simp [boundary3049] at hb
  · decide
def state3054 : MaskPartial ℕ := ⟨[(some (0, 1), 21), (some (0, 0), 25), (some (0, 4), 1), (none, 0)], 84934794, 44040276⟩
def boundary3054 : List Boundary := []
def cert3054 : SearchTree := .node [(22, .node [])]
set_option maxRecDepth 10000 in
theorem tree3054 : encodedSearch all diff 9 choices state3054 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3054 ?_ 20 state3054 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3054 ?_
  · intro b hb
    simp [boundary3054] at hb
  · decide
def state3057 : MaskPartial ℕ := ⟨[(some (0, 1), 23), (some (0, 0), 25), (some (0, 4), 1), (none, 0)], 88080426, 41943060⟩
def boundary3057 : List Boundary := []
def cert3057 : SearchTree := .node [(20, .node [])]
set_option maxRecDepth 10000 in
theorem tree3057 : encodedSearch all diff 9 choices state3057 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary3057 ?_ 20 state3057 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3057 ?_
  · intro b hb
    simp [boundary3057] at hb
  · decide
end E34C.Mixed27
