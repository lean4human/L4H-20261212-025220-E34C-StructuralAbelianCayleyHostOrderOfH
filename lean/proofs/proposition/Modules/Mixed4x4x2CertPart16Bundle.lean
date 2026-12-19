import Mixed4x4x2CertPart12Bundle

namespace E34C.Mixed4x4x2
def state3894 : MaskPartial ℕ := ⟨[(some (0, 1), 4), (some (0, 0), 16), (some (0, 4), 2), (none, 0)], 4456516, 1114128⟩
def boundary3894 : List Boundary := []
def cert3894 : SearchTree := .node [(1, .node []), (10, .node [])]
set_option maxRecDepth 10000 in
theorem tree3894 : encodedSearch all diff 19 choices state3894 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary3894 ?_ 20 state3894 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3894 ?_
  · intro b hb
    simp [boundary3894] at hb
  · decide
def state3932 : MaskPartial ℕ := ⟨[(some (0, 1), 8), (some (0, 0), 16), (some (0, 4), 2), (none, 0)], 71581764, 16843008⟩
def boundary3932 : List Boundary := []
def cert3932 : SearchTree := .node [(10, .node [(30, .node [])]), (30, .node [(10, .node [])])]
set_option maxRecDepth 10000 in
theorem tree3932 : encodedSearch all diff 19 choices state3932 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary3932 ?_ 20 state3932 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3932 ?_
  · intro b hb
    simp [boundary3932] at hb
  · decide
def state3943 : MaskPartial ℕ := ⟨[(some (0, 1), 20), (some (0, 0), 16), (some (0, 4), 2), (none, 0)], 4456516, 1114128⟩
def boundary3943 : List Boundary := []
def cert3943 : SearchTree := .node [(1, .node [(3, .node []), (7, .node [])]), (3, .node [(1, .node []), (5, .node [])])]
set_option maxRecDepth 10000 in
theorem tree3943 : encodedSearch all diff 19 choices state3943 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary3943 ?_ 20 state3943 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3943 ?_
  · intro b hb
    simp [boundary3943] at hb
  · decide
def state3944 : MaskPartial ℕ := ⟨[(some (0, 0), 16), (some (0, 4), 2), (none, 0)], 4456516, 65536⟩
def boundary3944 : List Boundary := [(state3894, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3932, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3943, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert3944 : SearchTree := .node [(1, .node [(19, .node [(21, .node []), (23, .node [])]), (21, .node [(19, .node []), (23, .node [])]), (23, .node [(19, .node []), (21, .node [])])]), (3, .node [(5, .node [(17, .node [])]), (17, .node [(5, .node []), (21, .node [])]), (21, .node [(17, .node [])])]), (4, .hole 0), (8, .hole 1), (10, .node []), (20, .hole 2)]
set_option maxRecDepth 10000 in
theorem tree3944 : encodedSearch all diff 19 choices state3944 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary3944 ?_ 20 state3944 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert3944 ?_
  · intro b hb
    simp only [boundary3944, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree3894
    · exact tree3932
    · exact tree3943
  · decide
def state4222 : MaskPartial ℕ := ⟨[(some (0, 2), 23), (some (0, 1), 3), (some (0, 0), 18), (some (0, 4), 2), (none, 0)], 1114214, 15597704⟩
def boundary4222 : List Boundary := []
def cert4222 : SearchTree := .node [(19, .node [])]
set_option maxRecDepth 10000 in
theorem tree4222 : encodedSearch all diff 19 choices state4222 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary4222 ?_ 20 state4222 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert4222 ?_
  · intro b hb
    simp [boundary4222] at hb
  · decide
end E34C.Mixed4x4x2

namespace E34C.Mixed4x4x2
def state4223 : MaskPartial ℕ := ⟨[(some (0, 1), 3), (some (0, 0), 18), (some (0, 4), 2), (none, 0)], 65606, 4587656⟩
def boundary4223 : List Boundary := [(state4222, [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert4223 : SearchTree := .node [(5, .node [(7, .node []), (22, .node [])]), (7, .node [(5, .node []), (19, .node []), (20, .node [])]), (19, .node [(7, .node []), (22, .node []), (23, .node [])]), (20, .node [(7, .node []), (22, .node [])]), (22, .node [(5, .node []), (19, .node []), (20, .node [])]), (23, .hole 0)]
set_option maxRecDepth 10000 in
theorem tree4223 : encodedSearch all diff 19 choices state4223 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary4223 ?_ 20 state4223 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert4223 ?_
  · intro b hb
    simp only [boundary4223, List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4222
  · decide
def state4371 : MaskPartial ℕ := ⟨[(some (0, 1), 8), (some (0, 0), 18), (some (0, 4), 2), (none, 0)], 67190852, 1094976768⟩
def boundary4371 : List Boundary := []
def cert4371 : SearchTree := .node [(12, .node [(24, .node [])]), (20, .node [(22, .node []), (24, .node [])]), (22, .node [(20, .node [])]), (24, .node [(12, .node []), (20, .node [])])]
set_option maxRecDepth 10000 in
theorem tree4371 : encodedSearch all diff 19 choices state4371 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary4371 ?_ 20 state4371 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert4371 ?_
  · intro b hb
    simp [boundary4371] at hb
  · decide
def state4442 : MaskPartial ℕ := ⟨[(some (0, 1), 22), (some (0, 0), 18), (some (0, 4), 2), (none, 0)], 1114180, 4456464⟩
def boundary4442 : List Boundary := []
def cert4442 : SearchTree := .node [(1, .node [(3, .node []), (7, .node [])]), (3, .node [(1, .node []), (5, .node [])])]
set_option maxRecDepth 10000 in
theorem tree4442 : encodedSearch all diff 19 choices state4442 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary4442 ?_ 20 state4442 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert4442 ?_
  · intro b hb
    simp [boundary4442] at hb
  · decide
end E34C.Mixed4x4x2

namespace E34C.Mixed4x4x2
def state4443 : MaskPartial ℕ := ⟨[(some (0, 0), 18), (some (0, 4), 2), (none, 0)], 65604, 4456448⟩
def boundary4443 : List Boundary := [(state4223, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state4371, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state4442, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert4443 : SearchTree := .node [(1, .node [(17, .node [(20, .node []), (21, .node [])]), (20, .node [(17, .node [])]), (21, .node [(17, .node [])])]), (3, .hole 0), (4, .node [(1, .node [(20, .node [])]), (8, .node [(20, .node [])]), (20, .node [(1, .node []), (8, .node [])])]), (8, .hole 1), (22, .hole 2)]
set_option maxRecDepth 10000 in
theorem tree4443 : encodedSearch all diff 19 choices state4443 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary4443 ?_ 20 state4443 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert4443 ?_
  · intro b hb
    simp only [boundary4443, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree4223
    · exact tree4371
    · exact tree4442
  · decide
def state4444 : MaskPartial ℕ := ⟨[(some (0, 4), 2), (none, 0)], 68, 0⟩
def boundary4444 : List Boundary := [(state1692, [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2579, [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2760, [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3782, [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state3944, [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state4443, [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert4444 : SearchTree := .node [(1, .hole 0), (3, .hole 1), (4, .hole 2), (8, .hole 3), (16, .hole 4), (18, .hole 5)]
set_option maxRecDepth 10000 in
theorem tree4444 : encodedSearch all diff 19 choices state4444 [some (0, 0), some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary4444 ?_ 20 state4444 [some (0, 0), some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert4444 ?_
  · intro b hb
    simp only [boundary4444, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1692
    · exact tree2579
    · exact tree2760
    · exact tree3782
    · exact tree3944
    · exact tree4443
  · decide
def state4580 : MaskPartial ℕ := ⟨[(some (0, 1), 16), (some (0, 0), 1), (some (0, 4), 4), (none, 0)], 1048624, 196610⟩
def boundary4580 : List Boundary := []
def cert4580 : SearchTree := .node [(2, .node [(6, .node []), (21, .node []), (23, .node [])]), (21, .node [(2, .node [])])]
set_option maxRecDepth 10000 in
theorem tree4580 : encodedSearch all diff 19 choices state4580 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary4580 ?_ 20 state4580 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert4580 ?_
  · intro b hb
    simp [boundary4580] at hb
  · decide
def state4679 : MaskPartial ℕ := ⟨[(some (0, 1), 17), (some (0, 0), 1), (some (0, 4), 4), (none, 0)], 2097200, 196610⟩
def boundary4679 : List Boundary := []
def cert4679 : SearchTree := .node [(2, .node [(6, .node []), (20, .node []), (22, .node [])]), (8, .node [(12, .node []), (28, .node [])]), (10, .node [(14, .node []), (30, .node [])]), (20, .node [(2, .node [])])]
set_option maxRecDepth 10000 in
theorem tree4679 : encodedSearch all diff 19 choices state4679 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary4679 ?_ 20 state4679 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert4679 ?_
  · intro b hb
    simp [boundary4679] at hb
  · decide
end E34C.Mixed4x4x2

namespace E34C.Mixed4x4x2
def state4680 : MaskPartial ℕ := ⟨[(some (0, 0), 1), (some (0, 4), 4), (none, 0)], 48, 2⟩
def boundary4680 : List Boundary := [(state4580, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state4679, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert4680 : SearchTree := .node [(8, .node [(2, .node []), (13, .node [(29, .node [(16, .node []), (21, .node []), (28, .node [])])]), (20, .node []), (21, .node []), (29, .node [(13, .node [(16, .node []), (21, .node []), (28, .node [])])])]), (16, .hole 0), (17, .hole 1)]
set_option maxRecDepth 10000 in
theorem tree4680 : encodedSearch all diff 19 choices state4680 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary4680 ?_ 20 state4680 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert4680 ?_
  · intro b hb
    simp only [boundary4680, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree4580
    · exact tree4679
  · decide
def state4923 : MaskPartial ℕ := ⟨[(some (0, 2), 21), (some (0, 1), 9), (some (0, 0), 8), (some (0, 4), 4), (none, 0)], 805318672, 52560642⟩
def boundary4923 : List Boundary := []
def cert4923 : SearchTree := .node [(5, .node [(16, .node []), (28, .node []), (29, .node [])])]
set_option maxRecDepth 10000 in
theorem tree4923 : encodedSearch all diff 19 choices state4923 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary4923 ?_ 20 state4923 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert4923 ?_
  · intro b hb
    simp [boundary4923] at hb
  · decide
def state4924 : MaskPartial ℕ := ⟨[(some (0, 1), 9), (some (0, 0), 8), (some (0, 4), 4), (none, 0)], 805318672, 50332418⟩
def boundary4924 : List Boundary := [(state4923, [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert4924 : SearchTree := .node [(5, .node [(20, .node [(17, .node []), (28, .node []), (29, .node [])]), (21, .node [(16, .node []), (28, .node []), (29, .node [])])]), (10, .node []), (20, .node [(5, .node [(17, .node []), (28, .node []), (29, .node [])])]), (21, .hole 0)]
set_option maxRecDepth 10000 in
theorem tree4924 : encodedSearch all diff 19 choices state4924 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 32 diff shifts shifts_sound 19 choices choices_bound boundary4924 ?_ 20 state4924 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert4924 ?_
  · intro b hb
    simp only [boundary4924, List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4923
  · decide
end E34C.Mixed4x4x2
