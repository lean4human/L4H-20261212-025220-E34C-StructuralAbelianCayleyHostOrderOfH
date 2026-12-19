import Mixed27CertPart4Bundle

namespace E34C.Mixed27
def state1063 : MaskPartial ℕ := ⟨[(some (0, 1), 2), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 68157570, 36176196⟩
def boundary1063 : List Boundary := [(state1060, [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert1063 : SearchTree := .node [(5, .node []), (9, .node [(22, .node [(13, .node [(6, .node [])]), (20, .node [(6, .node []), (19, .node [])]), (26, .node [(6, .node []), (12, .node [])])])]), (22, .hole 0)]
set_option maxRecDepth 10000 in
theorem tree1063 : encodedSearch all diff 9 choices state1063 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1063 ?_ 20 state1063 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1063 ?_
  · intro b hb
    simp only [boundary1063, List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1060
  · decide
def state1151 : MaskPartial ℕ := ⟨[(some (0, 1), 24), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 76546194, 17369352⟩
def boundary1151 : List Boundary := []
def cert1151 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree1151 : encodedSearch all diff 9 choices state1151 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1151 ?_ 20 state1151 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1151 ?_
  · intro b hb
    simp [boundary1151] at hb
  · decide
def state1156 : MaskPartial ℕ := ⟨[(some (0, 1), 25), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 84934794, 34211076⟩
def boundary1156 : List Boundary := []
def cert1156 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree1156 : encodedSearch all diff 9 choices state1156 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1156 ?_ 20 state1156 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1156 ?_
  · intro b hb
    simp [boundary1156] at hb
  · decide
def state1157 : MaskPartial ℕ := ⟨[(some (0, 0), 8), (some (0, 4), 1), (none, 0)], 68157570, 524544⟩
def boundary1157 : List Boundary := [(state1063, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1151, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1156, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert1157 : SearchTree := .node [(2, .hole 0), (3, .node []), (4, .node [(5, .node [])]), (5, .node []), (6, .node []), (10, .node [(17, .node [])]), (11, .node []), (12, .node []), (13, .node []), (16, .node [(9, .node [])]), (17, .node []), (19, .node []), (21, .node [(9, .node [])]), (22, .node [(15, .node [])]), (23, .node []), (24, .hole 1), (25, .hole 2)]
set_option maxRecDepth 10000 in
theorem tree1157 : encodedSearch all diff 9 choices state1157 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1157 ?_ 20 state1157 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1157 ?_
  · intro b hb
    simp only [boundary1157, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree1063
    · exact tree1151
    · exact tree1156
  · decide
def state1258 : MaskPartial ℕ := ⟨[(some (0, 1), 22), (some (0, 0), 9), (some (0, 4), 1), (none, 0)], 69730626, 4481568⟩
def boundary1258 : List Boundary := []
def cert1258 : SearchTree := .node [(15, .node [])]
set_option maxRecDepth 10000 in
theorem tree1258 : encodedSearch all diff 9 choices state1258 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1258 ?_ 20 state1258 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1258 ?_
  · intro b hb
    simp [boundary1258] at hb
  · decide
def state1271 : MaskPartial ℕ := ⟨[(some (0, 1), 24), (some (0, 0), 9), (some (0, 4), 1), (none, 0)], 76022034, 17076744⟩
def boundary1271 : List Boundary := []
def cert1271 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree1271 : encodedSearch all diff 9 choices state1271 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1271 ?_ 20 state1271 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1271 ?_
  · intro b hb
    simp [boundary1271] at hb
  · decide
def state1277 : MaskPartial ℕ := ⟨[(some (0, 1), 25), (some (0, 0), 9), (some (0, 4), 1), (none, 0)], 84410634, 33884676⟩
def boundary1277 : List Boundary := []
def cert1277 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree1277 : encodedSearch all diff 9 choices state1277 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1277 ?_ 20 state1277 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1277 ?_
  · intro b hb
    simp [boundary1277] at hb
  · decide
end E34C.Mixed27

namespace E34C.Mixed27
def state1278 : MaskPartial ℕ := ⟨[(some (0, 0), 9), (some (0, 4), 1), (none, 0)], 67633410, 262656⟩
def boundary1278 : List Boundary := [(state1258, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1271, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1277, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert1278 : SearchTree := .node [(2, .node [(10, .node [])]), (3, .node []), (4, .node []), (6, .node []), (7, .node []), (11, .node []), (12, .node []), (13, .node []), (15, .node [(22, .node []), (23, .node [])]), (16, .node []), (18, .node []), (20, .node [(21, .node [])]), (21, .node [(22, .node [])]), (22, .hole 0), (23, .node []), (24, .hole 1), (25, .hole 2)]
set_option maxRecDepth 10000 in
theorem tree1278 : encodedSearch all diff 9 choices state1278 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1278 ?_ 20 state1278 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1278 ?_
  · intro b hb
    simp only [boundary1278, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree1258
    · exact tree1271
    · exact tree1277
  · decide
def state1347 : MaskPartial ℕ := ⟨[(some (0, 1), 15), (some (0, 0), 10), (some (0, 4), 1), (none, 0)], 67396098, 4363296⟩
def boundary1347 : List Boundary := []
def cert1347 : SearchTree := .node [(24, .node [])]
set_option maxRecDepth 10000 in
theorem tree1347 : encodedSearch all diff 9 choices state1347 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1347 ?_ 20 state1347 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1347 ?_
  · intro b hb
    simp [boundary1347] at hb
  · decide
def state1352 : MaskPartial ℕ := ⟨[(some (0, 1), 16), (some (0, 0), 10), (some (0, 4), 1), (none, 0)], 67408386, 2296896⟩
def boundary1352 : List Boundary := []
def cert1352 : SearchTree := .node [(25, .node [])]
set_option maxRecDepth 10000 in
theorem tree1352 : encodedSearch all diff 9 choices state1352 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1352 ?_ 20 state1352 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1352 ?_
  · intro b hb
    simp [boundary1352] at hb
  · decide
def state1356 : MaskPartial ℕ := ⟨[(some (0, 1), 17), (some (0, 0), 10), (some (0, 4), 1), (none, 0)], 67439106, 1180800⟩
def boundary1356 : List Boundary := []
def cert1356 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree1356 : encodedSearch all diff 9 choices state1356 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1356 ?_ 20 state1356 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1356 ?_
  · intro b hb
    simp [boundary1356] at hb
  · decide
def state1362 : MaskPartial ℕ := ⟨[(some (0, 1), 20), (some (0, 0), 10), (some (0, 4), 1), (none, 0)], 67896066, 1180800⟩
def boundary1362 : List Boundary := []
def cert1362 : SearchTree := .node [(11, .node [])]
set_option maxRecDepth 10000 in
theorem tree1362 : encodedSearch all diff 9 choices state1362 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1362 ?_ 20 state1362 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1362 ?_
  · intro b hb
    simp [boundary1362] at hb
  · decide
def state1368 : MaskPartial ℕ := ⟨[(some (0, 1), 21), (some (0, 0), 10), (some (0, 4), 1), (none, 0)], 68420226, 2296896⟩
def boundary1368 : List Boundary := []
def cert1368 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree1368 : encodedSearch all diff 9 choices state1368 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1368 ?_ 20 state1368 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1368 ?_
  · intro b hb
    simp [boundary1368] at hb
  · decide
def state1373 : MaskPartial ℕ := ⟨[(some (0, 1), 22), (some (0, 0), 10), (some (0, 4), 1), (none, 0)], 69468738, 4363296⟩
def boundary1373 : List Boundary := []
def cert1373 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree1373 : encodedSearch all diff 9 choices state1373 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1373 ?_ 20 state1373 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1373 ?_
  · intro b hb
    simp [boundary1373] at hb
  · decide
def state1377 : MaskPartial ℕ := ⟨[(some (0, 1), 23), (some (0, 0), 10), (some (0, 4), 1), (none, 0)], 71565858, 8545296⟩
def boundary1377 : List Boundary := []
def cert1377 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree1377 : encodedSearch all diff 9 choices state1377 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1377 ?_ 20 state1377 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1377 ?_
  · intro b hb
    simp [boundary1377] at hb
  · decide
def state1382 : MaskPartial ℕ := ⟨[(some (0, 1), 24), (some (0, 0), 10), (some (0, 4), 1), (none, 0)], 75760146, 16933896⟩
def boundary1382 : List Boundary := []
def cert1382 : SearchTree := .node [(6, .node [])]
set_option maxRecDepth 10000 in
theorem tree1382 : encodedSearch all diff 9 choices state1382 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1382 ?_ 20 state1382 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1382 ?_
  · intro b hb
    simp [boundary1382] at hb
  · decide
def state1386 : MaskPartial ℕ := ⟨[(some (0, 1), 25), (some (0, 0), 10), (some (0, 4), 1), (none, 0)], 84148746, 33723396⟩
def boundary1386 : List Boundary := []
def cert1386 : SearchTree := .node [(7, .node [])]
set_option maxRecDepth 10000 in
theorem tree1386 : encodedSearch all diff 9 choices state1386 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1386 ?_ 20 state1386 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1386 ?_
  · intro b hb
    simp [boundary1386] at hb
  · decide
end E34C.Mixed27

namespace E34C.Mixed27
def state1387 : MaskPartial ℕ := ⟨[(some (0, 0), 10), (some (0, 4), 1), (none, 0)], 67371522, 132096⟩
def boundary1387 : List Boundary := [(state1347, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1352, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1356, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1362, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1368, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1373, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1377, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1382, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1386, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert1387 : SearchTree := .node [(2, .node [(3, .node []), (11, .node [])]), (3, .node [(12, .node [])]), (4, .node []), (5, .node [(6, .node []), (14, .node [])]), (6, .node [(11, .node []), (15, .node [])]), (7, .node []), (8, .node [(17, .node [])]), (12, .node [(21, .node [])]), (13, .node [(25, .node [])]), (15, .hole 0), (16, .hole 1), (17, .hole 2), (20, .hole 3), (21, .hole 4), (22, .hole 5), (23, .hole 6), (24, .hole 7), (25, .hole 8)]
set_option maxRecDepth 10000 in
theorem tree1387 : encodedSearch all diff 9 choices state1387 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1387 ?_ 20 state1387 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1387 ?_
  · intro b hb
    simp only [boundary1387, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1347
    · exact tree1352
    · exact tree1356
    · exact tree1362
    · exact tree1368
    · exact tree1373
    · exact tree1377
    · exact tree1382
    · exact tree1386
  · decide
def state1475 : MaskPartial ℕ := ⟨[(some (0, 1), 20), (some (0, 0), 11), (some (0, 4), 1), (none, 0)], 67765506, 1378944⟩
def boundary1475 : List Boundary := []
def cert1475 : SearchTree := .node [(3, .node []), (12, .node []), (21, .node [])]
set_option maxRecDepth 10000 in
theorem tree1475 : encodedSearch all diff 9 choices state1475 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1475 ?_ 20 state1475 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1475 ?_
  · intro b hb
    simp [boundary1475] at hb
  · decide
def state1481 : MaskPartial ℕ := ⟨[(some (0, 1), 22), (some (0, 0), 11), (some (0, 4), 1), (none, 0)], 69338178, 4261920⟩
def boundary1481 : List Boundary := []
def cert1481 : SearchTree := .node [(12, .node [])]
set_option maxRecDepth 10000 in
theorem tree1481 : encodedSearch all diff 9 choices state1481 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1481 ?_ 20 state1481 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1481 ?_
  · intro b hb
    simp [boundary1481] at hb
  · decide
def state1486 : MaskPartial ℕ := ⟨[(some (0, 1), 23), (some (0, 0), 11), (some (0, 4), 1), (none, 0)], 71435298, 8493072⟩
def boundary1486 : List Boundary := []
def cert1486 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree1486 : encodedSearch all diff 9 choices state1486 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1486 ?_ 20 state1486 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1486 ?_
  · intro b hb
    simp [boundary1486] at hb
  · decide
def state1490 : MaskPartial ℕ := ⟨[(some (0, 1), 24), (some (0, 0), 11), (some (0, 4), 1), (none, 0)], 75629586, 16869384⟩
def boundary1490 : List Boundary := []
def cert1490 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree1490 : encodedSearch all diff 9 choices state1490 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1490 ?_ 20 state1490 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1490 ?_
  · intro b hb
    simp [boundary1490] at hb
  · decide
def state1494 : MaskPartial ℕ := ⟨[(some (0, 1), 25), (some (0, 0), 11), (some (0, 4), 1), (none, 0)], 84018186, 33646596⟩
def boundary1494 : List Boundary := []
def cert1494 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree1494 : encodedSearch all diff 9 choices state1494 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1494 ?_ 20 state1494 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1494 ?_
  · intro b hb
    simp [boundary1494] at hb
  · decide
end E34C.Mixed27

namespace E34C.Mixed27
def state1495 : MaskPartial ℕ := ⟨[(some (0, 0), 11), (some (0, 4), 1), (none, 0)], 67240962, 67584⟩
def boundary1495 : List Boundary := [(state1475, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1481, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1486, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1490, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1494, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert1495 : SearchTree := .node [(2, .node [(3, .node []), (12, .node []), (21, .node [])]), (3, .node [(20, .node [])]), (4, .node []), (5, .node []), (7, .node []), (8, .node []), (9, .node []), (13, .node []), (15, .node [(25, .node [])]), (16, .node []), (18, .node [(12, .node [])]), (19, .node [(20, .node [])]), (20, .hole 0), (22, .hole 1), (23, .hole 2), (24, .hole 3), (25, .hole 4)]
set_option maxRecDepth 10000 in
theorem tree1495 : encodedSearch all diff 9 choices state1495 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1495 ?_ 20 state1495 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1495 ?_
  · intro b hb
    simp only [boundary1495, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree1475
    · exact tree1481
    · exact tree1486
    · exact tree1490
    · exact tree1494
  · decide
def state1563 : MaskPartial ℕ := ⟨[(some (0, 1), 15), (some (0, 0), 12), (some (0, 4), 1), (none, 0)], 67201026, 16814088⟩
def boundary1563 : List Boundary := []
def cert1563 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree1563 : encodedSearch all diff 9 choices state1563 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1563 ?_ 20 state1563 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1563 ?_
  · intro b hb
    simp [boundary1563] at hb
  · decide
def state1576 : MaskPartial ℕ := ⟨[(some (0, 1), 17), (some (0, 0), 12), (some (0, 4), 1), (none, 0)], 67176450, 4363296⟩
def boundary1576 : List Boundary := []
def cert1576 : SearchTree := .node [(13, .node []), (18, .node []), (23, .node [])]
set_option maxRecDepth 10000 in
theorem tree1576 : encodedSearch all diff 9 choices state1576 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1576 ?_ 20 state1576 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1576 ?_
  · intro b hb
    simp [boundary1576] at hb
  · decide
def state1583 : MaskPartial ℕ := ⟨[(some (0, 1), 18), (some (0, 0), 12), (some (0, 4), 1), (none, 0)], 67308546, 2396736⟩
def boundary1583 : List Boundary := []
def cert1583 : SearchTree := .node [(7, .node [])]
set_option maxRecDepth 10000 in
theorem tree1583 : encodedSearch all diff 9 choices state1583 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1583 ?_ 20 state1583 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1583 ?_
  · intro b hb
    simp [boundary1583] at hb
  · decide
def state1588 : MaskPartial ℕ := ⟨[(some (0, 1), 19), (some (0, 0), 12), (some (0, 4), 1), (none, 0)], 67439106, 1610112⟩
def boundary1588 : List Boundary := []
def cert1588 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree1588 : encodedSearch all diff 9 choices state1588 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1588 ?_ 20 state1588 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1588 ?_
  · intro b hb
    simp [boundary1588] at hb
  · decide
def state1596 : MaskPartial ℕ := ⟨[(some (0, 1), 21), (some (0, 0), 12), (some (0, 4), 1), (none, 0)], 68225154, 2396736⟩
def boundary1596 : List Boundary := []
def cert1596 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree1596 : encodedSearch all diff 9 choices state1596 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1596 ?_ 20 state1596 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1596 ?_
  · intro b hb
    simp [boundary1596] at hb
  · decide
def state1600 : MaskPartial ℕ := ⟨[(some (0, 1), 22), (some (0, 0), 12), (some (0, 4), 1), (none, 0)], 69273666, 4363296⟩
def boundary1600 : List Boundary := []
def cert1600 : SearchTree := .node [(23, .node [])]
set_option maxRecDepth 10000 in
theorem tree1600 : encodedSearch all diff 9 choices state1600 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1600 ?_ 20 state1600 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1600 ?_
  · intro b hb
    simp [boundary1600] at hb
  · decide
def state1606 : MaskPartial ℕ := ⟨[(some (0, 1), 24), (some (0, 0), 12), (some (0, 4), 1), (none, 0)], 75565074, 16814088⟩
def boundary1606 : List Boundary := []
def cert1606 : SearchTree := .node [(13, .node [])]
set_option maxRecDepth 10000 in
theorem tree1606 : encodedSearch all diff 9 choices state1606 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1606 ?_ 20 state1606 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1606 ?_
  · intro b hb
    simp [boundary1606] at hb
  · decide
def state1611 : MaskPartial ℕ := ⟨[(some (0, 1), 25), (some (0, 0), 12), (some (0, 4), 1), (none, 0)], 83953674, 33615876⟩
def boundary1611 : List Boundary := []
def cert1611 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree1611 : encodedSearch all diff 9 choices state1611 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1611 ?_ 20 state1611 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1611 ?_
  · intro b hb
    simp [boundary1611] at hb
  · decide
end E34C.Mixed27
