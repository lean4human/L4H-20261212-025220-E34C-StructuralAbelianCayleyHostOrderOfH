import Mixed27CertPart0Bundle

namespace E34C.Mixed27
def state659 : MaskPartial ℕ := ⟨[(some (0, 0), 4), (some (0, 4), 1), (none, 0)], 83886090, 8388624⟩
def boundary659 : List Boundary := [(state629, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state633, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state638, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state643, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state658, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert659 : SearchTree := .node [(2, .node [(5, .node []), (7, .node []), (17, .node [])]), (6, .node [(7, .node []), (9, .node [])]), (8, .node [(5, .node [])]), (9, .node []), (10, .node []), (11, .node []), (12, .node []), (13, .node []), (15, .node [(18, .node [])]), (17, .node []), (18, .node []), (19, .node []), (20, .hole 0), (21, .hole 1), (22, .hole 2), (23, .hole 3), (25, .hole 4)]
set_option maxRecDepth 10000 in
theorem tree659 : encodedSearch all diff 9 choices state659 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary659 ?_ 20 state659 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert659 ?_
  · intro b hb
    simp only [boundary659, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree629
    · exact tree633
    · exact tree638
    · exact tree643
    · exact tree658
  · decide
def state744 : MaskPartial ℕ := ⟨[(some (0, 1), 20), (some (0, 0), 5), (some (0, 4), 1), (none, 0)], 76022034, 5279904⟩
def boundary744 : List Boundary := []
def cert744 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree744 : encodedSearch all diff 9 choices state744 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary744 ?_ 20 state744 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert744 ?_
  · intro b hb
    simp [boundary744] at hb
  · decide
def state753 : MaskPartial ℕ := ⟨[(some (0, 1), 21), (some (0, 0), 5), (some (0, 4), 1), (none, 0)], 76546194, 6359136⟩
def boundary753 : List Boundary := []
def cert753 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree753 : encodedSearch all diff 9 choices state753 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary753 ?_ 20 state753 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert753 ?_
  · intro b hb
    simp [boundary753] at hb
  · decide
def state756 : MaskPartial ℕ := ⟨[(some (0, 1), 22), (some (0, 0), 5), (some (0, 4), 1), (none, 0)], 77594706, 4326432⟩
def boundary756 : List Boundary := []
def cert756 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree756 : encodedSearch all diff 9 choices state756 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary756 ?_ 20 state756 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert756 ?_
  · intro b hb
    simp [boundary756] at hb
  · decide
def state769 : MaskPartial ℕ := ⟨[(some (0, 1), 24), (some (0, 0), 5), (some (0, 4), 1), (none, 0)], 75497490, 21496104⟩
def boundary769 : List Boundary := []
def cert769 : SearchTree := .node [(6, .node []), (25, .node [])]
set_option maxRecDepth 10000 in
theorem tree769 : encodedSearch all diff 9 choices state769 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary769 ?_ 20 state769 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert769 ?_
  · intro b hb
    simp [boundary769] at hb
  · decide
def state776 : MaskPartial ℕ := ⟨[(some (0, 1), 25), (some (0, 0), 5), (some (0, 4), 1), (none, 0)], 92274714, 38797476⟩
def boundary776 : List Boundary := []
def cert776 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree776 : encodedSearch all diff 9 choices state776 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary776 ?_ 20 state776 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert776 ?_
  · intro b hb
    simp [boundary776] at hb
  · decide
end E34C.Mixed27

namespace E34C.Mixed27
def state777 : MaskPartial ℕ := ⟨[(some (0, 0), 5), (some (0, 4), 1), (none, 0)], 75497490, 4194336⟩
def boundary777 : List Boundary := [(state744, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state753, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state756, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state769, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state776, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert777 : SearchTree := .node [(2, .node [(6, .node []), (25, .node [])]), (7, .node []), (8, .node []), (10, .node [(6, .node []), (14, .node [])]), (11, .node []), (12, .node []), (13, .node []), (15, .node [(19, .node [])]), (16, .node [(17, .node []), (20, .node [])]), (17, .node []), (18, .node []), (19, .node []), (20, .hole 0), (21, .hole 1), (22, .hole 2), (24, .hole 3), (25, .hole 4)]
set_option maxRecDepth 10000 in
theorem tree777 : encodedSearch all diff 9 choices state777 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary777 ?_ 20 state777 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert777 ?_
  · intro b hb
    simp only [boundary777, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree744
    · exact tree753
    · exact tree756
    · exact tree769
    · exact tree776
  · decide
def state845 : MaskPartial ℕ := ⟨[(some (0, 1), 15), (some (0, 0), 6), (some (0, 4), 1), (none, 0)], 71327778, 2396736⟩
def boundary845 : List Boundary := []
def cert845 : SearchTree := .node [(20, .node [])]
set_option maxRecDepth 10000 in
theorem tree845 : encodedSearch all diff 9 choices state845 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary845 ?_ 20 state845 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert845 ?_
  · intro b hb
    simp [boundary845] at hb
  · decide
def state857 : MaskPartial ℕ := ⟨[(some (0, 1), 18), (some (0, 0), 6), (some (0, 4), 1), (none, 0)], 71435298, 2396736⟩
def boundary857 : List Boundary := []
def cert857 : SearchTree := .node [(7, .node [])]
set_option maxRecDepth 10000 in
theorem tree857 : encodedSearch all diff 9 choices state857 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary857 ?_ 20 state857 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert857 ?_
  · intro b hb
    simp [boundary857] at hb
  · decide
def state861 : MaskPartial ℕ := ⟨[(some (0, 1), 19), (some (0, 0), 6), (some (0, 4), 1), (none, 0)], 71565858, 2646336⟩
def boundary861 : List Boundary := []
def cert861 : SearchTree := .node [(24, .node [])]
set_option maxRecDepth 10000 in
theorem tree861 : encodedSearch all diff 9 choices state861 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary861 ?_ 20 state861 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert861 ?_
  · intro b hb
    simp [boundary861] at hb
  · decide
def state866 : MaskPartial ℕ := ⟨[(some (0, 1), 20), (some (0, 0), 6), (some (0, 4), 1), (none, 0)], 71827746, 3170496⟩
def boundary866 : List Boundary := []
def cert866 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree866 : encodedSearch all diff 9 choices state866 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary866 ?_ 20 state866 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert866 ?_
  · intro b hb
    simp [boundary866] at hb
  · decide
def state870 : MaskPartial ℕ := ⟨[(some (0, 1), 21), (some (0, 0), 6), (some (0, 4), 1), (none, 0)], 72351906, 2134080⟩
def boundary870 : List Boundary := []
def cert870 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree870 : encodedSearch all diff 9 choices state870 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary870 ?_ 20 state870 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert870 ?_
  · intro b hb
    simp [boundary870] at hb
  · decide
def state884 : MaskPartial ℕ := ⟨[(some (0, 1), 23), (some (0, 0), 6), (some (0, 4), 1), (none, 0)], 71303202, 10617936⟩
def boundary884 : List Boundary := []
def cert884 : SearchTree := .node [(7, .node []), (24, .node [])]
set_option maxRecDepth 10000 in
theorem tree884 : encodedSearch all diff 9 choices state884 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary884 ?_ 20 state884 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert884 ?_
  · intro b hb
    simp [boundary884] at hb
  · decide
def state891 : MaskPartial ℕ := ⟨[(some (0, 1), 24), (some (0, 0), 6), (some (0, 4), 1), (none, 0)], 79691826, 19137096⟩
def boundary891 : List Boundary := []
def cert891 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree891 : encodedSearch all diff 9 choices state891 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary891 ?_ 20 state891 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert891 ?_
  · intro b hb
    simp [boundary891] at hb
  · decide
def state896 : MaskPartial ℕ := ⟨[(some (0, 1), 25), (some (0, 0), 6), (some (0, 4), 1), (none, 0)], 88080426, 36176196⟩
def boundary896 : List Boundary := []
def cert896 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree896 : encodedSearch all diff 9 choices state896 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary896 ?_ 20 state896 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert896 ?_
  · intro b hb
    simp [boundary896] at hb
  · decide
end E34C.Mixed27

namespace E34C.Mixed27
def state897 : MaskPartial ℕ := ⟨[(some (0, 0), 6), (some (0, 4), 1), (none, 0)], 71303202, 2097216⟩
def boundary897 : List Boundary := [(state845, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state857, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state861, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state866, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state870, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state884, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state891, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state896, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert897 : SearchTree := .node [(2, .node [(7, .node []), (24, .node [])]), (3, .node [(4, .node []), (7, .node []), (8, .node [])]), (4, .node [(7, .node []), (9, .node [])]), (8, .node []), (9, .node []), (10, .node [(11, .node []), (15, .node [])]), (12, .node [(7, .node [])]), (13, .node []), (15, .hole 0), (16, .node []), (18, .hole 1), (19, .hole 2), (20, .hole 3), (21, .hole 4), (23, .hole 5), (24, .hole 6), (25, .hole 7)]
set_option maxRecDepth 10000 in
theorem tree897 : encodedSearch all diff 9 choices state897 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary897 ?_ 20 state897 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert897 ?_
  · intro b hb
    simp only [boundary897, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree845
    · exact tree857
    · exact tree861
    · exact tree866
    · exact tree870
    · exact tree884
    · exact tree891
    · exact tree896
  · decide
def state960 : MaskPartial ℕ := ⟨[(some (0, 1), 17), (some (0, 0), 7), (some (0, 4), 1), (none, 0)], 69273666, 1180800⟩
def boundary960 : List Boundary := []
def cert960 : SearchTree := .node [(18, .node []), (23, .node [])]
set_option maxRecDepth 10000 in
theorem tree960 : encodedSearch all diff 9 choices state960 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary960 ?_ 20 state960 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert960 ?_
  · intro b hb
    simp [boundary960] at hb
  · decide
def state967 : MaskPartial ℕ := ⟨[(some (0, 1), 18), (some (0, 0), 7), (some (0, 4), 1), (none, 0)], 69338178, 1378944⟩
def boundary967 : List Boundary := []
def cert967 : SearchTree := .node [(12, .node [])]
set_option maxRecDepth 10000 in
theorem tree967 : encodedSearch all diff 9 choices state967 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary967 ?_ 20 state967 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert967 ?_
  · intro b hb
    simp [boundary967] at hb
  · decide
def state973 : MaskPartial ℕ := ⟨[(some (0, 1), 19), (some (0, 0), 7), (some (0, 4), 1), (none, 0)], 69468738, 1610112⟩
def boundary973 : List Boundary := []
def cert973 : SearchTree := .node [(25, .node [])]
set_option maxRecDepth 10000 in
theorem tree973 : encodedSearch all diff 9 choices state973 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary973 ?_ 20 state973 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert973 ?_
  · intro b hb
    simp [boundary973] at hb
  · decide
def state988 : MaskPartial ℕ := ⟨[(some (0, 1), 22), (some (0, 0), 7), (some (0, 4), 1), (none, 0)], 69206082, 5279904⟩
def boundary988 : List Boundary := []
def cert988 : SearchTree := .node [(8, .node []), (23, .node [])]
set_option maxRecDepth 10000 in
theorem tree988 : encodedSearch all diff 9 choices state988 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary988 ?_ 20 state988 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert988 ?_
  · intro b hb
    simp [boundary988] at hb
  · decide
def state993 : MaskPartial ℕ := ⟨[(some (0, 1), 23), (some (0, 0), 7), (some (0, 4), 1), (none, 0)], 73400418, 9504912⟩
def boundary993 : List Boundary := []
def cert993 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree993 : encodedSearch all diff 9 choices state993 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary993 ?_ 20 state993 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert993 ?_
  · intro b hb
    simp [boundary993] at hb
  · decide
def state1001 : MaskPartial ℕ := ⟨[(some (0, 1), 24), (some (0, 0), 7), (some (0, 4), 1), (none, 0)], 77594706, 17958024⟩
def boundary1001 : List Boundary := []
def cert1001 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree1001 : encodedSearch all diff 9 choices state1001 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1001 ?_ 20 state1001 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1001 ?_
  · intro b hb
    simp [boundary1001] at hb
  · decide
def state1005 : MaskPartial ℕ := ⟨[(some (0, 1), 25), (some (0, 0), 7), (some (0, 4), 1), (none, 0)], 85983306, 34865796⟩
def boundary1005 : List Boundary := []
def cert1005 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree1005 : encodedSearch all diff 9 choices state1005 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1005 ?_ 20 state1005 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1005 ?_
  · intro b hb
    simp [boundary1005] at hb
  · decide
end E34C.Mixed27

namespace E34C.Mixed27
def state1006 : MaskPartial ℕ := ⟨[(some (0, 0), 7), (some (0, 4), 1), (none, 0)], 69206082, 1048704⟩
def boundary1006 : List Boundary := [(state960, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state967, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state973, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state988, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state993, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1001, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1005, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert1006 : SearchTree := .node [(2, .node [(3, .node []), (8, .node []), (18, .node []), (23, .node [])]), (3, .node [(5, .node []), (9, .node [])]), (5, .node []), (9, .node []), (10, .node []), (11, .node []), (12, .node [(13, .node []), (18, .node []), (23, .node [])]), (15, .node []), (16, .node []), (17, .hole 0), (18, .hole 1), (19, .hole 2), (20, .node []), (22, .hole 3), (23, .hole 4), (24, .hole 5), (25, .hole 6)]
set_option maxRecDepth 10000 in
theorem tree1006 : encodedSearch all diff 9 choices state1006 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1006 ?_ 20 state1006 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1006 ?_
  · intro b hb
    simp only [boundary1006, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree960
    · exact tree967
    · exact tree973
    · exact tree988
    · exact tree993
    · exact tree1001
    · exact tree1005
  · decide
def state1060 : MaskPartial ℕ := ⟨[(some (0, 2), 22), (some (0, 1), 2), (some (0, 0), 8), (some (0, 4), 1), (none, 0)], 68182146, 40370532⟩
def boundary1060 : List Boundary := []
def cert1060 : SearchTree := .node [(9, .node [(13, .node [(6, .node [])]), (20, .node [(6, .node []), (19, .node [])]), (26, .node [(6, .node []), (12, .node [])])])]
set_option maxRecDepth 10000 in
theorem tree1060 : encodedSearch all diff 9 choices state1060 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1060 ?_ 20 state1060 [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1060 ?_
  · intro b hb
    simp [boundary1060] at hb
  · decide
end E34C.Mixed27
