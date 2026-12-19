import Mixed27CertPart8Bundle

namespace E34C.Mixed27
def state1612 : MaskPartial ℕ := ⟨[(some (0, 0), 12), (some (0, 4), 1), (none, 0)], 67176450, 36864⟩
def boundary1612 : List Boundary := [(state1563, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1576, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1583, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1588, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1596, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1600, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1606, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1611, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert1612 : SearchTree := .node [(2, .node [(3, .node []), (7, .node []), (13, .node []), (18, .node []), (23, .node [])]), (3, .node []), (4, .node []), (5, .node []), (6, .node [(7, .node [])]), (7, .node [(13, .node []), (18, .node []), (23, .node [])]), (8, .node []), (9, .node []), (10, .node [(21, .node [])]), (15, .hole 0), (17, .hole 1), (18, .hole 2), (19, .hole 3), (21, .hole 4), (22, .hole 5), (24, .hole 6), (25, .hole 7)]
set_option maxRecDepth 10000 in
theorem tree1612 : encodedSearch all diff 9 choices state1612 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1612 ?_ 20 state1612 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1612 ?_
  · intro b hb
    simp only [boundary1612, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1563
    · exact tree1576
    · exact tree1583
    · exact tree1588
    · exact tree1596
    · exact tree1600
    · exact tree1606
    · exact tree1611
  · decide
def state1715 : MaskPartial ℕ := ⟨[(some (0, 1), 20), (some (0, 0), 13), (some (0, 4), 1), (none, 0)], 67670274, 1073280⟩
def boundary1715 : List Boundary := []
def cert1715 : SearchTree := .node [(21, .node [])]
set_option maxRecDepth 10000 in
theorem tree1715 : encodedSearch all diff 9 choices state1715 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1715 ?_ 20 state1715 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1715 ?_
  · intro b hb
    simp [boundary1715] at hb
  · decide
def state1722 : MaskPartial ℕ := ⟨[(some (0, 1), 21), (some (0, 0), 13), (some (0, 4), 1), (none, 0)], 68194434, 2646336⟩
def boundary1722 : List Boundary := []
def cert1722 : SearchTree := .node [(14, .node [])]
set_option maxRecDepth 10000 in
theorem tree1722 : encodedSearch all diff 9 choices state1722 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1722 ?_ 20 state1722 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1722 ?_
  · intro b hb
    simp [boundary1722] at hb
  · decide
def state1727 : MaskPartial ℕ := ⟨[(some (0, 1), 22), (some (0, 0), 13), (some (0, 4), 1), (none, 0)], 69242946, 4481568⟩
def boundary1727 : List Boundary := []
def cert1727 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree1727 : encodedSearch all diff 9 choices state1727 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1727 ?_ 20 state1727 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1727 ?_
  · intro b hb
    simp [boundary1727] at hb
  · decide
def state1733 : MaskPartial ℕ := ⟨[(some (0, 1), 23), (some (0, 0), 13), (some (0, 4), 1), (none, 0)], 71340066, 8545296⟩
def boundary1733 : List Boundary := []
def cert1733 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree1733 : encodedSearch all diff 9 choices state1733 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1733 ?_ 20 state1733 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1733 ?_
  · intro b hb
    simp [boundary1733] at hb
  · decide
def state1738 : MaskPartial ℕ := ⟨[(some (0, 1), 24), (some (0, 0), 13), (some (0, 4), 1), (none, 0)], 75534354, 16869384⟩
def boundary1738 : List Boundary := []
def cert1738 : SearchTree := .node [(25, .node [])]
set_option maxRecDepth 10000 in
theorem tree1738 : encodedSearch all diff 9 choices state1738 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1738 ?_ 20 state1738 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1738 ?_
  · intro b hb
    simp [boundary1738] at hb
  · decide
end E34C.Mixed27

namespace E34C.Mixed27
def state1739 : MaskPartial ℕ := ⟨[(some (0, 0), 13), (some (0, 4), 1), (none, 0)], 67145730, 24576⟩
def boundary1739 : List Boundary := [(state1715, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1722, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1727, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1733, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1738, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert1739 : SearchTree := .node [(2, .node [(3, .node []), (14, .node [])]), (3, .node []), (4, .node []), (5, .node []), (6, .node []), (8, .node []), (9, .node []), (10, .node [(25, .node [])]), (11, .node []), (16, .node [(14, .node []), (17, .node []), (25, .node [])]), (17, .node []), (18, .node []), (19, .node []), (20, .hole 0), (21, .hole 1), (22, .hole 2), (23, .hole 3), (24, .hole 4)]
set_option maxRecDepth 10000 in
theorem tree1739 : encodedSearch all diff 9 choices state1739 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1739 ?_ 20 state1739 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1739 ?_
  · intro b hb
    simp only [boundary1739, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree1715
    · exact tree1722
    · exact tree1727
    · exact tree1733
    · exact tree1738
  · decide
def state1787 : MaskPartial ℕ := ⟨[(some (0, 1), 4), (some (0, 0), 15), (some (0, 4), 1), (none, 0)], 83910666, 8493072⟩
def boundary1787 : List Boundary := []
def cert1787 : SearchTree := .node [(18, .node [])]
set_option maxRecDepth 10000 in
theorem tree1787 : encodedSearch all diff 9 choices state1787 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1787 ?_ 20 state1787 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1787 ?_
  · intro b hb
    simp [boundary1787] at hb
  · decide
def state1794 : MaskPartial ℕ := ⟨[(some (0, 1), 5), (some (0, 0), 15), (some (0, 4), 1), (none, 0)], 75522066, 4363296⟩
def boundary1794 : List Boundary := []
def cert1794 : SearchTree := .node [(19, .node [])]
set_option maxRecDepth 10000 in
theorem tree1794 : encodedSearch all diff 9 choices state1794 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1794 ?_ 20 state1794 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1794 ?_
  · intro b hb
    simp [boundary1794] at hb
  · decide
def state1802 : MaskPartial ℕ := ⟨[(some (0, 1), 6), (some (0, 0), 15), (some (0, 4), 1), (none, 0)], 71327778, 2396736⟩
def boundary1802 : List Boundary := []
def cert1802 : SearchTree := .node [(20, .node [])]
set_option maxRecDepth 10000 in
theorem tree1802 : encodedSearch all diff 9 choices state1802 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1802 ?_ 20 state1802 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1802 ?_
  · intro b hb
    simp [boundary1802] at hb
  · decide
def state1818 : MaskPartial ℕ := ⟨[(some (0, 1), 9), (some (0, 0), 15), (some (0, 4), 1), (none, 0)], 67657986, 2396736⟩
def boundary1818 : List Boundary := []
def cert1818 : SearchTree := .node [(22, .node []), (23, .node [])]
set_option maxRecDepth 10000 in
theorem tree1818 : encodedSearch all diff 9 choices state1818 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1818 ?_ 20 state1818 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1818 ?_
  · intro b hb
    simp [boundary1818] at hb
  · decide
def state1825 : MaskPartial ℕ := ⟨[(some (0, 1), 10), (some (0, 0), 15), (some (0, 4), 1), (none, 0)], 67396098, 4363296⟩
def boundary1825 : List Boundary := []
def cert1825 : SearchTree := .node [(24, .node [])]
set_option maxRecDepth 10000 in
theorem tree1825 : encodedSearch all diff 9 choices state1825 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1825 ?_ 20 state1825 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1825 ?_
  · intro b hb
    simp [boundary1825] at hb
  · decide
def state1832 : MaskPartial ℕ := ⟨[(some (0, 1), 11), (some (0, 0), 15), (some (0, 4), 1), (none, 0)], 67265538, 8493072⟩
def boundary1832 : List Boundary := []
def cert1832 : SearchTree := .node [(25, .node [])]
set_option maxRecDepth 10000 in
theorem tree1832 : encodedSearch all diff 9 choices state1832 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1832 ?_ 20 state1832 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1832 ?_
  · intro b hb
    simp [boundary1832] at hb
  · decide
def state1836 : MaskPartial ℕ := ⟨[(some (0, 1), 12), (some (0, 0), 15), (some (0, 4), 1), (none, 0)], 67201026, 16814088⟩
def boundary1836 : List Boundary := []
def cert1836 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree1836 : encodedSearch all diff 9 choices state1836 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1836 ?_ 20 state1836 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1836 ?_
  · intro b hb
    simp [boundary1836] at hb
  · decide
def state1840 : MaskPartial ℕ := ⟨[(some (0, 1), 17), (some (0, 0), 15), (some (0, 4), 1), (none, 0)], 67201026, 33723396⟩
def boundary1840 : List Boundary := []
def cert1840 : SearchTree := .node [(4, .node [])]
set_option maxRecDepth 10000 in
theorem tree1840 : encodedSearch all diff 9 choices state1840 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1840 ?_ 20 state1840 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1840 ?_
  · intro b hb
    simp [boundary1840] at hb
  · decide
def state1848 : MaskPartial ℕ := ⟨[(some (0, 1), 18), (some (0, 0), 15), (some (0, 4), 1), (none, 0)], 67265538, 17076744⟩
def boundary1848 : List Boundary := []
def cert1848 : SearchTree := .node [(5, .node [])]
set_option maxRecDepth 10000 in
theorem tree1848 : encodedSearch all diff 9 choices state1848 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1848 ?_ 20 state1848 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1848 ?_
  · intro b hb
    simp [boundary1848] at hb
  · decide
def state1856 : MaskPartial ℕ := ⟨[(some (0, 1), 19), (some (0, 0), 15), (some (0, 4), 1), (none, 0)], 67396098, 8950032⟩
def boundary1856 : List Boundary := []
def cert1856 : SearchTree := .node [(6, .node [])]
set_option maxRecDepth 10000 in
theorem tree1856 : encodedSearch all diff 9 choices state1856 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1856 ?_ 20 state1856 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1856 ?_
  · intro b hb
    simp [boundary1856] at hb
  · decide
end E34C.Mixed27

namespace E34C.Mixed27
def state1864 : MaskPartial ℕ := ⟨[(some (0, 1), 20), (some (0, 0), 15), (some (0, 4), 1), (none, 0)], 67657986, 5279904⟩
def boundary1864 : List Boundary := []
def cert1864 : SearchTree := .node [(7, .node [])]
set_option maxRecDepth 10000 in
theorem tree1864 : encodedSearch all diff 9 choices state1864 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1864 ?_ 20 state1864 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1864 ?_
  · intro b hb
    simp [boundary1864] at hb
  · decide
def state1868 : MaskPartial ℕ := ⟨[(some (0, 1), 21), (some (0, 0), 15), (some (0, 4), 1), (none, 0)], 68182146, 2134080⟩
def boundary1868 : List Boundary := []
def cert1868 : SearchTree := .node [(22, .node [])]
set_option maxRecDepth 10000 in
theorem tree1868 : encodedSearch all diff 9 choices state1868 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1868 ?_ 20 state1868 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1868 ?_
  · intro b hb
    simp [boundary1868] at hb
  · decide
def state1873 : MaskPartial ℕ := ⟨[(some (0, 1), 22), (some (0, 0), 15), (some (0, 4), 1), (none, 0)], 69230658, 5279904⟩
def boundary1873 : List Boundary := []
def cert1873 : SearchTree := .node [(9, .node []), (16, .node [])]
set_option maxRecDepth 10000 in
theorem tree1873 : encodedSearch all diff 9 choices state1873 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1873 ?_ 20 state1873 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1873 ?_
  · intro b hb
    simp [boundary1873] at hb
  · decide
def state1881 : MaskPartial ℕ := ⟨[(some (0, 1), 23), (some (0, 0), 15), (some (0, 4), 1), (none, 0)], 71327778, 8950032⟩
def boundary1881 : List Boundary := []
def cert1881 : SearchTree := .node [(10, .node [])]
set_option maxRecDepth 10000 in
theorem tree1881 : encodedSearch all diff 9 choices state1881 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1881 ?_ 20 state1881 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1881 ?_
  · intro b hb
    simp [boundary1881] at hb
  · decide
def state1889 : MaskPartial ℕ := ⟨[(some (0, 1), 24), (some (0, 0), 15), (some (0, 4), 1), (none, 0)], 75522066, 17076744⟩
def boundary1889 : List Boundary := []
def cert1889 : SearchTree := .node [(11, .node [])]
set_option maxRecDepth 10000 in
theorem tree1889 : encodedSearch all diff 9 choices state1889 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1889 ?_ 20 state1889 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1889 ?_
  · intro b hb
    simp [boundary1889] at hb
  · decide
def state1897 : MaskPartial ℕ := ⟨[(some (0, 1), 25), (some (0, 0), 15), (some (0, 4), 1), (none, 0)], 83910666, 33723396⟩
def boundary1897 : List Boundary := []
def cert1897 : SearchTree := .node [(12, .node [])]
set_option maxRecDepth 10000 in
theorem tree1897 : encodedSearch all diff 9 choices state1897 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1897 ?_ 20 state1897 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1897 ?_
  · intro b hb
    simp [boundary1897] at hb
  · decide
def state1898 : MaskPartial ℕ := ⟨[(some (0, 0), 15), (some (0, 4), 1), (none, 0)], 67133442, 36864⟩
def boundary1898 : List Boundary := [(state1787, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1794, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1802, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1818, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1825, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1832, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1836, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1840, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1848, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1856, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1864, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1868, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1873, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1881, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1889, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1897, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert1898 : SearchTree := .node [(3, .node [(4, .node []), (16, .node [(17, .node [(25, .node [(11, .node []), (12, .node [(24, .node [])]), (24, .node [(12, .node [])])])])]), (17, .node [(16, .node [(25, .node [(11, .node []), (12, .node [(24, .node [])]), (24, .node [(12, .node [])])])])])]), (4, .hole 0), (5, .hole 1), (6, .hole 2), (7, .node []), (9, .hole 3), (10, .hole 4), (11, .hole 5), (12, .hole 6), (17, .hole 7), (18, .hole 8), (19, .hole 9), (20, .hole 10), (21, .hole 11), (22, .hole 12), (23, .hole 13), (24, .hole 14), (25, .hole 15)]
set_option maxRecDepth 10000 in
theorem tree1898 : encodedSearch all diff 9 choices state1898 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1898 ?_ 20 state1898 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1898 ?_
  · intro b hb
    simp only [boundary1898, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1787
    · exact tree1794
    · exact tree1802
    · exact tree1818
    · exact tree1825
    · exact tree1832
    · exact tree1836
    · exact tree1840
    · exact tree1848
    · exact tree1856
    · exact tree1864
    · exact tree1868
    · exact tree1873
    · exact tree1881
    · exact tree1889
    · exact tree1897
  · decide
def state1963 : MaskPartial ℕ := ⟨[(some (0, 1), 13), (some (0, 0), 16), (some (0, 4), 1), (none, 0)], 67145730, 16869384⟩
def boundary1963 : List Boundary := []
def cert1963 : SearchTree := .node [(14, .node []), (17, .node []), (25, .node [])]
set_option maxRecDepth 10000 in
theorem tree1963 : encodedSearch all diff 9 choices state1963 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1963 ?_ 20 state1963 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1963 ?_
  · intro b hb
    simp [boundary1963] at hb
  · decide
def state1985 : MaskPartial ℕ := ⟨[(some (0, 1), 21), (some (0, 0), 16), (some (0, 4), 1), (none, 0)], 68194434, 6359136⟩
def boundary1985 : List Boundary := []
def cert1985 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree1985 : encodedSearch all diff 9 choices state1985 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1985 ?_ 20 state1985 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1985 ?_
  · intro b hb
    simp [boundary1985] at hb
  · decide
def state1992 : MaskPartial ℕ := ⟨[(some (0, 1), 23), (some (0, 0), 16), (some (0, 4), 1), (none, 0)], 71340066, 9504912⟩
def boundary1992 : List Boundary := []
def cert1992 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree1992 : encodedSearch all diff 9 choices state1992 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1992 ?_ 20 state1992 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1992 ?_
  · intro b hb
    simp [boundary1992] at hb
  · decide
def state1997 : MaskPartial ℕ := ⟨[(some (0, 1), 24), (some (0, 0), 16), (some (0, 4), 1), (none, 0)], 75534354, 17369352⟩
def boundary1997 : List Boundary := []
def cert1997 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree1997 : encodedSearch all diff 9 choices state1997 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary1997 ?_ 20 state1997 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert1997 ?_
  · intro b hb
    simp [boundary1997] at hb
  · decide
end E34C.Mixed27

namespace E34C.Mixed27
def state2001 : MaskPartial ℕ := ⟨[(some (0, 1), 25), (some (0, 0), 16), (some (0, 4), 1), (none, 0)], 83922954, 33884676⟩
def boundary2001 : List Boundary := []
def cert2001 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree2001 : encodedSearch all diff 9 choices state2001 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2001 ?_ 20 state2001 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2001 ?_
  · intro b hb
    simp [boundary2001] at hb
  · decide
def state2002 : MaskPartial ℕ := ⟨[(some (0, 0), 16), (some (0, 4), 1), (none, 0)], 67145730, 67584⟩
def boundary2002 : List Boundary := [(state1963, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1985, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1992, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state1997, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]), (state2001, [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)])]
def cert2002 : SearchTree := .node [(2, .node [(17, .node [])]), (3, .node [(4, .node []), (18, .node [])]), (5, .node [(17, .node []), (20, .node [])]), (6, .node []), (7, .node []), (8, .node [(9, .node [])]), (9, .node []), (10, .node [(25, .node [])]), (11, .node []), (13, .hole 0), (18, .node []), (19, .node []), (20, .node []), (21, .hole 1), (23, .hole 2), (24, .hole 3), (25, .hole 4)]
set_option maxRecDepth 10000 in
theorem tree2002 : encodedSearch all diff 9 choices state2002 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2002 ?_ 20 state2002 [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2002 ?_
  · intro b hb
    simp only [boundary2002, List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree1963
    · exact tree1985
    · exact tree1992
    · exact tree1997
    · exact tree2001
  · decide
def state2075 : MaskPartial ℕ := ⟨[(some (0, 1), 19), (some (0, 0), 17), (some (0, 4), 1), (none, 0)], 67439106, 34211076⟩
def boundary2075 : List Boundary := []
def cert2075 : SearchTree := .node [(8, .node [])]
set_option maxRecDepth 10000 in
theorem tree2075 : encodedSearch all diff 9 choices state2075 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2075 ?_ 20 state2075 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2075 ?_
  · intro b hb
    simp [boundary2075] at hb
  · decide
def state2082 : MaskPartial ℕ := ⟨[(some (0, 1), 20), (some (0, 0), 17), (some (0, 4), 1), (none, 0)], 67700994, 17958024⟩
def boundary2082 : List Boundary := []
def cert2082 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree2082 : encodedSearch all diff 9 choices state2082 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2082 ?_ 20 state2082 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2082 ?_
  · intro b hb
    simp [boundary2082] at hb
  · decide
def state2089 : MaskPartial ℕ := ⟨[(some (0, 1), 21), (some (0, 0), 17), (some (0, 4), 1), (none, 0)], 68225154, 10617936⟩
def boundary2089 : List Boundary := []
def cert2089 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree2089 : encodedSearch all diff 9 choices state2089 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2089 ?_ 20 state2089 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2089 ?_
  · intro b hb
    simp [boundary2089] at hb
  · decide
def state2092 : MaskPartial ℕ := ⟨[(some (0, 1), 22), (some (0, 0), 17), (some (0, 4), 1), (none, 0)], 69273666, 4326432⟩
def boundary2092 : List Boundary := []
def cert2092 : SearchTree := .node [(23, .node [])]
set_option maxRecDepth 10000 in
theorem tree2092 : encodedSearch all diff 9 choices state2092 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2092 ?_ 20 state2092 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2092 ?_
  · intro b hb
    simp [boundary2092] at hb
  · decide
def state2096 : MaskPartial ℕ := ⟨[(some (0, 1), 23), (some (0, 0), 17), (some (0, 4), 1), (none, 0)], 71370786, 10617936⟩
def boundary2096 : List Boundary := []
def cert2096 : SearchTree := .node [(18, .node [])]
set_option maxRecDepth 10000 in
theorem tree2096 : encodedSearch all diff 9 choices state2096 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2096 ?_ 20 state2096 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2096 ?_
  · intro b hb
    simp [boundary2096] at hb
  · decide
def state2102 : MaskPartial ℕ := ⟨[(some (0, 1), 24), (some (0, 0), 17), (some (0, 4), 1), (none, 0)], 75565074, 17958024⟩
def boundary2102 : List Boundary := []
def cert2102 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree2102 : encodedSearch all diff 9 choices state2102 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2102 ?_ 20 state2102 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2102 ?_
  · intro b hb
    simp [boundary2102] at hb
  · decide
def state2107 : MaskPartial ℕ := ⟨[(some (0, 1), 25), (some (0, 0), 17), (some (0, 4), 1), (none, 0)], 83953674, 34211076⟩
def boundary2107 : List Boundary := []
def cert2107 : SearchTree := .node []
set_option maxRecDepth 10000 in
theorem tree2107 : encodedSearch all diff 9 choices state2107 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false := by
  refine checkTree_sound 27 diff shifts shifts_sound 9 choices choices_bound boundary2107 ?_ 20 state2107 [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] cert2107 ?_
  · intro b hb
    simp [boundary2107] at hb
  · decide
end E34C.Mixed27
