import Sorted32Compact38Bundle

namespace E34C.Sorted32
set_option maxRecDepth 10000
def state25594 := stateFrom [27, 20, 13, 2, 16, 0] 570769544 1480079412
def cert25594 : SearchTree := .node [(3, .node [(21, .node []), (28, .node [])]), (7, .node [(21, .node [])]), (14, .node [(21, .node []), (28, .node [])]), (25, .hole 0)]
theorem tree25594 : Closed state25594 := by
  apply closeTree state25594 [state25593] cert25594
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree25593
  · decide
def state25596 := stateFrom [20, 13, 2, 16, 0] 570769544 1345861652
def cert25596 : SearchTree := .node [(27, .hole 0)]
theorem tree25596 : Closed state25596 := by
  apply closeTree state25596 [state25594] cert25596
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree25594
  · decide
def state25603 := stateFrom [13, 2, 16, 0] 537214984 1076373508
def cert25603 : SearchTree := .node [(5, .node []), (10, .node []), (20, .hole 0), (27, .node []), (31, .node [])]
theorem tree25603 : Closed state25603 := by
  apply closeTree state25603 [state25596] cert25603
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree25596
  · decide
def state25630 := stateFrom [15, 2, 16, 0] 2147827714 1074438148
def cert25630 : SearchTree := .node [(3, .node []), (20, .node []), (29, .node [])]
theorem tree25630 : Closed state25630 := by
  apply closeTree state25630 [] cert25630
  · simp
  · decide
def state25639 := stateFrom [22, 2, 16, 0] 67452992 1078989828
def cert25639 : SearchTree := .node [(8, .node []), (28, .node [])]
theorem tree25639 : Closed state25639 := by
  apply closeTree state25639 [] cert25639
  · simp
  · decide
def state25646 := stateFrom [26, 2, 16, 0] 4539392 1157628228
def cert25646 : SearchTree := .node [(12, .node [])]
theorem tree25646 : Closed state25646 := by
  apply closeTree state25646 [] cert25646
  · simp
  · decide
def state25658 := stateFrom [28, 2, 16, 0] 1396736 1409286228
def cert25658 : SearchTree := .node [(10, .node []), (15, .node [])]
theorem tree25658 : Closed state25658 := by
  apply closeTree state25658 [] cert25658
  · simp
  · decide
def state25724 := stateFrom [12, 30, 2, 16, 0] 4539392 1343229972
def cert25724 : SearchTree := .node [(20, .node [])]
theorem tree25724 : Closed state25724 := by
  apply closeTree state25724 [] cert25724
  · simp
  · decide
def state25731 := stateFrom [20, 30, 2, 16, 0] 4539392 1343229972
def cert25731 : SearchTree := .node []
theorem tree25731 : Closed state25731 := by
  apply closeTree state25731 [] cert25731
  · simp
  · decide
def state25732 := stateFrom [22, 30, 2, 16, 0] 18174208 1413481556
def cert25732 : SearchTree := .node []
theorem tree25732 : Closed state25732 := by
  apply closeTree state25732 [] cert25732
  · simp
  · decide
def state25733 := stateFrom [24, 30, 2, 16, 0] 71648320 1358954772
def cert25733 : SearchTree := .node []
theorem tree25733 : Closed state25733 := by
  apply closeTree state25733 [] cert25733
  · simp
  · decide
def state25734 := stateFrom [30, 2, 16, 0] 344064 1342177300
def cert25734 : SearchTree := .node [(3, .node []), (5, .node []), (8, .node [(24, .node [])]), (10, .node [(22, .node [])]), (11, .node []), (12, .hole 0), (13, .node []), (20, .hole 1), (22, .hole 2), (24, .hole 3)]
theorem tree25734 : Closed state25734 := by
  apply closeTree state25734 [state25724, state25731, state25732, state25733] cert25734
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree25724
    · exact tree25731
    · exact tree25732
    · exact tree25733
  · decide
def state25735 := stateFrom [2, 16, 0] 344064 1073741828
def cert25735 : SearchTree := .node [(3, .node [(15, .node []), (20, .node []), (21, .node []), (22, .node [])]), (4, .hole 0), (5, .hole 1), (6, .node [(20, .node []), (24, .node [])]), (7, .hole 2), (10, .hole 3), (11, .hole 4), (12, .hole 5), (13, .hole 6), (15, .hole 7), (22, .hole 8), (26, .hole 9), (28, .hole 10), (30, .hole 11)]
theorem tree25735 : Closed state25735 := by
  apply closeTree state25735 [state25445, state25468, state25503, state25509, state25535, state25553, state25603, state25630, state25639, state25646, state25658, state25734] cert25735
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree25445
    · exact tree25468
    · exact tree25503
    · exact tree25509
    · exact tree25535
    · exact tree25553
    · exact tree25603
    · exact tree25630
    · exact tree25639
    · exact tree25646
    · exact tree25658
    · exact tree25734
  · decide
def state25759 := stateFrom [12, 25, 15, 5, 4, 16, 0] 7412736 3146425274
def cert25759 : SearchTree := .node [(1, .node [(2, .node [])]), (2, .node []), (23, .node [])]
theorem tree25759 : Closed state25759 := by
  apply closeTree state25759 [] cert25759
  · simp
  · decide
def state25767 := stateFrom [22, 25, 15, 5, 4, 16, 0] 7412736 3196502778
def cert25767 : SearchTree := .node [(1, .node [(2, .node [])]), (2, .node [])]
theorem tree25767 : Closed state25767 := by
  apply closeTree state25767 [] cert25767
  · simp
  · decide
def state25770 := stateFrom [25, 15, 5, 4, 16, 0] 7412736 2592244402
def cert25770 : SearchTree := .node [(10, .node [(30, .node [])]), (11, .node [(1, .node []), (23, .node [])]), (12, .hole 0), (22, .hole 1)]
theorem tree25770 : Closed state25770 := by
  apply closeTree state25770 [state25759, state25767] cert25770
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree25759
    · exact tree25767
  · decide
def state25772 := stateFrom [15, 5, 4, 16, 0] 7412736 2550300722
def cert25772 : SearchTree := .node [(25, .hole 0)]
theorem tree25772 : Closed state25772 := by
  apply closeTree state25772 [state25770] cert25772
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree25770
  · decide
def state25786 := stateFrom [5, 4, 16, 0] 3217408 2550136882
def cert25786 : SearchTree := .node [(15, .hole 0), (17, .node []), (24, .node []), (25, .node [])]
theorem tree25786 : Closed state25786 := by
  apply closeTree state25786 [state25772] cert25786
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree25772
  · decide
def state25826 := stateFrom [7, 4, 16, 0] 9507328 838860952
def cert25826 : SearchTree := .node [(13, .node []), (19, .node []), (24, .node []), (27, .node []), (30, .node [])]
theorem tree25826 : Closed state25826 := by
  apply closeTree state25826 [] cert25826
  · simp
  · decide
def state25844 := stateFrom [4, 16, 0] 1118208 268435472
def cert25844 : SearchTree := .node [(5, .hole 0), (6, .node [(5, .node []), (14, .node []), (24, .node [])]), (7, .hole 1), (14, .node [(6, .node []), (9, .node [])]), (28, .node [])]
theorem tree25844 : Closed state25844 := by
  apply closeTree state25844 [state25786, state25826] cert25844
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree25786
    · exact tree25826
  · decide
def state25845 := stateFrom [16, 0] 65536 0
def cert25845 : SearchTree := .node [(1, .hole 0), (2, .hole 1), (4, .hole 2)]
theorem tree25845 : Closed state25845 := by
  apply closeTree state25845 [state25386, state25735, state25844] cert25845
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree25386
    · exact tree25735
    · exact tree25844
  · decide
def state25846 := stateFrom [0] 0 0
def cert25846 : SearchTree := .node [(1, .hole 0), (2, .hole 1), (4, .hole 2), (8, .hole 3), (16, .hole 4)]
theorem tree25846 : Closed state25846 := by
  apply closeTree state25846 [state11980, state18542, state22585, state24475, state25845] cert25846
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree11980
    · exact tree18542
    · exact tree22585
    · exact tree24475
    · exact tree25845
  · decide
end E34C.Sorted32
