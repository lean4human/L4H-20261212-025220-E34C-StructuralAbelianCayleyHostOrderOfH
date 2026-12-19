import Sorted16x2Compact28Bundle

namespace E34C.Sorted16x2
set_option maxRecDepth 10000
def state18719 := stateFrom [13, 6, 8, 0] 1627390244 203432128
def cert18719 : SearchTree := .node [(3, .node []), (9, .node []), (11, .node []), (14, .node []), (21, .node [])]
theorem tree18719 : Closed state18719 := by
  apply closeTree state18719 [] cert18719
  · simp
  · decide
def state18742 := stateFrom [15, 6, 8, 0] 1224737156 101220928
def cert18742 : SearchTree := .node [(13, .node []), (14, .node []), (23, .node [])]
theorem tree18742 : Closed state18742 := by
  apply closeTree state18742 [] cert18742
  · simp
  · decide
def state18791 := stateFrom [20, 16, 6, 8, 0] 1359233300 72422464
def cert18791 : SearchTree := .node []
theorem tree18791 : Closed state18791 := by
  apply closeTree state18791 [] cert18791
  · simp
  · decide
def state18792 := stateFrom [16, 6, 8, 0] 1090519300 71369792
def cert18792 : SearchTree := .node [(1, .node []), (4, .node []), (5, .node []), (7, .node []), (11, .node []), (14, .node [(18, .node [])]), (18, .node []), (20, .hole 0)]
theorem tree18792 : Closed state18792 := by
  apply closeTree state18792 [state18791] cert18792
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree18791
  · decide
def state18804 := stateFrom [18, 6, 8, 0] 1094714628 68440128
def cert18804 : SearchTree := .node [(14, .node []), (28, .node [])]
theorem tree18804 : Closed state18804 := by
  apply closeTree state18804 [] cert18804
  · simp
  · decide
def state18840 := stateFrom [22, 6, 8, 0] 1090797828 71369792
def cert18840 : SearchTree := .node [(3, .node []), (4, .node []), (7, .node []), (11, .node []), (15, .node []), (20, .node [])]
theorem tree18840 : Closed state18840 := by
  apply closeTree state18840 [] cert18840
  · simp
  · decide
def state18867 := stateFrom [26, 6, 8, 0] 1090797828 68161600
def cert18867 : SearchTree := .node [(4, .node [(28, .node [])]), (28, .node [])]
theorem tree18867 : Closed state18867 := by
  apply closeTree state18867 [] cert18867
  · simp
  · decide
def state18880 := stateFrom [28, 6, 8, 0] 1091571972 339739728
def cert18880 : SearchTree := .node [(4, .node []), (26, .node [])]
theorem tree18880 : Closed state18880 := by
  apply closeTree state18880 [] cert18880
  · simp
  · decide
def state18881 := stateFrom [6, 8, 0] 1090519300 67108928
def cert18881 : SearchTree := .node [(7, .hole 0), (9, .hole 1), (10, .hole 2), (11, .node [(4, .node []), (9, .node []), (13, .node [])]), (12, .node [(9, .node []), (14, .node []), (20, .node [])]), (13, .hole 3), (15, .hole 4), (16, .hole 5), (18, .hole 6), (22, .hole 7), (26, .hole 8), (28, .hole 9)]
theorem tree18881 : Closed state18881 := by
  apply closeTree state18881 [state18472, state18551, state18621, state18719, state18742, state18792, state18804, state18840, state18867, state18880] cert18881
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree18472
    · exact tree18551
    · exact tree18621
    · exact tree18719
    · exact tree18742
    · exact tree18792
    · exact tree18804
    · exact tree18840
    · exact tree18867
    · exact tree18880
  · decide
def state18904 := stateFrom [13, 9, 8, 0] 553648418 304095760
def cert18904 : SearchTree := .node [(10, .node []), (12, .node []), (21, .node []), (25, .node [])]
theorem tree18904 : Closed state18904 := by
  apply closeTree state18904 [] cert18904
  · simp
  · decide
def state18986 := stateFrom [17, 16, 9, 8, 0] 16777474 33751552
def cert18986 : SearchTree := .node []
theorem tree18986 : Closed state18986 := by
  apply closeTree state18986 [] cert18986
  · simp
  · decide
def state18987 := stateFrom [16, 9, 8, 0] 16777474 33620480
def cert18987 : SearchTree := .node [(2, .node []), (4, .node [(17, .node []), (21, .node [])]), (5, .node [(17, .node []), (20, .node [])]), (6, .node []), (17, .hole 0)]
theorem tree18987 : Closed state18987 := by
  apply closeTree state18987 [state18986] cert18987
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree18986
  · decide
def state19081 := stateFrom [12, 25, 9, 8, 0] 555884834 303108624
def cert19081 : SearchTree := .node [(20, .node [])]
theorem tree19081 : Closed state19081 := by
  apply closeTree state19081 [] cert19081
  · simp
  · decide
def state19100 := stateFrom [13, 25, 9, 8, 0] 286396690 572596768
def cert19100 : SearchTree := .node [(21, .node [])]
theorem tree19100 : Closed state19100 := by
  apply closeTree state19100 [] cert19100
  · simp
  · decide
def state19101 := stateFrom [25, 9, 8, 0] 16908546 33620480
def cert19101 : SearchTree := .node [(2, .node []), (4, .node [(12, .node []), (28, .node [])]), (5, .node [(13, .node []), (29, .node [])]), (6, .node []), (12, .hole 0), (13, .hole 1)]
theorem tree19101 : Closed state19101 := by
  apply closeTree state19101 [state19081, state19100] cert19101
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree19081
    · exact tree19100
  · decide
def state19102 := stateFrom [9, 8, 0] 16777474 33554944
def cert19102 : SearchTree := .node [(12, .node [(13, .node []), (20, .node []), (25, .node [])]), (13, .hole 0), (16, .hole 1), (25, .hole 2)]
theorem tree19102 : Closed state19102 := by
  apply closeTree state19102 [state18904, state18987, state19101] cert19102
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree18904
    · exact tree18987
    · exact tree19101
  · decide
def state19154 := stateFrom [13, 12, 8, 0] 822083888 3158018
def cert19154 : SearchTree := .node [(9, .node [(17, .node [(24, .node []), (28, .node []), (29, .node [])])]), (17, .node []), (20, .node []), (21, .node [])]
theorem tree19154 : Closed state19154 := by
  apply closeTree state19154 [] cert19154
  · simp
  · decide
def state19164 := stateFrom [12, 8, 0] 285212944 1052672
def cert19164 : SearchTree := .node [(13, .hole 0), (14, .node [(18, .node []), (20, .node [])])]
theorem tree19164 : Closed state19164 := by
  apply closeTree state19164 [state19154] cert19164
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree19154
  · decide
def state19167 := stateFrom [8, 0] 16777472 0
def cert19167 : SearchTree := .node [(1, .hole 0), (2, .hole 1), (6, .hole 2), (9, .hole 3), (12, .hole 4), (13, .node []), (16, .node [])]
theorem tree19167 : Closed state19167 := by
  apply closeTree state19167 [state17929, state18388, state18881, state19102, state19164] cert19167
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree17929
    · exact tree18388
    · exact tree18881
    · exact tree19102
    · exact tree19164
  · decide
def state19216 := stateFrom [6, 1, 9, 0] 2197816072 201326786
def cert19216 : SearchTree := .node [(2, .node []), (22, .node []), (23, .node []), (30, .node [])]
theorem tree19216 : Closed state19216 := by
  apply closeTree state19216 [] cert19216
  · simp
  · decide
def state19226 := stateFrom [13, 1, 9, 0] 318767888 3158018
def cert19226 : SearchTree := .node [(29, .node [])]
theorem tree19226 : Closed state19226 := by
  apply closeTree state19226 [] cert19226
  · simp
  · decide
def state19246 := stateFrom [16, 1, 9, 0] 50332416 196610
def cert19246 : SearchTree := .node [(2, .node []), (6, .node []), (12, .node []), (13, .node [])]
theorem tree19246 : Closed state19246 := by
  apply closeTree state19246 [] cert19246
  · simp
  · decide
def state19260 := stateFrom [17, 1, 9, 0] 50332416 196610
def cert19260 : SearchTree := .node [(2, .node []), (6, .node [])]
theorem tree19260 : Closed state19260 := by
  apply closeTree state19260 [] cert19260
  · simp
  · decide
def state19261 := stateFrom [1, 9, 0] 50332416 2
def cert19261 : SearchTree := .node [(2, .node [(6, .node []), (18, .node []), (19, .node []), (26, .node [])]), (6, .hole 0), (12, .node [(28, .node [])]), (13, .hole 1), (16, .hole 2), (17, .hole 3)]
theorem tree19261 : Closed state19261 := by
  apply closeTree state19261 [state19216, state19226, state19246, state19260] cert19261
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree19216
    · exact tree19226
    · exact tree19246
    · exact tree19260
  · decide
def state19350 := stateFrom [4, 2, 9, 0] 704643744 1342177300
def cert19350 : SearchTree := .node [(11, .node []), (13, .node []), (20, .node []), (24, .node []), (31, .node [])]
theorem tree19350 : Closed state19350 := by
  apply closeTree state19350 [] cert19350
  · simp
  · decide
def state19364 := stateFrom [5, 2, 9, 0] 436208272 3758096428
def cert19364 : SearchTree := .node [(30, .node [])]
theorem tree19364 : Closed state19364 := by
  apply closeTree state19364 [] cert19364
  · simp
  · decide
end E34C.Sorted16x2

namespace E34C.Sorted16x2
set_option maxRecDepth 10000
def state19408 := stateFrom [6, 2, 9, 0] 2315256456 1409286228
def cert19408 : SearchTree := .node [(1, .node []), (5, .node []), (11, .node []), (20, .node [])]
theorem tree19408 : Closed state19408 := by
  apply closeTree state19408 [] cert19408
  · simp
  · decide
def state19454 := stateFrom [8, 2, 9, 0] 167772802 1157628228
def cert19454 : SearchTree := .node [(3, .node []), (11, .node []), (15, .node []), (17, .node []), (24, .node []), (29, .node [])]
theorem tree19454 : Closed state19454 := by
  apply closeTree state19454 [] cert19454
  · simp
  · decide
def state19484 := stateFrom [10, 2, 9, 0] 2315256456 1094714628
def cert19484 : SearchTree := .node [(5, .node []), (11, .node []), (19, .node [])]
theorem tree19484 : Closed state19484 := by
  apply closeTree state19484 [] cert19484
  · simp
  · decide
def state19512 := stateFrom [12, 2, 9, 0] 704643744 1078989828
def cert19512 : SearchTree := .node [(11, .node []), (19, .node []), (21, .node []), (31, .node [])]
theorem tree19512 : Closed state19512 := by
  apply closeTree state19512 [] cert19512
  · simp
  · decide
def state19538 := stateFrom [13, 2, 9, 0] 436208272 1084237828
def cert19538 : SearchTree := .node [(6, .node []), (18, .node []), (20, .node []), (29, .node [])]
theorem tree19538 : Closed state19538 := by
  apply closeTree state19538 [] cert19538
  · simp
  · decide
def state19598 := stateFrom [24, 14, 2, 9, 0] 171968128 1091981572
def cert19598 : SearchTree := .node []
theorem tree19598 : Closed state19598 := by
  apply closeTree state19598 [] cert19598
  · simp
  · decide
def state19600 := stateFrom [29, 14, 2, 9, 0] 168329856 1611943972
def cert19600 : SearchTree := .node []
theorem tree19600 : Closed state19600 := by
  apply closeTree state19600 [] cert19600
  · simp
  · decide
def state19602 := stateFrom [30, 14, 2, 9, 0] 436273808 1083463684
def cert19602 : SearchTree := .node []
theorem tree19602 : Closed state19602 := by
  apply closeTree state19602 [] cert19602
  · simp
  · decide
def state19603 := stateFrom [31, 14, 2, 9, 0] 704774816 3226752012
def cert19603 : SearchTree := .node []
theorem tree19603 : Closed state19603 := by
  apply closeTree state19603 [] cert19603
  · simp
  · decide
def state19604 := stateFrom [14, 2, 9, 0] 167772800 1075073028
def cert19604 : SearchTree := .node [(3, .node []), (8, .node []), (11, .node []), (15, .node []), (18, .node []), (19, .node []), (21, .node []), (23, .node []), (24, .hole 0), (29, .hole 1), (30, .hole 2), (31, .hole 3)]
theorem tree19604 : Closed state19604 := by
  apply closeTree state19604 [state19598, state19600, state19602, state19603] cert19604
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree19598
    · exact tree19600
    · exact tree19602
    · exact tree19603
  · decide
def state19646 := stateFrom [15, 2, 9, 0] 234881728 1076404228
def cert19646 : SearchTree := .node [(8, .node []), (20, .node [(29, .node [(7, .node [(30, .node [])]), (18, .node [])])]), (22, .node []), (29, .node [])]
theorem tree19646 : Closed state19646 := by
  apply closeTree state19646 [] cert19646
  · simp
  · decide
def state19698 := stateFrom [29, 16, 2, 9, 0] 169878144 1612009508
def cert19698 : SearchTree := .node []
theorem tree19698 : Closed state19698 := by
  apply closeTree state19698 [] cert19698
  · simp
  · decide
def state19700 := stateFrom [16, 2, 9, 0] 167772800 1074085892
def cert19700 : SearchTree := .node [(1, .node []), (3, .node []), (11, .node []), (13, .node []), (17, .node []), (19, .node []), (23, .node []), (28, .node []), (29, .hole 0)]
theorem tree19700 : Closed state19700 := by
  apply closeTree state19700 [state19698] cert19700
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree19698
  · decide
def state19727 := stateFrom [17, 2, 9, 0] 184550272 1074429956
def cert19727 : SearchTree := .node [(3, .node []), (10, .node []), (18, .node []), (22, .node [])]
theorem tree19727 : Closed state19727 := by
  apply closeTree state19727 [] cert19727
  · simp
  · decide
def state19766 := stateFrom [18, 2, 9, 0] 176163456 1074085892
def cert19766 : SearchTree := .node [(3, .node []), (10, .node []), (13, .node []), (19, .node []), (26, .node []), (29, .node [])]
theorem tree19766 : Closed state19766 := by
  apply closeTree state19766 [] cert19766
  · simp
  · decide
def state19813 := stateFrom [19, 2, 9, 0] 171968128 1074429956
def cert19813 : SearchTree := .node [(3, .node []), (11, .node []), (12, .node []), (18, .node []), (24, .node []), (26, .node []), (29, .node [])]
theorem tree19813 : Closed state19813 := by
  apply closeTree state19813 [] cert19813
  · simp
  · decide
def state19836 := stateFrom [20, 2, 9, 0] 169878144 1075073028
def cert19836 : SearchTree := .node [(3, .node []), (15, .node []), (29, .node [])]
theorem tree19836 : Closed state19836 := by
  apply closeTree state19836 [] cert19836
  · simp
  · decide
def state19855 := stateFrom [21, 2, 9, 0] 168825472 1076404228
def cert19855 : SearchTree := .node [(3, .node []), (11, .node []), (24, .node []), (28, .node [])]
theorem tree19855 : Closed state19855 := by
  apply closeTree state19855 [] cert19855
  · simp
  · decide
def state19877 := stateFrom [22, 2, 9, 0] 168329856 1078989828
def cert19877 : SearchTree := .node [(17, .node []), (28, .node []), (29, .node []), (31, .node [])]
theorem tree19877 : Closed state19877 := by
  apply closeTree state19877 [] cert19877
  · simp
  · decide
def state19907 := stateFrom [23, 2, 9, 0] 168051328 1084237828
def cert19907 : SearchTree := .node [(5, .node []), (11, .node []), (29, .node []), (30, .node [])]
theorem tree19907 : Closed state19907 := by
  apply closeTree state19907 [] cert19907
  · simp
  · decide
def state19944 := stateFrom [24, 2, 9, 0] 167903872 1094714628
def cert19944 : SearchTree := .node [(1, .node []), (8, .node []), (11, .node []), (19, .node [(31, .node [])]), (21, .node []), (31, .node [])]
theorem tree19944 : Closed state19944 := by
  apply closeTree state19944 [] cert19944
  · simp
  · decide
def state19972 := stateFrom [26, 2, 9, 0] 168329856 1157628228
def cert19972 : SearchTree := .node [(3, .node []), (11, .node []), (21, .node [])]
theorem tree19972 : Closed state19972 := by
  apply closeTree state19972 [] cert19972
  · simp
  · decide
def state19991 := stateFrom [28, 2, 9, 0] 169878144 1409286228
def cert19991 : SearchTree := .node [(3, .node []), (23, .node []), (29, .node [])]
theorem tree19991 : Closed state19991 := by
  apply closeTree state19991 [] cert19991
  · simp
  · decide
def state20021 := stateFrom [30, 2, 9, 0] 176163456 1342177300
def cert20021 : SearchTree := .node [(5, .node []), (13, .node [])]
theorem tree20021 : Closed state20021 := by
  apply closeTree state20021 [] cert20021
  · simp
  · decide
def state20060 := stateFrom [31, 2, 9, 0] 171968128 3758096428
def cert20060 : SearchTree := .node [(11, .node []), (12, .node [(21, .node [(10, .node [(3, .node [])]), (15, .node [])])]), (21, .node []), (24, .node [])]
theorem tree20060 : Closed state20060 := by
  apply closeTree state20060 [] cert20060
  · simp
  · decide
end E34C.Sorted16x2
