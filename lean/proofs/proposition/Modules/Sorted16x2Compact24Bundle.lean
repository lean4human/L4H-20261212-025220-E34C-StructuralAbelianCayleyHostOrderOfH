import Sorted16x2Compact22Bundle

namespace E34C.Sorted16x2
set_option maxRecDepth 10000
def state14673 := stateFrom [4, 0] 268435472 0
def cert14673 : SearchTree := .node [(1, .hole 0), (5, .hole 1), (6, .hole 2), (8, .hole 3), (9, .hole 4), (10, .hole 5), (12, .hole 6), (13, .hole 7), (14, .hole 8), (16, .node [(24, .node [(1, .node [(5, .node [])]), (2, .node [(6, .node [])]), (5, .node []), (6, .node [])])]), (20, .hole 9), (24, .hole 10)]
theorem tree14673 : Closed state14673 := by
  apply closeTree state14673 [state12249, state12785, state13402, state13625, state13829, state14096, state14177, state14402, state14633, state14671, state14672] cert14673
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree12249
    · exact tree12785
    · exact tree13402
    · exact tree13625
    · exact tree13829
    · exact tree14096
    · exact tree14177
    · exact tree14402
    · exact tree14633
    · exact tree14671
    · exact tree14672
  · decide
def state14724 := stateFrom [9, 1, 5, 0] 805306416 50332418
def cert14724 : SearchTree := .node [(12, .node []), (13, .node []), (14, .node []), (20, .node []), (21, .node [])]
theorem tree14724 : Closed state14724 := by
  apply closeTree state14724 [] cert14724
  · simp
  · decide
def state14754 := stateFrom [10, 1, 5, 0] 939524272 12585986
def cert14754 : SearchTree := .node [(6, .node []), (14, .node []), (15, .node []), (17, .node []), (26, .node [])]
theorem tree14754 : Closed state14754 := by
  apply closeTree state14754 [] cert14754
  · simp
  · decide
def state14759 := stateFrom [12, 1, 5, 0] 838861360 3158018
def cert14759 : SearchTree := .node [(16, .node []), (17, .node [])]
theorem tree14759 : Closed state14759 := by
  apply closeTree state14759 [] cert14759
  · simp
  · decide
def state14765 := stateFrom [13, 1, 5, 0] 822083888 3158018
def cert14765 : SearchTree := .node [(16, .node []), (17, .node [])]
theorem tree14765 : Closed state14765 := by
  apply closeTree state14765 [] cert14765
  · simp
  · decide
def state14793 := stateFrom [14, 1, 5, 0] 813697072 835586
def cert14793 : SearchTree := .node [(10, .node []), (22, .node []), (25, .node [])]
theorem tree14793 : Closed state14793 := by
  apply closeTree state14793 [] cert14793
  · simp
  · decide
def state14809 := stateFrom [16, 1, 5, 0] 807411760 196610
def cert14809 : SearchTree := .node [(12, .node [(20, .node [])]), (20, .node [])]
theorem tree14809 : Closed state14809 := by
  apply closeTree state14809 [] cert14809
  · simp
  · decide
def state14833 := stateFrom [17, 1, 5, 0] 806359088 196610
def cert14833 : SearchTree := .node [(13, .node []), (21, .node [(24, .node [])]), (24, .node [])]
theorem tree14833 : Closed state14833 := by
  apply closeTree state14833 [] cert14833
  · simp
  · decide
def state14839 := stateFrom [20, 1, 5, 0] 805437488 3158018
def cert14839 : SearchTree := .node [(16, .node []), (24, .node []), (25, .node [])]
theorem tree14839 : Closed state14839 := by
  apply closeTree state14839 [] cert14839
  · simp
  · decide
def state14884 := stateFrom [21, 1, 5, 0] 805371952 3158018
def cert14884 : SearchTree := .node [(10, .node []), (17, .node [(24, .node []), (25, .node [])]), (24, .node []), (25, .node [])]
theorem tree14884 : Closed state14884 := by
  apply closeTree state14884 [] cert14884
  · simp
  · decide
def state14889 := stateFrom [24, 1, 5, 0] 807411760 50332418
def cert14889 : SearchTree := .node [(20, .node [])]
theorem tree14889 : Closed state14889 := by
  apply closeTree state14889 [] cert14889
  · simp
  · decide
def state14894 := stateFrom [25, 1, 5, 0] 806359088 50332418
def cert14894 : SearchTree := .node [(13, .node []), (21, .node [])]
theorem tree14894 : Closed state14894 := by
  apply closeTree state14894 [] cert14894
  · simp
  · decide
def state14895 := stateFrom [1, 5, 0] 805306416 2
def cert14895 : SearchTree := .node [(6, .node [(10, .node []), (11, .node []), (30, .node [])]), (8, .node [(6, .node []), (12, .node []), (13, .node [])]), (9, .hole 0), (10, .hole 1), (12, .hole 2), (13, .hole 3), (14, .hole 4), (16, .hole 5), (17, .hole 6), (20, .hole 7), (21, .hole 8), (24, .hole 9), (25, .hole 10)]
theorem tree14895 : Closed state14895 := by
  apply closeTree state14895 [state14724, state14754, state14759, state14765, state14793, state14809, state14833, state14839, state14884, state14889, state14894] cert14895
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree14724
    · exact tree14754
    · exact tree14759
    · exact tree14765
    · exact tree14793
    · exact tree14809
    · exact tree14833
    · exact tree14839
    · exact tree14884
    · exact tree14889
    · exact tree14894
  · decide
def state15052 := stateFrom [6, 2, 5, 0] 2684354600 1409286228
def cert15052 : SearchTree := .node [(1, .node [(9, .node [])]), (7, .node []), (9, .node []), (11, .node []), (13, .node []), (20, .node []), (21, .node [])]
theorem tree15052 : Closed state15052 := by
  apply closeTree state15052 [] cert15052
  · simp
  · decide
def state15107 := stateFrom [25, 8, 2, 5, 0] 2692876328 1192235844
def cert15107 : SearchTree := .node []
theorem tree15107 : Closed state15107 := by
  apply closeTree state15107 [] cert15107
  · simp
  · decide
def state15110 := stateFrom [8, 2, 5, 0] 2684354600 1157628228
def cert15110 : SearchTree := .node [(1, .node []), (7, .node [(11, .node [])]), (9, .node []), (11, .node []), (13, .node []), (19, .node []), (24, .node []), (25, .hole 0)]
theorem tree15110 : Closed state15110 := by
  apply closeTree state15110 [state15107] cert15110
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree15107
  · decide
def state15130 := stateFrom [9, 2, 5, 0] 2952790072 1241514628
def cert15130 : SearchTree := .node [(10, .node [])]
theorem tree15130 : Closed state15130 := by
  apply closeTree state15130 [] cert15130
  · simp
  · decide
def state15151 := stateFrom [10, 2, 5, 0] 2818572456 1094714628
def cert15151 : SearchTree := .node [(9, .node []), (22, .node [])]
theorem tree15151 : Closed state15151 := by
  apply closeTree state15151 [] cert15151
  · simp
  · decide
def state15186 := stateFrom [11, 2, 5, 0] 2751463528 1115687428
def cert15186 : SearchTree := .node [(7, .node []), (12, .node []), (14, .node []), (28, .node [])]
theorem tree15186 : Closed state15186 := by
  apply closeTree state15186 [] cert15186
  · simp
  · decide
def state15211 := stateFrom [12, 2, 5, 0] 2717909544 1078989828
def cert15211 : SearchTree := .node [(11, .node []), (18, .node []), (21, .node []), (27, .node [])]
theorem tree15211 : Closed state15211 := by
  apply closeTree state15211 [] cert15211
  · simp
  · decide
def state15260 := stateFrom [21, 13, 2, 5, 0] 2701689128 1084303364
def cert15260 : SearchTree := .node []
theorem tree15260 : Closed state15260 := by
  apply closeTree state15260 [] cert15260
  · simp
  · decide
def state15265 := stateFrom [13, 2, 5, 0] 2701132072 1084237828
def cert15265 : SearchTree := .node [(7, .node [(10, .node [(3, .node [(27, .node []), (30, .node [])])])]), (10, .node []), (14, .node []), (16, .node []), (21, .hole 0)]
theorem tree15265 : Closed state15265 := by
  apply closeTree state15265 [state15260] cert15265
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree15260
  · decide
def state15310 := stateFrom [14, 2, 5, 0] 2692745256 1075073028
def cert15310 : SearchTree := .node [(13, .node [(19, .node [(23, .node [])])]), (19, .node [(25, .node [(23, .node [(12, .node [])])])]), (25, .node [])]
theorem tree15310 : Closed state15310 := by
  apply closeTree state15310 [] cert15310
  · simp
  · decide
def state15339 := stateFrom [15, 2, 5, 0] 2688549928 1076404228
def cert15339 : SearchTree := .node [(7, .node []), (12, .node []), (18, .node [])]
theorem tree15339 : Closed state15339 := by
  apply closeTree state15339 [] cert15339
  · simp
  · decide
def state15370 := stateFrom [16, 2, 5, 0] 2686459944 1074085892
def cert15370 : SearchTree := .node [(1, .node []), (15, .node []), (19, .node [])]
theorem tree15370 : Closed state15370 := by
  apply closeTree state15370 [] cert15370
  · simp
  · decide
end E34C.Sorted16x2

namespace E34C.Sorted16x2
set_option maxRecDepth 10000
def state15404 := stateFrom [17, 2, 5, 0] 2685407272 1074429956
def cert15404 : SearchTree := .node [(1, .node []), (7, .node []), (14, .node []), (18, .node []), (22, .node [])]
theorem tree15404 : Closed state15404 := by
  apply closeTree state15404 [] cert15404
  · simp
  · decide
def state15465 := stateFrom [18, 2, 5, 0] 2684911656 1074085892
def cert15465 : SearchTree := .node [(1, .node []), (7, .node []), (10, .node []), (17, .node []), (21, .node []), (23, .node []), (26, .node [])]
theorem tree15465 : Closed state15465 := by
  apply closeTree state15465 [] cert15465
  · simp
  · decide
def state15528 := stateFrom [25, 19, 2, 5, 0] 2760132712 1109037572
def cert15528 : SearchTree := .node [(28, .node [])]
theorem tree15528 : Closed state15528 := by
  apply closeTree state15528 [] cert15528
  · simp
  · decide
def state15533 := stateFrom [19, 2, 5, 0] 2684633128 1074429956
def cert15533 : SearchTree := .node [(1, .node []), (7, .node []), (13, .node []), (16, .node []), (20, .node [(25, .node [])]), (22, .node []), (25, .hole 0), (28, .node [])]
theorem tree15533 : Closed state15533 := by
  apply closeTree state15533 [state15528] cert15533
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree15528
  · decide
def state15568 := stateFrom [20, 2, 5, 0] 2684485672 1075073028
def cert15568 : SearchTree := .node [(7, .node []), (19, .node [(25, .node [])]), (21, .node []), (23, .node []), (25, .node [])]
theorem tree15568 : Closed state15568 := by
  apply closeTree state15568 [] cert15568
  · simp
  · decide
def state15607 := stateFrom [21, 2, 5, 0] 2684420136 1076404228
def cert15607 : SearchTree := .node [(7, .node []), (11, .node []), (18, .node []), (20, .node []), (22, .node []), (24, .node []), (26, .node []), (27, .node [])]
theorem tree15607 : Closed state15607 := by
  apply closeTree state15607 [] cert15607
  · simp
  · decide
def state15640 := stateFrom [22, 2, 5, 0] 2684911656 1078989828
def cert15640 : SearchTree := .node [(7, .node []), (17, .node []), (21, .node []), (27, .node []), (28, .node [])]
theorem tree15640 : Closed state15640 := by
  apply closeTree state15640 [] cert15640
  · simp
  · decide
def state15666 := stateFrom [23, 2, 5, 0] 2684633128 1084237828
def cert15666 : SearchTree := .node [(7, .node []), (20, .node []), (26, .node [])]
theorem tree15666 : Closed state15666 := by
  apply closeTree state15666 [] cert15666
  · simp
  · decide
def state15687 := stateFrom [24, 2, 5, 0] 2686459944 1094714628
def cert15687 : SearchTree := .node [(18, .node []), (23, .node [])]
theorem tree15687 : Closed state15687 := by
  apply closeTree state15687 [] cert15687
  · simp
  · decide
def state15703 := stateFrom [25, 2, 5, 0] 2685407272 1115687428
def cert15703 : SearchTree := .node [(19, .node []), (22, .node []), (26, .node []), (28, .node [])]
theorem tree15703 : Closed state15703 := by
  apply closeTree state15703 [] cert15703
  · simp
  · decide
def state15718 := stateFrom [26, 2, 5, 0] 2692745256 1157628228
def cert15718 : SearchTree := .node [(25, .node []), (30, .node [])]
theorem tree15718 : Closed state15718 := by
  apply closeTree state15718 [] cert15718
  · simp
  · decide
def state15760 := stateFrom [27, 2, 5, 0] 2688549928 1241514628
def cert15760 : SearchTree := .node [(1, .node []), (7, .node []), (12, .node []), (17, .node []), (24, .node []), (28, .node []), (30, .node [])]
theorem tree15760 : Closed state15760 := by
  apply closeTree state15760 [] cert15760
  · simp
  · decide
def state15786 := stateFrom [28, 2, 5, 0] 2717909544 1409286228
def cert15786 : SearchTree := .node [(1, .node []), (11, .node []), (21, .node []), (27, .node [])]
theorem tree15786 : Closed state15786 := by
  apply closeTree state15786 [] cert15786
  · simp
  · decide
def state15827 := stateFrom [30, 2, 5, 0] 2818572456 1342177300
def cert15827 : SearchTree := .node [(1, .node []), (9, .node [])]
theorem tree15827 : Closed state15827 := by
  apply closeTree state15827 [] cert15827
  · simp
  · decide
def state15828 := stateFrom [2, 5, 0] 2684354600 1073741828
def cert15828 : SearchTree := .node [(4, .node [(7, .node [(10, .node [])]), (9, .node []), (10, .node []), (11, .node []), (20, .node []), (21, .node [])]), (6, .hole 0), (8, .hole 1), (9, .hole 2), (10, .hole 3), (11, .hole 4), (12, .hole 5), (13, .hole 6), (14, .hole 7), (15, .hole 8), (16, .hole 9), (17, .hole 10), (18, .hole 11), (19, .hole 12), (20, .hole 13), (21, .hole 14), (22, .hole 15), (23, .hole 16), (24, .hole 17), (25, .hole 18), (26, .hole 19), (27, .hole 20), (28, .hole 21), (30, .hole 22)]
theorem tree15828 : Closed state15828 := by
  apply closeTree state15828 [state15052, state15110, state15130, state15151, state15186, state15211, state15265, state15310, state15339, state15370, state15404, state15465, state15533, state15568, state15607, state15640, state15666, state15687, state15703, state15718, state15760, state15786, state15827] cert15828
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree15052
    · exact tree15110
    · exact tree15130
    · exact tree15151
    · exact tree15186
    · exact tree15211
    · exact tree15265
    · exact tree15310
    · exact tree15339
    · exact tree15370
    · exact tree15404
    · exact tree15465
    · exact tree15533
    · exact tree15568
    · exact tree15607
    · exact tree15640
    · exact tree15666
    · exact tree15687
    · exact tree15703
    · exact tree15718
    · exact tree15760
    · exact tree15786
    · exact tree15827
  · decide
def state15941 := stateFrom [13, 8, 4, 5, 0] 570425890 287318288
def cert15941 : SearchTree := .node []
theorem tree15941 : Closed state15941 := by
  apply closeTree state15941 [] cert15941
  · simp
  · decide
def state15946 := stateFrom [14, 8, 4, 5, 0] 608175202 293882128
def cert15946 : SearchTree := .node []
theorem tree15946 : Closed state15946 := by
  apply closeTree state15946 [] cert15946
  · simp
  · decide
def state15947 := stateFrom [17, 8, 4, 5, 0] 572531234 286396688
def cert15947 : SearchTree := .node []
theorem tree15947 : Closed state15947 := by
  apply closeTree state15947 [] cert15947
  · simp
  · decide
def state15948 := stateFrom [24, 8, 4, 5, 0] 537989154 287318288
def cert15948 : SearchTree := .node []
theorem tree15948 : Closed state15948 := by
  apply closeTree state15948 [] cert15948
  · simp
  · decide
def state15949 := stateFrom [25, 8, 4, 5, 0] 539107362 319820560
def cert15949 : SearchTree := .node []
theorem tree15949 : Closed state15949 := by
  apply closeTree state15949 [] cert15949
  · simp
  · decide
def state15950 := stateFrom [8, 4, 5, 0] 536870946 285212944
def cert15950 : SearchTree := .node [(6, .node []), (9, .node [(10, .node [(29, .node [(28, .node [])])]), (24, .node []), (25, .node [])]), (10, .node []), (13, .hole 0), (14, .hole 1), (17, .hole 2), (24, .hole 3), (25, .hole 4)]
theorem tree15950 : Closed state15950 := by
  apply closeTree state15950 [state15941, state15946, state15947, state15948, state15949] cert15950
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree15941
    · exact tree15946
    · exact tree15947
    · exact tree15948
    · exact tree15949
  · decide
def state15990 := stateFrom [10, 4, 5, 0] 671088802 339739728
def cert15990 : SearchTree := .node [(9, .node [(11, .node [])]), (11, .node []), (15, .node []), (21, .node []), (31, .node [])]
theorem tree15990 : Closed state15990 := by
  apply closeTree state15990 [] cert15990
  · simp
  · decide
def state15997 := stateFrom [12, 4, 5, 0] 570425890 286265616
def cert15997 : SearchTree := .node [(13, .node []), (17, .node []), (21, .node [])]
theorem tree15997 : Closed state15997 := by
  apply closeTree state15997 [] cert15997
  · simp
  · decide
def state16038 := stateFrom [13, 4, 5, 0] 553648418 304095760
def cert16038 : SearchTree := .node [(12, .node [(28, .node [(24, .node [])])]), (16, .node [(21, .node []), (28, .node [])]), (21, .node []), (28, .node [])]
theorem tree16038 : Closed state16038 := by
  apply closeTree state16038 [] cert16038
  · simp
  · decide
end E34C.Sorted16x2
