import Sorted32Compact12Bundle

namespace E34C.Sorted32
set_option maxRecDepth 10000
def state8744 := stateFrom [26, 13, 1, 0] 2182090882 67641408
def cert8744 : SearchTree := .node [(6, .node [(14, .node [])]), (14, .node []), (27, .node [])]
theorem tree8744 : Closed state8744 := by
  apply closeTree state8744 [] cert8744
  · simp
  · decide
def state8765 := stateFrom [27, 13, 1, 0] 2215645250 135028768
def cert8765 : SearchTree := .node [(15, .node []), (19, .node []), (25, .node [])]
theorem tree8765 : Closed state8765 := by
  apply closeTree state8765 [] cert8765
  · simp
  · decide
def state8781 := stateFrom [28, 13, 1, 0] 2282754082 269131792
def cert8781 : SearchTree := .node [(8, .node []), (29, .node [])]
theorem tree8781 : Closed state8781 := by
  apply closeTree state8781 [] cert8781
  · simp
  · decide
def state8813 := stateFrom [29, 13, 1, 0] 2416971794 537468936
def cert8813 : SearchTree := .node [(9, .node []), (14, .node []), (17, .node []), (25, .node []), (30, .node [])]
theorem tree8813 : Closed state8813 := by
  apply closeTree state8813 [] cert8813
  · simp
  · decide
def state8839 := stateFrom [30, 13, 1, 0] 2685407242 1074438148
def cert8839 : SearchTree := .node [(10, .node []), (14, .node []), (16, .node [])]
theorem tree8839 : Closed state8839 := by
  apply closeTree state8839 [] cert8839
  · simp
  · decide
def state8840 := stateFrom [13, 1, 0] 2148536322 532480
def cert8840 : SearchTree := .node [(15, .node [(3, .node []), (16, .node []), (27, .node []), (29, .node [])]), (16, .hole 0), (17, .hole 1), (18, .node [(19, .node []), (30, .node [])]), (19, .hole 2), (21, .hole 3), (22, .hole 4), (24, .hole 5), (26, .hole 6), (27, .hole 7), (28, .hole 8), (29, .hole 9), (30, .hole 10)]
theorem tree8840 : Closed state8840 := by
  apply closeTree state8840 [state8474, state8527, state8560, state8627, state8661, state8700, state8744, state8765, state8781, state8813, state8839] cert8840
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree8474
    · exact tree8527
    · exact tree8560
    · exact tree8627
    · exact tree8661
    · exact tree8700
    · exact tree8744
    · exact tree8765
    · exact tree8781
    · exact tree8813
    · exact tree8839
  · decide
def state8912 := stateFrom [18, 14, 1, 0] 2148179970 268714000
def cert8912 : SearchTree := .node [(3, .node []), (30, .node [])]
theorem tree8912 : Closed state8912 := by
  apply closeTree state8912 [] cert8912
  · simp
  · decide
def state8953 := stateFrom [20, 14, 1, 0] 2148016130 68440128
def cert8953 : SearchTree := .node [(4, .node []), (15, .node []), (17, .node []), (21, .node []), (27, .node []), (30, .node [])]
theorem tree8953 : Closed state8953 := by
  apply closeTree state8953 [] cert8953
  · simp
  · decide
def state8982 := stateFrom [21, 14, 1, 0] 2149068802 35932288
def cert8982 : SearchTree := .node [(8, .node []), (9, .node []), (15, .node []), (22, .node []), (26, .node [])]
theorem tree8982 : Closed state8982 := by
  apply closeTree state8982 [] cert8982
  · simp
  · decide
def state8999 := stateFrom [22, 14, 1, 0] 2150115330 21251328
def cert8999 : SearchTree := .node [(3, .node [])]
theorem tree8999 : Closed state8999 := by
  apply closeTree state8999 [] cert8999
  · simp
  · decide
def state9055 := stateFrom [23, 14, 1, 0] 2152211458 8667648
def cert9055 : SearchTree := .node [(3, .node [(4, .node []), (24, .node [])]), (4, .node [(24, .node [])]), (15, .node []), (24, .node []), (25, .node [])]
theorem tree9055 : Closed state9055 := by
  apply closeTree state9055 [] cert9055
  · simp
  · decide
def state9085 := stateFrom [24, 14, 1, 0] 2156405250 21251328
def cert9085 : SearchTree := .node [(3, .node []), (5, .node []), (15, .node [])]
theorem tree9085 : Closed state9085 := by
  apply closeTree state9085 [] cert9085
  · simp
  · decide
def state9115 := stateFrom [25, 14, 1, 0] 2164793602 35932288
def cert9115 : SearchTree := .node [(6, .node [(26, .node [(8, .node [(28, .node [])]), (31, .node [(11, .node [])])])]), (26, .node [])]
theorem tree9115 : Closed state9115 := by
  apply closeTree state9115 [] cert9115
  · simp
  · decide
def state9137 := stateFrom [26, 14, 1, 0] 2181570690 68440128
def cert9137 : SearchTree := .node [(15, .node []), (21, .node []), (27, .node [])]
theorem tree9137 : Closed state9137 := by
  apply closeTree state9137 [] cert9137
  · simp
  · decide
def state9172 := stateFrom [28, 14, 1, 0] 2282233890 268714000
def cert9172 : SearchTree := .node [(8, .node []), (9, .node []), (15, .node []), (21, .node []), (29, .node [])]
theorem tree9172 : Closed state9172 := by
  apply closeTree state9172 [] cert9172
  · simp
  · decide
def state9195 := stateFrom [29, 14, 1, 0] 2416451602 537313288
def cert9195 : SearchTree := .node [(10, .node []), (16, .node []), (27, .node []), (30, .node [])]
theorem tree9195 : Closed state9195 := by
  apply closeTree state9195 [] cert9195
  · simp
  · decide
def state9226 := stateFrom [30, 14, 1, 0] 2684887050 1074085892
def cert9226 : SearchTree := .node [(6, .node []), (11, .node []), (17, .node []), (22, .node []), (27, .node [])]
theorem tree9226 : Closed state9226 := by
  apply closeTree state9226 [] cert9226
  · simp
  · decide
def state9227 := stateFrom [14, 1, 0] 2148016130 278528
def cert9227 : SearchTree := .node [(16, .node [(3, .node []), (29, .node [])]), (17, .node [(4, .node []), (15, .node []), (18, .node []), (30, .node [])]), (18, .hole 0), (20, .hole 1), (21, .hole 2), (22, .hole 3), (23, .hole 4), (24, .hole 5), (25, .hole 6), (26, .hole 7), (28, .hole 8), (29, .hole 9), (30, .hole 10)]
theorem tree9227 : Closed state9227 := by
  apply closeTree state9227 [state8912, state8953, state8982, state8999, state9055, state9085, state9115, state9137, state9172, state9195, state9226] cert9227
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree8912
    · exact tree8953
    · exact tree8982
    · exact tree8999
    · exact tree9055
    · exact tree9085
    · exact tree9115
    · exact tree9137
    · exact tree9172
    · exact tree9195
    · exact tree9226
  · decide
def state9307 := stateFrom [29, 19, 15, 1, 0] 2151957506 806002712
def cert9307 : SearchTree := .node []
theorem tree9307 : Closed state9307 := by
  apply closeTree state9307 [] cert9307
  · simp
  · decide
def state9308 := stateFrom [19, 15, 1, 0] 2147762178 269131792
def cert9308 : SearchTree := .node [(3, .node []), (5, .node []), (12, .node []), (16, .node [(17, .node [])]), (17, .node []), (20, .node []), (22, .node []), (29, .hole 0)]
theorem tree9308 : Closed state9308 := by
  apply closeTree state9308 [state9307] cert9308
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree9307
  · decide
def state9350 := stateFrom [20, 15, 1, 0] 2148294658 135434272
def cert9350 : SearchTree := .node [(6, .node [(29, .node [(23, .node [(22, .node [])])])]), (7, .node []), (16, .node []), (21, .node []), (29, .node [])]
theorem tree9350 : Closed state9350 := by
  apply closeTree state9350 [] cert9350
  · simp
  · decide
def state9393 := stateFrom [22, 15, 1, 0] 2149861378 37913728
def cert9393 : SearchTree := .node [(4, .node []), (26, .node [])]
theorem tree9393 : Closed state9393 := by
  apply closeTree state9393 [] cert9393
  · simp
  · decide
def state9412 := stateFrom [23, 15, 1, 0] 2151957506 25330432
def cert9412 : SearchTree := .node [(5, .node [])]
theorem tree9412 : Closed state9412 := by
  apply closeTree state9412 [] cert9412
  · simp
  · decide
end E34C.Sorted32

namespace E34C.Sorted32
set_option maxRecDepth 10000
def state9457 := stateFrom [25, 15, 1, 0] 2164539650 37913728
def cert9457 : SearchTree := .node [(7, .node [(16, .node [(18, .node [])])]), (16, .node []), (17, .node [])]
theorem tree9457 : Closed state9457 := by
  apply closeTree state9457 [] cert9457
  · simp
  · decide
def state9470 := stateFrom [26, 15, 1, 0] 2181316738 69371968
def cert9470 : SearchTree := .node [(22, .node []), (27, .node [])]
theorem tree9470 : Closed state9470 := by
  apply closeTree state9470 [] cert9470
  · simp
  · decide
def state9508 := stateFrom [27, 15, 1, 0] 2214871106 135434272
def cert9508 : SearchTree := .node [(9, .node [(28, .node [])]), (13, .node []), (21, .node [(28, .node [])]), (28, .node []), (29, .node [])]
theorem tree9508 : Closed state9508 := by
  apply closeTree state9508 [] cert9508
  · simp
  · decide
def state9528 := stateFrom [28, 15, 1, 0] 2281979938 269131792
def cert9528 : SearchTree := .node [(10, .node []), (29, .node [])]
theorem tree9528 : Closed state9528 := by
  apply closeTree state9528 [] cert9528
  · simp
  · decide
def state9561 := stateFrom [30, 15, 1, 0] 2684633098 1073905668
def cert9561 : SearchTree := .node [(12, .node [(16, .node [])]), (16, .node [])]
theorem tree9561 : Closed state9561 := by
  apply closeTree state9561 [] cert9561
  · simp
  · decide
def state9562 := stateFrom [15, 1, 0] 2147762178 163840
def cert9562 : SearchTree := .node [(17, .node [(3, .node []), (29, .node [])]), (19, .hole 0), (20, .hole 1), (21, .node [(3, .node []), (7, .node []), (28, .node [])]), (22, .hole 2), (23, .hole 3), (25, .hole 4), (26, .hole 5), (27, .hole 6), (28, .hole 7), (30, .hole 8)]
theorem tree9562 : Closed state9562 := by
  apply closeTree state9562 [state9308, state9350, state9393, state9412, state9457, state9470, state9508, state9528, state9561] cert9562
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree9308
    · exact tree9350
    · exact tree9393
    · exact tree9412
    · exact tree9457
    · exact tree9470
    · exact tree9508
    · exact tree9528
    · exact tree9561
  · decide
def state9629 := stateFrom [19, 16, 1, 0] 2147926018 537468936
def cert9629 : SearchTree := .node [(4, .node []), (5, .node []), (20, .node []), (30, .node [])]
theorem tree9629 : Closed state9629 := by
  apply closeTree state9629 [] cert9629
  · simp
  · decide
def state9683 := stateFrom [21, 16, 1, 0] 2148700162 136382496
def cert9683 : SearchTree := .node [(4, .node []), (6, .node []), (22, .node [])]
theorem tree9683 : Closed state9683 := by
  apply closeTree state9683 [] cert9683
  · simp
  · decide
def state9704 := stateFrom [22, 16, 1, 0] 2149746690 71369792
def cert9704 : SearchTree := .node [(5, .node [])]
theorem tree9704 : Closed state9704 := by
  apply closeTree state9704 [] cert9704
  · simp
  · decide
def state9719 := stateFrom [23, 16, 1, 0] 2151842818 42009216
def cert9719 : SearchTree := .node [(6, .node [])]
theorem tree9719 : Closed state9719 := by
  apply closeTree state9719 [] cert9719
  · simp
  · decide
def state9755 := stateFrom [24, 16, 1, 0] 2156036610 16843008
def cert9755 : SearchTree := .node [(7, .node [(25, .node [])]), (25, .node [])]
theorem tree9755 : Closed state9755 := by
  apply closeTree state9755 [] cert9755
  · simp
  · decide
def state9781 := stateFrom [25, 16, 1, 0] 2164424962 42009216
def cert9781 : SearchTree := .node [(10, .node []), (26, .node [])]
theorem tree9781 : Closed state9781 := by
  apply closeTree state9781 [] cert9781
  · simp
  · decide
def state9806 := stateFrom [26, 16, 1, 0] 2181202050 71369792
def cert9806 : SearchTree := .node [(9, .node []), (11, .node [])]
theorem tree9806 : Closed state9806 := by
  apply closeTree state9806 [] cert9806
  · simp
  · decide
def state9825 := stateFrom [27, 16, 1, 0] 2214756418 136382496
def cert9825 : SearchTree := .node [(10, .node []), (28, .node [])]
theorem tree9825 : Closed state9825 := by
  apply closeTree state9825 [] cert9825
  · simp
  · decide
def state9846 := stateFrom [28, 16, 1, 0] 2281865250 269553680
def cert9846 : SearchTree := .node [(11, .node []), (22, .node [])]
theorem tree9846 : Closed state9846 := by
  apply closeTree state9846 [] cert9846
  · simp
  · decide
def state9876 := stateFrom [29, 16, 1, 0] 2416082962 537468936
def cert9876 : SearchTree := .node [(12, .node [(14, .node []), (30, .node [])]), (14, .node []), (30, .node [])]
theorem tree9876 : Closed state9876 := by
  apply closeTree state9876 [] cert9876
  · simp
  · decide
def state9900 := stateFrom [30, 16, 1, 0] 2684518410 1074085892
def cert9900 : SearchTree := .node [(13, .node []), (19, .node [])]
theorem tree9900 : Closed state9900 := by
  apply closeTree state9900 [] cert9900
  · simp
  · decide
def state9901 := stateFrom [16, 1, 0] 2147647490 65536
def cert9901 : SearchTree := .node [(18, .node [(3, .node []), (10, .node []), (19, .node []), (26, .node [])]), (19, .hole 0), (20, .node [(3, .node [])]), (21, .hole 1), (22, .hole 2), (23, .hole 3), (24, .hole 4), (25, .hole 5), (26, .hole 6), (27, .hole 7), (28, .hole 8), (29, .hole 9), (30, .hole 10)]
theorem tree9901 : Closed state9901 := by
  apply closeTree state9901 [state9629, state9683, state9704, state9719, state9755, state9781, state9806, state9825, state9846, state9876, state9900] cert9901
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree9629
    · exact tree9683
    · exact tree9704
    · exact tree9719
    · exact tree9755
    · exact tree9781
    · exact tree9806
    · exact tree9825
    · exact tree9846
    · exact tree9876
    · exact tree9900
  · decide
def state9969 := stateFrom [20, 17, 1, 0] 2148081666 538087432
def cert9969 : SearchTree := .node [(4, .node []), (7, .node []), (18, .node []), (21, .node []), (30, .node [])]
theorem tree9969 : Closed state9969 := by
  apply closeTree state9969 [] cert9969
  · simp
  · decide
def state10008 := stateFrom [5, 21, 17, 1, 0] 2148601858 404916272
def cert10008 : SearchTree := .node [(29, .node [(8, .node [(7, .node [])]), (12, .node [(11, .node [])]), (24, .node [(23, .node [])])])]
theorem tree10008 : Closed state10008 := by
  apply closeTree state10008 [] cert10008
  · simp
  · decide
def state10033 := stateFrom [21, 17, 1, 0] 2148601858 270698512
def cert10033 : SearchTree := .node [(3, .node []), (5, .hole 0), (18, .node []), (19, .node []), (22, .node []), (29, .node [])]
theorem tree10033 : Closed state10033 := by
  apply closeTree state10033 [state10008] cert10033
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree10008
  · decide
def state10071 := stateFrom [22, 17, 1, 0] 2149648386 138576928
def cert10071 : SearchTree := .node [(6, .node []), (18, .node []), (23, .node []), (28, .node [])]
theorem tree10071 : Closed state10071 := by
  apply closeTree state10071 [] cert10071
  · simp
  · decide
def state10111 := stateFrom [24, 23, 17, 1, 0] 2185299074 92439360
def cert10111 : SearchTree := .node []
theorem tree10111 : Closed state10111 := by
  apply closeTree state10111 [] cert10111
  · simp
  · decide
def state10112 := stateFrom [27, 23, 17, 1, 0] 2420179986 209879648
def cert10112 : SearchTree := .node []
theorem tree10112 : Closed state10112 := by
  apply closeTree state10112 [] cert10112
  · simp
  · decide
def state10114 := stateFrom [23, 17, 1, 0] 2151744514 75661888
def cert10114 : SearchTree := .node [(4, .node []), (7, .node [(18, .node [(5, .node [(26, .node [])]), (21, .node [])])]), (18, .node []), (20, .node []), (24, .hole 0), (27, .hole 1)]
theorem tree10114 : Closed state10114 := by
  apply closeTree state10114 [state10111, state10112] cert10114
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree10111
    · exact tree10112
  · decide
def state10157 := stateFrom [24, 17, 1, 0] 2155938306 50495872
def cert10157 : SearchTree := .node [(8, .node []), (15, .node []), (18, .node []), (26, .node [])]
theorem tree10157 : Closed state10157 := by
  apply closeTree state10157 [] cert10157
  · simp
  · decide
def state10179 := stateFrom [23, 7, 18, 10, 26, 17, 1, 0] 2197881218 753856104
def cert10179 : SearchTree := .node []
theorem tree10179 : Closed state10179 := by
  apply closeTree state10179 [] cert10179
  · simp
  · decide
end E34C.Sorted32
