import Sorted16x2Compact12Bundle

namespace E34C.Sorted16x2
set_option maxRecDepth 10000
def state8757 := stateFrom [16, 9, 2, 0] 1208238212 33620480
def cert8757 : SearchTree := .node [(11, .node [(23, .node [])]), (23, .node [])]
theorem tree8757 : Closed state8757 := by
  apply closeTree state8757 [] cert8757
  · simp
  · decide
def state8783 := stateFrom [17, 9, 2, 0] 1208516740 50463488
def cert8783 : SearchTree := .node [(12, .node []), (13, .node []), (22, .node []), (28, .node [])]
theorem tree8783 : Closed state8783 := by
  apply closeTree state8783 [] cert8783
  · simp
  · decide
def state8820 := stateFrom [18, 9, 2, 0] 1208025220 42224128
def cert8820 : SearchTree := .node [(13, .node []), (14, .node []), (20, .node []), (25, .node [])]
theorem tree8820 : Closed state8820 := by
  apply closeTree state8820 [] cert8820
  · simp
  · decide
def state8861 := stateFrom [14, 12, 19, 9, 2, 0] 1744961700 39638528
def cert8861 : SearchTree := .node [(5, .node [(3, .node []), (8, .node []), (20, .node [])]), (27, .node [(20, .node []), (25, .node [])]), (30, .node [])]
theorem tree8861 : Closed state8861 := by
  apply closeTree state8861 [] cert8861
  · simp
  · decide
def state8867 := stateFrom [12, 19, 9, 2, 0] 1744961700 39360000
def cert8867 : SearchTree := .node [(14, .hole 0)]
theorem tree8867 : Closed state8867 := by
  apply closeTree state8867 [state8861] cert8867
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree8861
  · decide
def state8896 := stateFrom [19, 9, 2, 0] 1208090756 38307328
def cert8896 : SearchTree := .node [(11, .node []), (12, .hole 0), (14, .node []), (21, .node [(24, .node [(27, .node [(10, .node [])])])]), (24, .node [])]
theorem tree8896 : Closed state8896 := by
  apply closeTree state8896 [state8867] cert8896
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree8867
  · decide
def state8909 := stateFrom [20, 9, 2, 0] 1208238212 36712960
def cert8909 : SearchTree := .node [(25, .node [])]
theorem tree8909 : Closed state8909 := by
  apply closeTree state8909 [] cert8909
  · simp
  · decide
def state8935 := stateFrom [21, 9, 2, 0] 1208516740 36712960
def cert8935 : SearchTree := .node [(14, .node [(31, .node [])]), (24, .node []), (26, .node []), (31, .node [])]
theorem tree8935 : Closed state8935 := by
  apply closeTree state8935 [] cert8935
  · simp
  · decide
def state8955 := stateFrom [22, 9, 2, 0] 1209012356 38307328
def cert8955 : SearchTree := .node [(11, .node []), (17, .node []), (24, .node [])]
theorem tree8955 : Closed state8955 := by
  apply closeTree state8955 [] cert8955
  · simp
  · decide
def state8980 := stateFrom [23, 9, 2, 0] 1210065028 42224128
def cert8980 : SearchTree := .node [(11, .node []), (25, .node []), (28, .node [])]
theorem tree8980 : Closed state8980 := by
  apply closeTree state8980 [] cert8980
  · simp
  · decide
def state9009 := stateFrom [27, 19, 14, 24, 9, 2, 0] 1749025956 2201940744
def cert9009 : SearchTree := .node [(20, .node []), (25, .node [])]
theorem tree9009 : Closed state9009 := by
  apply closeTree state9009 [] cert9009
  · simp
  · decide
def state9016 := stateFrom [19, 14, 24, 9, 2, 0] 1749025956 52351744
def cert9016 : SearchTree := .node [(5, .node [(8, .node [])]), (10, .node [(8, .node []), (15, .node []), (20, .node [])]), (27, .hole 0), (30, .node [])]
theorem tree9016 : Closed state9016 := by
  apply closeTree state9016 [state9009] cert9016
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree9009
  · decide
def state9018 := stateFrom [14, 24, 9, 2, 0] 1212155012 51794688
def cert9018 : SearchTree := .node [(19, .hole 0)]
theorem tree9018 : Closed state9018 := by
  apply closeTree state9018 [state9016] cert9018
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree9016
  · decide
def state9055 := stateFrom [27, 31, 19, 24, 9, 2, 0] 1213207684 3004089144
def cert9055 : SearchTree := .node [(5, .node []), (15, .node []), (25, .node [])]
theorem tree9055 : Closed state9055 := by
  apply closeTree state9055 [] cert9055
  · simp
  · decide
def state9062 := stateFrom [31, 19, 24, 9, 2, 0] 1213207684 2735375144
def cert9062 : SearchTree := .node [(10, .node [(5, .node []), (8, .node [])]), (20, .node [(8, .node [])]), (27, .hole 0), (30, .node [])]
theorem tree9062 : Closed state9062 := by
  apply closeTree state9062 [state9055] cert9062
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree9055
  · decide
def state9063 := stateFrom [19, 24, 9, 2, 0] 1212155012 51020544
def cert9063 : SearchTree := .node [(21, .node [(10, .node []), (27, .node [])]), (31, .hole 0)]
theorem tree9063 : Closed state9063 := by
  apply closeTree state9063 [state9062] cert9063
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree9062
  · decide
def state9072 := stateFrom [24, 9, 2, 0] 1212155012 50463488
def cert9072 : SearchTree := .node [(11, .node []), (14, .hole 0), (19, .hole 1), (21, .node []), (26, .node []), (31, .node [])]
theorem tree9072 : Closed state9072 := by
  apply closeTree state9072 [state9018, state9063] cert9072
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree9018
    · exact tree9063
  · decide
def state9143 := stateFrom [25, 9, 2, 0] 1216350340 33620480
def cert9143 : SearchTree := .node [(1, .node []), (8, .node []), (14, .node [(18, .node [])]), (17, .node []), (18, .node []), (20, .node []), (24, .node [])]
theorem tree9143 : Closed state9143 := by
  apply closeTree state9143 [] cert9143
  · simp
  · decide
def state9166 := stateFrom [26, 9, 2, 0] 1224737156 101220928
def cert9166 : SearchTree := .node [(1, .node []), (11, .node []), (28, .node [])]
theorem tree9166 : Closed state9166 := by
  apply closeTree state9166 [] cert9166
  · simp
  · decide
def state9183 := stateFrom [28, 9, 2, 0] 1275068612 304095760
def cert9183 : SearchTree := .node [(3, .node [])]
theorem tree9183 : Closed state9183 := by
  apply closeTree state9183 [] cert9183
  · simp
  · decide
def state9247 := stateFrom [19, 29, 9, 2, 0] 1212155012 572166688
def cert9247 : SearchTree := .node []
theorem tree9247 : Closed state9247 := by
  apply closeTree state9247 [] cert9247
  · simp
  · decide
def state9251 := stateFrom [22, 29, 9, 2, 0] 1208516740 575673888
def cert9251 : SearchTree := .node []
theorem tree9251 : Closed state9251 := by
  apply closeTree state9251 [] cert9251
  · simp
  · decide
def state9255 := stateFrom [25, 29, 9, 2, 0] 1476460692 579869216
def cert9255 : SearchTree := .node []
theorem tree9255 : Closed state9255 := by
  apply closeTree state9255 [] cert9255
  · simp
  · decide
def state9257 := stateFrom [28, 29, 9, 2, 0] 1210065030 907022960
def cert9257 : SearchTree := .node []
theorem tree9257 : Closed state9257 := by
  apply closeTree state9257 [] cert9257
  · simp
  · decide
def state9258 := stateFrom [31, 29, 9, 2, 0] 1212155012 2718962216
def cert9258 : SearchTree := .node []
theorem tree9258 : Closed state9258 := by
  apply closeTree state9258 [] cert9258
  · simp
  · decide
def state9259 := stateFrom [29, 9, 2, 0] 1207959684 571478560
def cert9259 : SearchTree := .node [(3, .node []), (6, .node []), (8, .node []), (11, .node []), (13, .node []), (14, .node [(31, .node [])]), (18, .node []), (19, .hole 0), (22, .hole 1), (25, .hole 2), (28, .hole 3), (31, .hole 4)]
theorem tree9259 : Closed state9259 := by
  apply closeTree state9259 [state9247, state9251, state9255, state9257, state9258] cert9259
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree9247
    · exact tree9251
    · exact tree9255
    · exact tree9257
    · exact tree9258
  · decide
def state9308 := stateFrom [31, 9, 2, 0] 1744830628 2185233928
def cert9308 : SearchTree := .node [(1, .node []), (11, .node []), (12, .node [(14, .node [])]), (14, .node []), (24, .node [])]
theorem tree9308 : Closed state9308 := by
  apply closeTree state9308 [] cert9308
  · simp
  · decide
def state9309 := stateFrom [9, 2, 0] 1207959684 33554944
def cert9309 : SearchTree := .node [(10, .node [(5, .node []), (11, .node []), (12, .node []), (17, .node [])]), (12, .hole 0), (13, .node [(6, .node []), (18, .node [])]), (15, .hole 1), (16, .hole 2), (17, .hole 3), (18, .hole 4), (19, .hole 5), (20, .hole 6), (21, .hole 7), (22, .hole 8), (23, .hole 9), (24, .hole 10), (25, .hole 11), (26, .hole 12), (28, .hole 13), (29, .hole 14), (31, .hole 15)]
theorem tree9309 : Closed state9309 := by
  apply closeTree state9309 [state8661, state8718, state8757, state8783, state8820, state8896, state8909, state8935, state8955, state8980, state9072, state9143, state9166, state9183, state9259, state9308] cert9309
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree8661
    · exact tree8718
    · exact tree8757
    · exact tree8783
    · exact tree8820
    · exact tree8896
    · exact tree8909
    · exact tree8935
    · exact tree8955
    · exact tree8980
    · exact tree9072
    · exact tree9143
    · exact tree9166
    · exact tree9183
    · exact tree9259
    · exact tree9308
  · decide
end E34C.Sorted16x2

namespace E34C.Sorted16x2
set_option maxRecDepth 10000
def state9360 := stateFrom [19, 3, 11, 10, 2, 0] 1124139780 2160757770
def cert9360 : SearchTree := .node [(16, .node [(14, .node [])]), (24, .node [(22, .node [])]), (25, .node [(23, .node [])])]
theorem tree9360 : Closed state9360 := by
  apply closeTree state9360 [] cert9360
  · simp
  · decide
def state9364 := stateFrom [3, 11, 10, 2, 0] 1124074244 2160069642
def cert9364 : SearchTree := .node [(18, .node [(17, .node [(15, .node [])]), (24, .node [(22, .node [])]), (25, .node [(23, .node [])])]), (19, .hole 0)]
theorem tree9364 : Closed state9364 := by
  apply closeTree state9364 [state9360] cert9364
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree9360
  · decide
def state9395 := stateFrom [11, 10, 2, 0] 1124074244 12585986
def cert9395 : SearchTree := .node [(3, .hole 0), (12, .node []), (13, .node []), (18, .node []), (19, .node [])]
theorem tree9395 : Closed state9395 := by
  apply closeTree state9395 [state9364] cert9395
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree9364
  · decide
def state9453 := stateFrom [15, 10, 2, 0] 1092624644 541623328
def cert9453 : SearchTree := .node [(31, .node [])]
theorem tree9453 : Closed state9453 := by
  apply closeTree state9453 [] cert9453
  · simp
  · decide
def state9464 := stateFrom [16, 10, 2, 0] 1090797828 71369792
def cert9464 : SearchTree := .node [(12, .node []), (28, .node [])]
theorem tree9464 : Closed state9464 := by
  apply closeTree state9464 [] cert9464
  · simp
  · decide
def state9486 := stateFrom [20, 10, 2, 0] 1090797828 5248000
def cert9486 : SearchTree := .node [(12, .node [(28, .node [])]), (28, .node [])]
theorem tree9486 : Closed state9486 := by
  apply closeTree state9486 [] cert9486
  · simp
  · decide
def state9529 := stateFrom [12, 26, 10, 2, 0] 1090797828 72422464
def cert9529 : SearchTree := .node []
theorem tree9529 : Closed state9529 := by
  apply closeTree state9529 [] cert9529
  · simp
  · decide
def state9531 := stateFrom [18, 26, 10, 2, 0] 1090519300 71648320
def cert9531 : SearchTree := .node []
theorem tree9531 : Closed state9531 := by
  apply closeTree state9531 [] cert9531
  · simp
  · decide
def state9532 := stateFrom [28, 26, 10, 2, 0] 1090797828 339805264
def cert9532 : SearchTree := .node []
theorem tree9532 : Closed state9532 := by
  apply closeTree state9532 [] cert9532
  · simp
  · decide
def state9533 := stateFrom [26, 10, 2, 0] 1090519300 71369792
def cert9533 : SearchTree := .node [(3, .node [(18, .node [(9, .node [(7, .node [])]), (17, .node []), (25, .node [(23, .node [])])])]), (11, .node []), (12, .hole 0), (18, .hole 1), (28, .hole 2)]
theorem tree9533 : Closed state9533 := by
  apply closeTree state9533 [state9529, state9531, state9532] cert9533
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree9529
    · exact tree9531
    · exact tree9532
  · decide
def state9543 := stateFrom [28, 10, 2, 0] 1157628228 272909328
def cert9543 : SearchTree := .node [(12, .node []), (16, .node [])]
theorem tree9543 : Closed state9543 := by
  apply closeTree state9543 [] cert9543
  · simp
  · decide
def state9544 := stateFrom [10, 2, 0] 1090519300 4195328
def cert9544 : SearchTree := .node [(11, .hole 0), (13, .node [(1, .node []), (12, .node []), (15, .node []), (21, .node [])]), (14, .node [(16, .node [])]), (15, .hole 1), (16, .hole 2), (20, .hole 3), (26, .hole 4), (28, .hole 5)]
theorem tree9544 : Closed state9544 := by
  apply closeTree state9544 [state9395, state9453, state9464, state9486, state9533, state9543] cert9544
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree9395
    · exact tree9453
    · exact tree9464
    · exact tree9486
    · exact tree9533
    · exact tree9543
  · decide
def state9599 := stateFrom [14, 11, 2, 0] 1108349444 545540128
def cert9599 : SearchTree := .node [(16, .node [(23, .node [(20, .node [(15, .node [])])])]), (18, .node []), (23, .node []), (31, .node [])]
theorem tree9599 : Closed state9599 := by
  apply closeTree state9599 [] cert9599
  · simp
  · decide
def state9645 := stateFrom [16, 11, 2, 0] 1107575300 142674048
def cert9645 : SearchTree := .node [(13, .node []), (29, .node [])]
theorem tree9645 : Closed state9645 := by
  apply closeTree state9645 [] cert9645
  · simp
  · decide
def state9668 := stateFrom [17, 11, 2, 0] 1107853828 75630656
def cert9668 : SearchTree := .node [(13, .node []), (24, .node []), (28, .node [])]
theorem tree9668 : Closed state9668 := by
  apply closeTree state9668 [] cert9668
  · simp
  · decide
def state9712 := stateFrom [13, 19, 11, 2, 0] 1174536772 27830528
def cert9712 : SearchTree := .node []
theorem tree9712 : Closed state9712 := by
  apply closeTree state9712 [] cert9712
  · simp
  · decide
def state9719 := stateFrom [15, 19, 11, 2, 0] 1375863316 27830528
def cert9719 : SearchTree := .node []
theorem tree9719 : Closed state9719 := by
  apply closeTree state9719 [] cert9719
  · simp
  · decide
def state9725 := stateFrom [18, 19, 11, 2, 0] 1107427846 26069248
def cert9725 : SearchTree := .node []
theorem tree9725 : Closed state9725 := by
  apply closeTree state9725 [] cert9725
  · simp
  · decide
def state9729 := stateFrom [21, 19, 11, 2, 0] 1111623172 27830528
def cert9729 : SearchTree := .node []
theorem tree9729 : Closed state9729 := by
  apply closeTree state9729 [] cert9729
  · simp
  · decide
def state9733 := stateFrom [26, 19, 11, 2, 0] 1107427844 92834112
def cert9733 : SearchTree := .node []
theorem tree9733 : Closed state9733 := by
  apply closeTree state9733 [] cert9733
  · simp
  · decide
def state9736 := stateFrom [19, 11, 2, 0] 1107427844 25725184
def cert9736 : SearchTree := .node [(10, .node [(26, .node [(1, .node [(31, .node [])]), (16, .node [(14, .node [])]), (25, .node [(23, .node [])])])]), (13, .hole 0), (15, .hole 1), (18, .hole 2), (21, .hole 3), (26, .hole 4)]
theorem tree9736 : Closed state9736 := by
  apply closeTree state9736 [state9712, state9719, state9725, state9729, state9733] cert9736
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree9712
    · exact tree9719
    · exact tree9725
    · exact tree9729
    · exact tree9733
  · decide
def state9772 := stateFrom [14, 29, 13, 20, 11, 2, 0] 1107640836 2897787112
def cert9772 : SearchTree := .node [(7, .node [(12, .node []), (28, .node [])]), (12, .node [(23, .node [])]), (23, .node [(28, .node [])]), (28, .node [])]
theorem tree9772 : Closed state9772 := by
  apply closeTree state9772 [] cert9772
  · simp
  · decide
def state9795 := stateFrom [30, 29, 13, 20, 11, 2, 0] 1107640836 3103308984
def cert9795 : SearchTree := .node [(7, .node [(12, .node []), (28, .node [])]), (12, .node [(23, .node [])]), (23, .node [(28, .node [])]), (28, .node [])]
theorem tree9795 : Closed state9795 := by
  apply closeTree state9795 [] cert9795
  · simp
  · decide
def state9796 := stateFrom [29, 13, 20, 11, 2, 0] 1107640836 682637472
def cert9796 : SearchTree := .node [(14, .hole 0), (30, .hole 1)]
theorem tree9796 : Closed state9796 := by
  apply closeTree state9796 [state9772, state9795] cert9796
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree9772
    · exact tree9795
  · decide
def state9797 := stateFrom [13, 20, 11, 2, 0] 1107575300 11548672
def cert9797 : SearchTree := .node [(29, .hole 0)]
theorem tree9797 : Closed state9797 := by
  apply closeTree state9797 [state9796] cert9797
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree9796
  · decide
def state9810 := stateFrom [20, 11, 2, 0] 1107575300 9443328
def cert9810 : SearchTree := .node [(6, .node []), (13, .hole 0), (15, .node []), (22, .node []), (29, .node [])]
theorem tree9810 : Closed state9810 := by
  apply closeTree state9810 [state9797] cert9810
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree9797
  · decide
def state9826 := stateFrom [21, 11, 2, 0] 1107853828 14691328
def cert9826 : SearchTree := .node [(28, .node [])]
theorem tree9826 : Closed state9826 := by
  apply closeTree state9826 [] cert9826
  · simp
  · decide
def state9852 := stateFrom [22, 11, 2, 0] 1108349444 14691328
def cert9852 : SearchTree := .node [(10, .node []), (18, .node []), (23, .node []), (31, .node [])]
theorem tree9852 : Closed state9852 := by
  apply closeTree state9852 [] cert9852
  · simp
  · decide
def state9892 := stateFrom [23, 11, 2, 0] 1109402116 9443328
def cert9892 : SearchTree := .node [(7, .node []), (10, .node []), (16, .node []), (18, .node []), (22, .node [])]
theorem tree9892 : Closed state9892 := by
  apply closeTree state9892 [] cert9892
  · simp
  · decide
def state9910 := stateFrom [24, 11, 2, 0] 1111492100 25725184
def cert9910 : SearchTree := .node [(1, .node []), (26, .node [])]
theorem tree9910 : Closed state9910 := by
  apply closeTree state9910 [] cert9910
  · simp
  · decide
end E34C.Sorted16x2
