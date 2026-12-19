import Sorted16x2Compact14Bundle

namespace E34C.Sorted16x2
set_option maxRecDepth 10000
def state9980 := stateFrom [18, 26, 11, 2, 0] 1124074244 75974720
def cert9980 : SearchTree := .node [(19, .node [(1, .node []), (8, .node [(6, .node [])]), (25, .node [(23, .node [])])])]
theorem tree9980 : Closed state9980 := by
  apply closeTree state9980 [] cert9980
  · simp
  · decide
def state9985 := stateFrom [19, 26, 11, 2, 0] 1124074244 76187712
def cert9985 : SearchTree := .node []
theorem tree9985 : Closed state9985 := by
  apply closeTree state9985 [] cert9985
  · simp
  · decide
def state9990 := stateFrom [28, 26, 11, 2, 0] 1124631300 344066128
def cert9990 : SearchTree := .node []
theorem tree9990 : Closed state9990 := by
  apply closeTree state9990 [] cert9990
  · simp
  · decide
def state9992 := stateFrom [26, 11, 2, 0] 1124074244 75630656
def cert9992 : SearchTree := .node [(3, .node [(19, .node [(8, .node [(6, .node [])]), (16, .node []), (25, .node [(23, .node [])])])]), (13, .node []), (18, .hole 0), (19, .hole 1), (28, .hole 2)]
theorem tree9992 : Closed state9992 := by
  apply closeTree state9992 [state9980, state9985, state9990] cert9992
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree9980
    · exact tree9985
    · exact tree9990
  · decide
def state10035 := stateFrom [6, 27, 11, 2, 0] 1646273060 478218448
def cert10035 : SearchTree := .node []
theorem tree10035 : Closed state10035 := by
  apply closeTree state10035 [] cert10035
  · simp
  · decide
def state10047 := stateFrom [7, 27, 11, 2, 0] 1376784916 679544992
def cert10047 : SearchTree := .node []
theorem tree10047 : Closed state10047 := by
  apply closeTree state10047 [] cert10047
  · simp
  · decide
def state10057 := stateFrom [10, 27, 11, 2, 0] 1107427846 163646848
def cert10057 : SearchTree := .node []
theorem tree10057 : Closed state10057 := by
  apply closeTree state10057 [] cert10057
  · simp
  · decide
def state10067 := stateFrom [13, 27, 11, 2, 0] 1107575300 144779392
def cert10067 : SearchTree := .node []
theorem tree10067 : Closed state10067 := by
  apply closeTree state10067 [] cert10067
  · simp
  · decide
def state10072 := stateFrom [14, 27, 11, 2, 0] 1646273060 144005248
def cert10072 : SearchTree := .node []
theorem tree10072 : Closed state10072 := by
  apply closeTree state10072 [] cert10072
  · simp
  · decide
def state10079 := stateFrom [15, 27, 11, 2, 0] 1376784916 145336448
def cert10079 : SearchTree := .node []
theorem tree10079 : Closed state10079 := by
  apply closeTree state10079 [] cert10079
  · simp
  · decide
def state10107 := stateFrom [18, 27, 11, 2, 0] 1107296772 142952576
def cert10107 : SearchTree := .node [(19, .node [(1, .node [(31, .node [])]), (8, .node [(6, .node [])]), (24, .node [(22, .node [])])])]
theorem tree10107 : Closed state10107 := by
  apply closeTree state10107 [] cert10107
  · simp
  · decide
def state10113 := stateFrom [19, 27, 11, 2, 0] 1124074244 143362176
def cert10113 : SearchTree := .node []
theorem tree10113 : Closed state10113 := by
  apply closeTree state10113 [] cert10113
  · simp
  · decide
def state10117 := stateFrom [22, 27, 11, 2, 0] 1646273060 147922048
def cert10117 : SearchTree := .node []
theorem tree10117 : Closed state10117 := by
  apply closeTree state10117 [] cert10117
  · simp
  · decide
def state10122 := stateFrom [23, 27, 11, 2, 0] 1376784916 144779392
def cert10122 : SearchTree := .node []
theorem tree10122 : Closed state10122 := by
  apply closeTree state10122 [] cert10122
  · simp
  · decide
def state10126 := stateFrom [26, 27, 11, 2, 0] 1107427846 226560448
def cert10126 : SearchTree := .node []
theorem tree10126 : Closed state10126 := by
  apply closeTree state10126 [] cert10126
  · simp
  · decide
def state10128 := stateFrom [28, 27, 11, 2, 0] 3255337484 478218448
def cert10128 : SearchTree := .node []
theorem tree10128 : Closed state10128 := by
  apply closeTree state10128 [] cert10128
  · simp
  · decide
def state10130 := stateFrom [29, 27, 11, 2, 0] 1107575300 679544992
def cert10130 : SearchTree := .node []
theorem tree10130 : Closed state10130 := by
  apply closeTree state10130 [] cert10130
  · simp
  · decide
def state10131 := stateFrom [31, 27, 11, 2, 0] 1376784916 2827028648
def cert10131 : SearchTree := .node []
theorem tree10131 : Closed state10131 := by
  apply closeTree state10131 [] cert10131
  · simp
  · decide
def state10132 := stateFrom [27, 11, 2, 0] 1107296772 142674048
def cert10132 : SearchTree := .node [(3, .node [(18, .node [(8, .node [(6, .node [])]), (17, .node [(15, .node [])]), (24, .node [(22, .node [])])])]), (6, .hole 0), (7, .hole 1), (10, .hole 2), (13, .hole 3), (14, .hole 4), (15, .hole 5), (18, .hole 6), (19, .hole 7), (22, .hole 8), (23, .hole 9), (26, .hole 10), (28, .hole 11), (29, .hole 12), (31, .hole 13)]
theorem tree10132 : Closed state10132 := by
  apply closeTree state10132 [state10035, state10047, state10057, state10067, state10072, state10079, state10107, state10113, state10117, state10122, state10126, state10128, state10130, state10131] cert10132
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree10035
    · exact tree10047
    · exact tree10057
    · exact tree10067
    · exact tree10072
    · exact tree10079
    · exact tree10107
    · exact tree10113
    · exact tree10117
    · exact tree10122
    · exact tree10126
    · exact tree10128
    · exact tree10130
    · exact tree10131
  · decide
def state10163 := stateFrom [28, 11, 2, 0] 1174405700 277383184
def cert10163 : SearchTree := .node [(5, .node []), (13, .node []), (17, .node []), (18, .node [])]
theorem tree10163 : Closed state10163 := by
  apply closeTree state10163 [] cert10163
  · simp
  · decide
def state10193 := stateFrom [29, 11, 2, 0] 1241514628 545540128
def cert10193 : SearchTree := .node [(13, .node []), (16, .node []), (22, .node []), (31, .node [])]
theorem tree10193 : Closed state10193 := by
  apply closeTree state10193 [] cert10193
  · simp
  · decide
def state10222 := stateFrom [31, 11, 2, 0] 1644167716 2156926984
def cert10222 : SearchTree := .node [(6, .node []), (13, .node []), (14, .node [])]
theorem tree10222 : Closed state10222 := by
  apply closeTree state10222 [] cert10222
  · simp
  · decide
def state10223 := stateFrom [11, 2, 0] 1107296772 8390656
def cert10223 : SearchTree := .node [(12, .node [(13, .node []), (21, .node [])]), (14, .hole 0), (15, .node [(17, .node []), (22, .node []), (26, .node []), (29, .node [])]), (16, .hole 1), (17, .hole 2), (19, .hole 3), (20, .hole 4), (21, .hole 5), (22, .hole 6), (23, .hole 7), (24, .hole 8), (26, .hole 9), (27, .hole 10), (28, .hole 11), (29, .hole 12), (31, .hole 13)]
theorem tree10223 : Closed state10223 := by
  apply closeTree state10223 [state9599, state9645, state9668, state9736, state9810, state9826, state9852, state9892, state9910, state9992, state10132, state10163, state10193, state10222] cert10223
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree9599
    · exact tree9645
    · exact tree9668
    · exact tree9736
    · exact tree9810
    · exact tree9826
    · exact tree9852
    · exact tree9892
    · exact tree9910
    · exact tree9992
    · exact tree10132
    · exact tree10163
    · exact tree10193
    · exact tree10222
  · decide
def state10294 := stateFrom [16, 12, 2, 0] 1078215684 269553680
def cert10294 : SearchTree := .node [(26, .node [])]
theorem tree10294 : Closed state10294 := by
  apply closeTree state10294 [] cert10294
  · simp
  · decide
def state10320 := stateFrom [18, 12, 2, 0] 1078002692 68440128
def cert10320 : SearchTree := .node [(8, .node []), (14, .node []), (20, .node [(28, .node [])]), (28, .node [])]
theorem tree10320 : Closed state10320 := by
  apply closeTree state10320 [] cert10320
  · simp
  · decide
def state10327 := stateFrom [20, 12, 2, 0] 1078215684 17830144
def cert10327 : SearchTree := .node []
theorem tree10327 : Closed state10327 := by
  apply closeTree state10327 [] cert10327
  · simp
  · decide
def state10375 := stateFrom [9, 24, 12, 2, 0] 1614939172 185602944
def cert10375 : SearchTree := .node []
theorem tree10375 : Closed state10375 := by
  apply closeTree state10375 [] cert10375
  · simp
  · decide
def state10394 := stateFrom [14, 24, 12, 2, 0] 1077937156 18108672
def cert10394 : SearchTree := .node [(15, .node []), (18, .node [])]
theorem tree10394 : Closed state10394 := by
  apply closeTree state10394 [] cert10394
  · simp
  · decide
def state10399 := stateFrom [15, 24, 12, 2, 0] 3233811468 20492544
def cert10399 : SearchTree := .node []
theorem tree10399 : Closed state10399 := by
  apply closeTree state10399 [] cert10399
  · simp
  · decide
def state10400 := stateFrom [18, 24, 12, 2, 0] 1145046084 18174208
def cert10400 : SearchTree := .node []
theorem tree10400 : Closed state10400 := by
  apply closeTree state10400 [] cert10400
  · simp
  · decide
def state10401 := stateFrom [26, 24, 12, 2, 0] 1078215684 84939072
def cert10401 : SearchTree := .node []
theorem tree10401 : Closed state10401 := by
  apply closeTree state10401 [] cert10401
  · simp
  · decide
def state10402 := stateFrom [24, 12, 2, 0] 1077937156 17830144
def cert10402 : SearchTree := .node [(3, .node [(14, .node [(11, .node [(20, .node [])]), (21, .node [(8, .node [])])])]), (8, .node [(26, .node [])]), (9, .hole 0), (14, .hole 1), (15, .hole 2), (18, .hole 3), (26, .hole 4)]
theorem tree10402 : Closed state10402 := by
  apply closeTree state10402 [state10375, state10394, state10399, state10400, state10401] cert10402
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree10375
    · exact tree10394
    · exact tree10399
    · exact tree10400
    · exact tree10401
  · decide
def state10411 := stateFrom [26, 12, 2, 0] 1094714628 68440128
def cert10411 : SearchTree := .node [(16, .node []), (28, .node [])]
theorem tree10411 : Closed state10411 := by
  apply closeTree state10411 [] cert10411
  · simp
  · decide
def state10440 := stateFrom [28, 12, 2, 0] 1145046084 269553680
def cert10440 : SearchTree := .node [(5, .node []), (13, .node []), (18, .node [(20, .node [])]), (20, .node [])]
theorem tree10440 : Closed state10440 := by
  apply closeTree state10440 [] cert10440
  · simp
  · decide
def state10441 := stateFrom [12, 2, 0] 1077937156 1052672
def cert10441 : SearchTree := .node [(13, .node [(3, .node []), (14, .node []), (15, .node []), (28, .node [])]), (15, .node [(14, .node []), (25, .node [])]), (16, .hole 0), (18, .hole 1), (20, .hole 2), (24, .hole 3), (26, .hole 4), (28, .hole 5)]
theorem tree10441 : Closed state10441 := by
  apply closeTree state10441 [state10294, state10320, state10327, state10402, state10411, state10440] cert10441
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree10294
    · exact tree10320
    · exact tree10327
    · exact tree10402
    · exact tree10411
    · exact tree10440
  · decide
def state10553 := stateFrom [21, 23, 29, 20, 18, 13, 2, 0] 1115752964 2910647786
def cert10553 : SearchTree := .node []
theorem tree10553 : Closed state10553 := by
  apply closeTree state10553 [] cert10553
  · simp
  · decide
def state10554 := stateFrom [23, 29, 20, 18, 13, 2, 0] 1115752964 2893313256
def cert10554 : SearchTree := .node [(7, .node [(12, .node [(5, .node [])]), (21, .node [(28, .node [])])]), (12, .node []), (14, .node [(21, .node [])]), (21, .hole 0)]
theorem tree10554 : Closed state10554 := by
  apply closeTree state10554 [state10553] cert10554
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree10553
  · decide
def state10569 := stateFrom [28, 30, 29, 20, 18, 13, 2, 0] 1115752964 3179214330
def cert10569 : SearchTree := .node []
theorem tree10569 : Closed state10569 := by
  apply closeTree state10569 [] cert10569
  · simp
  · decide
end E34C.Sorted16x2

namespace E34C.Sorted16x2
set_option maxRecDepth 10000
def state10570 := stateFrom [30, 29, 20, 18, 13, 2, 0] 1115752964 3095196856
def cert10570 : SearchTree := .node [(7, .node [(21, .node [])]), (14, .node [(21, .node [(12, .node [])]), (28, .node [(5, .node [])])]), (21, .node []), (28, .hole 0)]
theorem tree10570 : Closed state10570 := by
  apply closeTree state10570 [state10569] cert10570
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree10569
  · decide
def state10571 := stateFrom [29, 20, 18, 13, 2, 0] 1115752964 674525344
def cert10571 : SearchTree := .node [(23, .hole 0), (30, .hole 1)]
theorem tree10571 : Closed state10571 := by
  apply closeTree state10571 [state10554, state10570] cert10571
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree10554
    · exact tree10570
  · decide
def state10572 := stateFrom [20, 18, 13, 2, 0] 1115752964 137654400
def cert10572 : SearchTree := .node [(22, .node []), (29, .hole 0)]
theorem tree10572 : Closed state10572 := by
  apply closeTree state10572 [state10571] cert10572
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree10571
  · decide
def state10577 := stateFrom [18, 13, 2, 0] 1082198020 136601728
def cert10577 : SearchTree := .node [(9, .node []), (15, .node []), (20, .hole 0), (22, .node []), (29, .node [])]
theorem tree10577 : Closed state10577 := by
  apply closeTree state10577 [state10572] cert10577
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree10572
  · decide
def state10615 := stateFrom [19, 13, 2, 0] 1082263556 69771328
def cert10615 : SearchTree := .node [(8, .node []), (15, .node []), (21, .node []), (28, .node [])]
theorem tree10615 : Closed state10615 := by
  apply closeTree state10615 [] cert10615
  · simp
  · decide
def state10646 := stateFrom [20, 13, 2, 0] 1082411012 36712960
def cert10646 : SearchTree := .node [(6, .node [(22, .node [])]), (15, .node [(31, .node [])]), (22, .node []), (31, .node [])]
theorem tree10646 : Closed state10646 := by
  apply closeTree state10646 [] cert10646
  · simp
  · decide
def state10677 := stateFrom [21, 13, 2, 0] 1082689540 18882816
def cert10677 : SearchTree := .node [(1, .node []), (6, .node []), (28, .node [])]
theorem tree10677 : Closed state10677 := by
  apply closeTree state10677 [] cert10677
  · simp
  · decide
def state10729 := stateFrom [14, 24, 13, 2, 0] 3233811468 20214016
def cert10729 : SearchTree := .node [(15, .node [])]
theorem tree10729 : Closed state10729 := by
  apply closeTree state10729 [] cert10729
  · simp
  · decide
def state10742 := stateFrom [26, 24, 13, 2, 0] 1086884868 85991744
def cert10742 : SearchTree := .node []
theorem tree10742 : Closed state10742 := by
  apply closeTree state10742 [] cert10742
  · simp
  · decide
def state10745 := stateFrom [24, 13, 2, 0] 1086327812 18882816
def cert10745 : SearchTree := .node [(1, .node []), (3, .node [(15, .node [(10, .node [(21, .node [])]), (20, .node [(8, .node [])])])]), (14, .hole 0), (15, .node []), (26, .hole 1)]
theorem tree10745 : Closed state10745 := by
  apply closeTree state10745 [state10729, state10742] cert10745
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree10729
    · exact tree10742
  · decide
def state10815 := stateFrom [19, 25, 13, 2, 0] 1149241412 37401088
def cert10815 : SearchTree := .node []
theorem tree10815 : Closed state10815 := by
  apply closeTree state10815 [] cert10815
  · simp
  · decide
def state10819 := stateFrom [22, 25, 13, 2, 0] 3229616140 40908288
def cert10819 : SearchTree := .node []
theorem tree10819 : Closed state10819 := by
  apply closeTree state10819 [] cert10819
  · simp
  · decide
def state10824 := stateFrom [27, 25, 13, 2, 0] 1082411012 170930816
def cert10824 : SearchTree := .node []
theorem tree10824 : Closed state10824 := by
  apply closeTree state10824 [] cert10824
  · simp
  · decide
def state10825 := stateFrom [28, 25, 13, 2, 0] 1619134500 372257360
def cert10825 : SearchTree := .node []
theorem tree10825 : Closed state10825 := by
  apply closeTree state10825 [] cert10825
  · simp
  · decide
def state10827 := stateFrom [29, 25, 13, 2, 0] 1350633492 707801760
def cert10827 : SearchTree := .node []
theorem tree10827 : Closed state10827 := by
  apply closeTree state10827 [] cert10827
  · simp
  · decide
def state10829 := stateFrom [25, 13, 2, 0] 1082132484 36712960
def cert10829 : SearchTree := .node [(3, .node []), (6, .node []), (8, .node []), (9, .node []), (14, .node [(15, .node [])]), (15, .node []), (18, .node []), (19, .hole 0), (22, .hole 1), (27, .hole 2), (28, .hole 3), (29, .hole 4)]
theorem tree10829 : Closed state10829 := by
  apply closeTree state10829 [state10815, state10819, state10824, state10825, state10827] cert10829
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree10815
    · exact tree10819
    · exact tree10824
    · exact tree10825
    · exact tree10827
  · decide
def state10855 := stateFrom [26, 13, 2, 0] 1098909956 69771328
def cert10855 : SearchTree := .node [(5, .node []), (17, .node []), (22, .node []), (28, .node [])]
theorem tree10855 : Closed state10855 := by
  apply closeTree state10855 [] cert10855
  · simp
  · decide
def state10883 := stateFrom [27, 13, 2, 0] 1115687428 136601728
def cert10883 : SearchTree := .node [(15, .node []), (16, .node []), (22, .node []), (29, .node [])]
theorem tree10883 : Closed state10883 := by
  apply closeTree state10883 [] cert10883
  · simp
  · decide
def state10913 := stateFrom [28, 13, 2, 0] 1149241412 270671888
def cert10913 : SearchTree := .node [(7, .node []), (12, .node []), (19, .node []), (22, .node []), (29, .node [])]
theorem tree10913 : Closed state10913 := by
  apply closeTree state10913 [] cert10913
  · simp
  · decide
def state10979 := stateFrom [23, 20, 18, 29, 13, 2, 0] 1249905284 2759160936
def cert10979 : SearchTree := .node [(12, .node []), (14, .node [(28, .node [])]), (21, .node []), (28, .node [])]
theorem tree10979 : Closed state10979 := by
  apply closeTree state10979 [] cert10979
  · simp
  · decide
def state10986 := stateFrom [30, 20, 18, 29, 13, 2, 0] 1249905284 2961044536
def cert10986 : SearchTree := .node [(5, .node []), (21, .node []), (28, .node [])]
theorem tree10986 : Closed state10986 := by
  apply closeTree state10986 [] cert10986
  · simp
  · decide
def state10987 := stateFrom [20, 18, 29, 13, 2, 0] 1249905284 540373024
def cert10987 : SearchTree := .node [(7, .node [(5, .node []), (12, .node []), (14, .node [(28, .node [])]), (28, .node [])]), (23, .hole 0), (30, .hole 1)]
theorem tree10987 : Closed state10987 := by
  apply closeTree state10987 [state10979, state10986] cert10987
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree10979
    · exact tree10986
  · decide
def state10991 := stateFrom [18, 29, 13, 2, 0] 1216350340 539320352
def cert10991 : SearchTree := .node [(20, .hole 0)]
theorem tree10991 : Closed state10991 := by
  apply closeTree state10991 [state10987] cert10991
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree10987
  · decide
def state11024 := stateFrom [22, 20, 29, 13, 2, 0] 1249905284 544568352
def cert11024 : SearchTree := .node [(7, .node [(14, .node []), (16, .node [])]), (23, .node [(14, .node []), (16, .node [])]), (30, .node [(28, .node [])])]
theorem tree11024 : Closed state11024 := by
  apply closeTree state11024 [] cert11024
  · simp
  · decide
def state11026 := stateFrom [20, 29, 13, 2, 0] 1249905284 540373024
def cert11026 : SearchTree := .node [(22, .hole 0)]
theorem tree11026 : Closed state11026 := by
  apply closeTree state11026 [state11024] cert11026
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree11024
  · decide
def state11040 := stateFrom [31, 29, 13, 2, 0] 1216628868 2686525480
def cert11040 : SearchTree := .node []
theorem tree11040 : Closed state11040 := by
  apply closeTree state11040 [] cert11040
  · simp
  · decide
def state11041 := stateFrom [29, 13, 2, 0] 1216350340 539041824
def cert11041 : SearchTree := .node [(6, .node [(15, .node []), (31, .node [])]), (15, .node [(22, .node [])]), (18, .hole 0), (20, .hole 1), (22, .node [(31, .node [])]), (28, .node []), (31, .hole 2)]
theorem tree11041 : Closed state11041 := by
  apply closeTree state11041 [state10991, state11026, state11040] cert11041
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree10991
    · exact tree11026
    · exact tree11040
  · decide
def state11065 := stateFrom [31, 13, 2, 0] 1619003428 2149867528
def cert11065 : SearchTree := .node [(8, .node []), (15, .node []), (20, .node []), (22, .node [])]
theorem tree11065 : Closed state11065 := by
  apply closeTree state11065 [] cert11065
  · simp
  · decide
def state11066 := stateFrom [13, 2, 0] 1082132484 2105344
def cert11066 : SearchTree := .node [(14, .node [(15, .node [])]), (16, .node [(27, .node [])]), (17, .node [(6, .node []), (26, .node [])]), (18, .hole 0), (19, .hole 1), (20, .hole 2), (21, .hole 3), (24, .hole 4), (25, .hole 5), (26, .hole 6), (27, .hole 7), (28, .hole 8), (29, .hole 9), (31, .hole 10)]
theorem tree11066 : Closed state11066 := by
  apply closeTree state11066 [state10577, state10615, state10646, state10677, state10745, state10829, state10855, state10883, state10913, state11041, state11065] cert11066
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree10577
    · exact tree10615
    · exact tree10646
    · exact tree10677
    · exact tree10745
    · exact tree10829
    · exact tree10855
    · exact tree10883
    · exact tree10913
    · exact tree11041
    · exact tree11065
  · decide
def state11114 := stateFrom [27, 15, 14, 2, 0] 1076899844 168608386
def cert11114 : SearchTree := .node []
theorem tree11114 : Closed state11114 := by
  apply closeTree state11114 [] cert11114
  · simp
  · decide
def state11115 := stateFrom [31, 15, 14, 2, 0] 1077096452 2685190186
def cert11115 : SearchTree := .node []
theorem tree11115 : Closed state11115 := by
  apply closeTree state11115 [] cert11115
  · simp
  · decide
end E34C.Sorted16x2
