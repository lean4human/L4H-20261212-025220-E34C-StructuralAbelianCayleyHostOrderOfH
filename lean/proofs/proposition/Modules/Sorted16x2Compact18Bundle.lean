import Sorted16x2Compact16Bundle

namespace E34C.Sorted16x2
set_option maxRecDepth 10000
def state11116 := stateFrom [15, 14, 2, 0] 1076899844 835586
def cert11116 : SearchTree := .node [(3, .node [(5, .node [(10, .node []), (11, .node [])])]), (5, .node []), (16, .node []), (17, .node []), (26, .node []), (27, .hole 0), (31, .hole 1)]
theorem tree11116 : Closed state11116 := by
  apply closeTree state11116 [state11114, state11115] cert11116
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree11114
    · exact tree11115
  · decide
def state11206 := stateFrom [26, 22, 14, 2, 0] 1343229972 88360256
def cert11206 : SearchTree := .node []
theorem tree11206 : Closed state11206 := by
  apply closeTree state11206 [] cert11206
  · simp
  · decide
def state11207 := stateFrom [22, 14, 2, 0] 1074794500 21251328
def cert11207 : SearchTree := .node [(3, .node []), (7, .node []), (10, .node [(16, .node []), (26, .node [])]), (16, .node [(18, .node [])]), (18, .node []), (26, .hole 0)]
theorem tree11207 : Closed state11207 := by
  apply closeTree state11207 [state11206] cert11207
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree11206
  · decide
def state11216 := stateFrom [14, 2, 0] 1074794500 278528
def cert11216 : SearchTree := .node [(15, .hole 0), (18, .node [(1, .node []), (3, .node []), (6, .node [])]), (22, .hole 1), (28, .node [(16, .node [])])]
theorem tree11216 : Closed state11216 := by
  apply closeTree state11216 [state11116, state11207] cert11216
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree11116
    · exact tree11207
  · decide
def state11279 := stateFrom [7, 18, 15, 2, 0] 1092690180 671924384
def cert11279 : SearchTree := .node [(31, .node [(8, .node [(6, .node [])]), (21, .node [(19, .node [])]), (24, .node [(22, .node [])])])]
theorem tree11279 : Closed state11279 := by
  apply closeTree state11279 [] cert11279
  · simp
  · decide
def state11302 := stateFrom [18, 15, 2, 0] 1075912708 537706528
def cert11302 : SearchTree := .node [(3, .node []), (7, .hole 0), (17, .node []), (19, .node []), (20, .node []), (31, .node [])]
theorem tree11302 : Closed state11302 := by
  apply closeTree state11302 [state11279] cert11302
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree11279
  · decide
def state11363 := stateFrom [19, 15, 2, 0] 1075978244 268992528
def cert11363 : SearchTree := .node [(1, .node []), (3, .node []), (6, .node []), (16, .node []), (18, .node []), (26, .node [])]
theorem tree11363 : Closed state11363 := by
  apply closeTree state11363 [] cert11363
  · simp
  · decide
def state11419 := stateFrom [22, 15, 2, 0] 1076899844 38307328
def cert11419 : SearchTree := .node [(3, .node [(24, .node [(21, .node [])])]), (24, .node []), (26, .node [])]
theorem tree11419 : Closed state11419 := by
  apply closeTree state11419 [] cert11419
  · simp
  · decide
def state11481 := stateFrom [10, 23, 15, 2, 0] 1612718116 29920512
def cert11481 : SearchTree := .node [(26, .node [(5, .node [(3, .node [])]), (16, .node [(14, .node [])]), (29, .node [(27, .node [])])])]
theorem tree11481 : Closed state11481 := by
  apply closeTree state11481 [] cert11481
  · simp
  · decide
def state11518 := stateFrom [19, 23, 15, 2, 0] 1344282644 25856256
def cert11518 : SearchTree := .node []
theorem tree11518 : Closed state11518 := by
  apply closeTree state11518 [] cert11518
  · simp
  · decide
def state11521 := stateFrom [22, 23, 15, 2, 0] 1109402118 30973184
def cert11521 : SearchTree := .node []
theorem tree11521 : Closed state11521 := by
  apply closeTree state11521 [] cert11521
  · simp
  · decide
def state11525 := stateFrom [25, 23, 15, 2, 0] 1080042500 59280128
def cert11525 : SearchTree := .node []
theorem tree11525 : Closed state11525 := by
  apply closeTree state11525 [] cert11525
  · simp
  · decide
def state11527 := stateFrom [26, 23, 15, 2, 0] 1612718116 92834112
def cert11527 : SearchTree := .node []
theorem tree11527 : Closed state11527 := by
  apply closeTree state11527 [] cert11527
  · simp
  · decide
def state11530 := stateFrom [23, 15, 2, 0] 1075847172 25725184
def cert11530 : SearchTree := .node [(3, .node [(25, .node [(20, .node [])])]), (6, .node []), (10, .hole 0), (14, .node []), (17, .node [(19, .node [])]), (18, .node []), (19, .hole 1), (22, .hole 2), (25, .hole 3), (26, .hole 4)]
theorem tree11530 : Closed state11530 := by
  apply closeTree state11530 [state11481, state11518, state11521, state11525, state11527] cert11530
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree11481
    · exact tree11518
    · exact tree11521
    · exact tree11525
    · exact tree11527
  · decide
def state11570 := stateFrom [26, 24, 15, 2, 0] 1080042500 92834112
def cert11570 : SearchTree := .node []
theorem tree11570 : Closed state11570 := by
  apply closeTree state11570 [] cert11570
  · simp
  · decide
def state11573 := stateFrom [24, 15, 2, 0] 1080042500 25725184
def cert11573 : SearchTree := .node [(5, .node [(25, .node [(1, .node [(11, .node [])]), (10, .node [(11, .node [])])])]), (14, .node []), (25, .node []), (26, .hole 0)]
theorem tree11573 : Closed state11573 := by
  apply closeTree state11573 [state11570] cert11573
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree11570
  · decide
def state11617 := stateFrom [25, 15, 2, 0] 1084237828 38307328
def cert11617 : SearchTree := .node [(12, .node [(14, .node [])]), (14, .node []), (17, .node []), (24, .node []), (27, .node [])]
theorem tree11617 : Closed state11617 := by
  apply closeTree state11617 [] cert11617
  · simp
  · decide
def state11645 := stateFrom [27, 15, 2, 0] 1109402116 135827584
def cert11645 : SearchTree := .node [(6, .node []), (14, .node []), (29, .node [])]
theorem tree11645 : Closed state11645 := by
  apply closeTree state11645 [] cert11645
  · simp
  · decide
def state11681 := stateFrom [28, 15, 2, 0] 1142956100 268992528
def cert11681 : SearchTree := .node [(9, .node [(17, .node [])]), (17, .node [])]
theorem tree11681 : Closed state11681 := by
  apply closeTree state11681 [] cert11681
  · simp
  · decide
def state11704 := stateFrom [29, 15, 2, 0] 1210065028 537706528
def cert11704 : SearchTree := .node [(8, .node []), (20, .node []), (22, .node []), (31, .node [])]
theorem tree11704 : Closed state11704 := by
  apply closeTree state11704 [] cert11704
  · simp
  · decide
def state11755 := stateFrom [31, 15, 2, 0] 1612718116 2148106248
def cert11755 : SearchTree := .node [(1, .node []), (10, .node []), (14, .node []), (17, .node []), (18, .node []), (26, .node [])]
theorem tree11755 : Closed state11755 := by
  apply closeTree state11755 [] cert11755
  · simp
  · decide
def state11756 := stateFrom [15, 2, 0] 1075847172 557056
def cert11756 : SearchTree := .node [(16, .node [(1, .node []), (17, .node []), (29, .node [])]), (18, .hole 0), (19, .hole 1), (20, .node [(1, .node []), (29, .node [])]), (22, .hole 2), (23, .hole 3), (24, .hole 4), (25, .hole 5), (27, .hole 6), (28, .hole 7), (29, .hole 8), (31, .hole 9)]
theorem tree11756 : Closed state11756 := by
  apply closeTree state11756 [state11302, state11363, state11419, state11530, state11573, state11617, state11645, state11681, state11704, state11755] cert11756
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree11302
    · exact tree11363
    · exact tree11419
    · exact tree11530
    · exact tree11573
    · exact tree11617
    · exact tree11645
    · exact tree11681
    · exact tree11704
    · exact tree11755
  · decide
def state11818 := stateFrom [24, 16, 2, 0] 1078215684 16843008
def cert11818 : SearchTree := .node [(6, .node [(26, .node [])]), (26, .node [])]
theorem tree11818 : Closed state11818 := by
  apply closeTree state11818 [] cert11818
  · simp
  · decide
def state11828 := stateFrom [26, 16, 2, 0] 1090797828 71369792
def cert11828 : SearchTree := .node [(12, .node []), (28, .node [])]
theorem tree11828 : Closed state11828 := by
  apply closeTree state11828 [] cert11828
  · simp
  · decide
end E34C.Sorted16x2

namespace E34C.Sorted16x2
set_option maxRecDepth 10000
def state11839 := stateFrom [28, 16, 2, 0] 1141129284 269553680
def cert11839 : SearchTree := .node [(10, .node []), (22, .node [])]
theorem tree11839 : Closed state11839 := by
  apply closeTree state11839 [] cert11839
  · simp
  · decide
def state11840 := stateFrom [16, 2, 0] 1074020356 65536
def cert11840 : SearchTree := .node [(20, .node [(1, .node []), (3, .node []), (5, .node []), (6, .node []), (13, .node []), (22, .node [])]), (22, .node []), (24, .hole 0), (26, .hole 1), (28, .hole 2)]
theorem tree11840 : Closed state11840 := by
  apply closeTree state11840 [state11818, state11828, state11839] cert11840
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree11818
    · exact tree11828
    · exact tree11839
  · decide
def state11889 := stateFrom [28, 18, 2, 0] 1140916292 272909328
def cert11889 : SearchTree := .node [(12, .node [(20, .node [])]), (20, .node [])]
theorem tree11889 : Closed state11889 := by
  apply closeTree state11889 [] cert11889
  · simp
  · decide
def state11890 := stateFrom [18, 2, 0] 1073807364 278528
def cert11890 : SearchTree := .node [(22, .node [(5, .node []), (6, .node []), (24, .node [])]), (24, .node [(8, .node []), (14, .node []), (20, .node [])]), (28, .hole 0)]
theorem tree11890 : Closed state11890 := by
  apply closeTree state11890 [state11889] cert11890
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree11889
  · decide
def state11931 := stateFrom [28, 20, 2, 0] 1141129284 286265616
def cert11931 : SearchTree := .node [(22, .node [])]
theorem tree11931 : Closed state11931 := by
  apply closeTree state11931 [] cert11931
  · simp
  · decide
def state11932 := stateFrom [20, 2, 0] 1074020356 1052672
def cert11932 : SearchTree := .node [(24, .node [(6, .node [])]), (26, .node [(12, .node [(28, .node [])]), (22, .node []), (28, .node [])]), (28, .hole 0)]
theorem tree11932 : Closed state11932 := by
  apply closeTree state11932 [state11931] cert11932
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree11931
  · decide
def state11958 := stateFrom [28, 2, 0] 1140850756 268435472
def cert11958 : SearchTree := .node []
theorem tree11958 : Closed state11958 := by
  apply closeTree state11958 [] cert11958
  · simp
  · decide
def state11959 := stateFrom [2, 0] 1073741828 0
def cert11959 : SearchTree := .node [(1, .hole 0), (3, .hole 1), (4, .hole 2), (5, .hole 3), (6, .hole 4), (7, .hole 5), (8, .hole 6), (9, .hole 7), (10, .hole 8), (11, .hole 9), (12, .hole 10), (13, .hole 11), (14, .hole 12), (15, .hole 13), (16, .hole 14), (18, .hole 15), (20, .hole 16), (22, .node [(26, .node [(6, .node [])])]), (24, .node [(28, .node [(11, .node []), (18, .node [])])]), (26, .node []), (28, .hole 17)]
theorem tree11959 : Closed state11959 := by
  apply closeTree state11959 [state3019, state4748, state5898, state6849, state7539, state8299, state8604, state9309, state9544, state10223, state10441, state11066, state11216, state11756, state11840, state11890, state11932, state11958] cert11959
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3019
    · exact tree4748
    · exact tree5898
    · exact tree6849
    · exact tree7539
    · exact tree8299
    · exact tree8604
    · exact tree9309
    · exact tree9544
    · exact tree10223
    · exact tree10441
    · exact tree11066
    · exact tree11216
    · exact tree11756
    · exact tree11840
    · exact tree11890
    · exact tree11932
    · exact tree11958
  · decide
def state12031 := stateFrom [8, 1, 4, 0] 805306416 50332418
def cert12031 : SearchTree := .node [(2, .node []), (12, .node []), (13, .node []), (14, .node [])]
theorem tree12031 : Closed state12031 := by
  apply closeTree state12031 [] cert12031
  · simp
  · decide
def state12076 := stateFrom [21, 9, 1, 4, 0] 806359088 52568834
def cert12076 : SearchTree := .node []
theorem tree12076 : Closed state12076 := by
  apply closeTree state12076 [] cert12076
  · simp
  · decide
def state12077 := stateFrom [9, 1, 4, 0] 805306416 50332418
def cert12077 : SearchTree := .node [(2, .node [(6, .node [(27, .node [(24, .node [])])])]), (6, .node []), (12, .node []), (13, .node []), (20, .node []), (21, .hole 0)]
theorem tree12077 : Closed state12077 := by
  apply closeTree state12077 [state12076] cert12077
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree12076
  · decide
def state12115 := stateFrom [10, 1, 4, 0] 872415344 12585986
def cert12115 : SearchTree := .node [(7, .node []), (14, .node []), (15, .node []), (16, .node []), (27, .node [])]
theorem tree12115 : Closed state12115 := by
  apply closeTree state12115 [] cert12115
  · simp
  · decide
def state12121 := stateFrom [12, 1, 4, 0] 822083888 3158018
def cert12121 : SearchTree := .node [(16, .node []), (17, .node [])]
theorem tree12121 : Closed state12121 := by
  apply closeTree state12121 [] cert12121
  · simp
  · decide
def state12128 := stateFrom [13, 1, 4, 0] 838861360 3158018
def cert12128 : SearchTree := .node [(16, .node []), (17, .node [])]
theorem tree12128 : Closed state12128 := by
  apply closeTree state12128 [] cert12128
  · simp
  · decide
def state12158 := stateFrom [14, 1, 4, 0] 809501744 835586
def cert12158 : SearchTree := .node [(11, .node []), (23, .node []), (24, .node [])]
theorem tree12158 : Closed state12158 := by
  apply closeTree state12158 [] cert12158
  · simp
  · decide
def state12178 := stateFrom [16, 1, 4, 0] 806359088 196610
def cert12178 : SearchTree := .node [(13, .node [(21, .node [])]), (21, .node [])]
theorem tree12178 : Closed state12178 := by
  apply closeTree state12178 [] cert12178
  · simp
  · decide
def state12196 := stateFrom [17, 1, 4, 0] 807411760 196610
def cert12196 : SearchTree := .node [(12, .node []), (20, .node [(24, .node [])]), (24, .node [])]
theorem tree12196 : Closed state12196 := by
  apply closeTree state12196 [] cert12196
  · simp
  · decide
def state12221 := stateFrom [20, 1, 4, 0] 805371952 3158018
def cert12221 : SearchTree := .node [(17, .node [(24, .node []), (25, .node [])]), (24, .node []), (25, .node [])]
theorem tree12221 : Closed state12221 := by
  apply closeTree state12221 [] cert12221
  · simp
  · decide
def state12235 := stateFrom [21, 1, 4, 0] 805437488 3158018
def cert12235 : SearchTree := .node [(10, .node []), (16, .node []), (24, .node []), (25, .node [])]
theorem tree12235 : Closed state12235 := by
  apply closeTree state12235 [] cert12235
  · simp
  · decide
def state12248 := stateFrom [25, 1, 4, 0] 807411760 50332418
def cert12248 : SearchTree := .node [(12, .node []), (20, .node [])]
theorem tree12248 : Closed state12248 := by
  apply closeTree state12248 [] cert12248
  · simp
  · decide
def state12249 := stateFrom [1, 4, 0] 805306416 2
def cert12249 : SearchTree := .node [(6, .node [(3, .node [(31, .node [])]), (10, .node []), (11, .node []), (31, .node [])]), (8, .hole 0), (9, .hole 1), (10, .hole 2), (12, .hole 3), (13, .hole 4), (14, .hole 5), (16, .hole 6), (17, .hole 7), (20, .hole 8), (21, .hole 9), (24, .node [(21, .node [])]), (25, .hole 10)]
theorem tree12249 : Closed state12249 := by
  apply closeTree state12249 [state12031, state12077, state12115, state12121, state12128, state12158, state12178, state12196, state12221, state12235, state12248] cert12249
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree12031
    · exact tree12077
    · exact tree12115
    · exact tree12121
    · exact tree12128
    · exact tree12158
    · exact tree12178
    · exact tree12196
    · exact tree12221
    · exact tree12235
    · exact tree12248
  · decide
def state12363 := stateFrom [10, 8, 5, 4, 0] 1476395158 624952672
def cert12363 : SearchTree := .node []
theorem tree12363 : Closed state12363 := by
  apply closeTree state12363 [] cert12363
  · simp
  · decide
def state12365 := stateFrom [12, 8, 5, 4, 0] 301990418 554701088
def cert12365 : SearchTree := .node []
theorem tree12365 : Closed state12365 := by
  apply closeTree state12365 [] cert12365
  · simp
  · decide
def state12369 := stateFrom [14, 8, 5, 4, 0] 343935058 558122272
def cert12369 : SearchTree := .node []
theorem tree12369 : Closed state12369 := by
  apply closeTree state12369 [] cert12369
  · simp
  · decide
def state12370 := stateFrom [17, 8, 5, 4, 0] 303043090 555884832
def cert12370 : SearchTree := .node []
theorem tree12370 : Closed state12370 := by
  apply closeTree state12370 [] cert12370
  · simp
  · decide
def state12371 := stateFrom [24, 8, 5, 4, 0] 270606354 554701088
def cert12371 : SearchTree := .node []
theorem tree12371 : Closed state12371 := by
  apply closeTree state12371 [] cert12371
  · simp
  · decide
def state12372 := stateFrom [25, 8, 5, 4, 0] 269619218 589308704
def cert12372 : SearchTree := .node []
theorem tree12372 : Closed state12372 := by
  apply closeTree state12372 [] cert12372
  · simp
  · decide
def state12373 := stateFrom [8, 5, 4, 0] 268435474 553648416
def cert12373 : SearchTree := .node [(2, .node [(9, .node [])]), (9, .node [(10, .node [(28, .node [(29, .node [])])]), (24, .node []), (25, .node [])]), (10, .hole 0), (12, .hole 1), (14, .hole 2), (17, .hole 3), (24, .hole 4), (25, .hole 5)]
theorem tree12373 : Closed state12373 := by
  apply closeTree state12373 [state12363, state12365, state12369, state12370, state12371, state12372] cert12373
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree12363
    · exact tree12365
    · exact tree12369
    · exact tree12370
    · exact tree12371
    · exact tree12372
  · decide
end E34C.Sorted16x2
