import Sorted33Compact30Bundle

namespace E34C.Sorted33
set_option maxRecDepth 10000
def state19538 := stateFrom [20, 6, 3, 0] 1073938440 135815232
def cert19538 : SearchTree := .node [(2, .node []), (4, .hole 0), (5, .hole 1), (9, .hole 2), (13, .node []), (18, .node []), (22, .node [(23, .node [(16, .node [(15, .node [])]), (32, .node [])])]), (23, .hole 3), (24, .hole 4), (29, .hole 5), (31, .hole 6)]
theorem tree19538 : Closed state19538 := by
  apply closeTree state19538 [state19429, state19461, state19484, state19531, state19533, state19535, state19536] cert19538
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree19429
    · exact tree19461
    · exact tree19484
    · exact tree19531
    · exact tree19533
    · exact tree19535
    · exact tree19536
  · decide
def state19564 := stateFrom [6, 3, 0] 1073741832 134217792
def cert19564 : SearchTree := .node [(7, .hole 0), (8, .hole 1), (10, .hole 2), (11, .hole 3), (12, .hole 4), (14, .hole 5), (15, .node [(18, .node []), (27, .node [])]), (17, .hole 6), (20, .hole 7), (24, .node [(27, .node [])]), (27, .node [])]
theorem tree19564 : Closed state19564 := by
  apply closeTree state19564 [state18856, state18959, state19113, state19202, state19265, state19335, state19395, state19538] cert19564
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree18856
    · exact tree18959
    · exact tree19113
    · exact tree19202
    · exact tree19265
    · exact tree19335
    · exact tree19395
    · exact tree19538
  · decide
def state19618 := stateFrom [12, 8, 7, 3, 0] 1879048248 4414509954
def cert19618 : SearchTree := .node []
theorem tree19618 : Closed state19618 := by
  apply closeTree state19618 [] cert19618
  · simp
  · decide
def state19622 := stateFrom [13, 8, 7, 3, 0] 2013266040 4405077378
def cert19622 : SearchTree := .node []
theorem tree19622 : Closed state19622 := by
  apply closeTree state19622 [] cert19622
  · simp
  · decide
def state19632 := stateFrom [8, 7, 3, 0] 1879048248 4395630978
def cert19632 : SearchTree := .node [(2, .node []), (10, .node [(12, .node [(28, .node []), (29, .node [(27, .node [])]), (30, .node [])])]), (11, .node []), (12, .hole 0), (13, .hole 1)]
theorem tree19632 : Closed state19632 := by
  apply closeTree state19632 [state19618, state19622] cert19632
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree19618
    · exact tree19622
  · decide
def state19690 := stateFrom [9, 7, 3, 0] 1744830552 2231370372
def cert19690 : SearchTree := .node [(1, .node []), (8, .node []), (10, .node [(13, .node [(29, .node [])])]), (12, .node []), (13, .node []), (15, .node [])]
theorem tree19690 : Closed state19690 := by
  apply closeTree state19690 [] cert19690
  · simp
  · decide
def state19768 := stateFrom [13, 7, 3, 0] 1619002392 202383552
def cert19768 : SearchTree := .node [(9, .node []), (11, .node []), (16, .node []), (17, .node [])]
theorem tree19768 : Closed state19768 := by
  apply closeTree state19768 [] cert19768
  · simp
  · decide
def state19814 := stateFrom [18, 14, 7, 3, 0] 1614809112 67944576
def cert19814 : SearchTree := .node []
theorem tree19814 : Closed state19814 := by
  apply closeTree state19814 [] cert19814
  · simp
  · decide
def state19818 := stateFrom [27, 14, 7, 3, 0] 1615865880 218645184
def cert19818 : SearchTree := .node []
theorem tree19818 : Closed state19818 := by
  apply closeTree state19818 [] cert19818
  · simp
  · decide
def state19820 := stateFrom [14, 7, 3, 0] 1614809112 67649664
def cert19820 : SearchTree := .node [(10, .node [(18, .node [(8, .node [(19, .node [])]), (30, .node [(5, .node []), (19, .node [])])])]), (17, .node []), (18, .hole 0), (27, .hole 1)]
theorem tree19820 : Closed state19820 := by
  apply closeTree state19820 [state19814, state19818] cert19820
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree19814
    · exact tree19818
  · decide
def state19845 := stateFrom [15, 7, 3, 0] 1612714008 100958592
def cert19845 : SearchTree := .node [(11, .node []), (18, .node []), (19, .node []), (27, .node [])]
theorem tree19845 : Closed state19845 := by
  apply closeTree state19845 [] cert19845
  · simp
  · decide
def state19869 := stateFrom [16, 7, 3, 0] 1611669528 84083328
def cert19869 : SearchTree := .node [(10, .node []), (19, .node []), (27, .node []), (28, .node [])]
theorem tree19869 : Closed state19869 := by
  apply closeTree state19869 [] cert19869
  · simp
  · decide
def state19890 := stateFrom [17, 7, 3, 0] 1611153432 75695232
def cert19890 : SearchTree := .node [(13, .node []), (21, .node [])]
theorem tree19890 : Closed state19890 := by
  apply closeTree state19890 [] cert19890
  · simp
  · decide
def state19914 := stateFrom [19, 7, 3, 0] 1610809368 69750912
def cert19914 : SearchTree := .node [(13, .node []), (22, .node []), (23, .node [])]
theorem tree19914 : Closed state19914 := by
  apply closeTree state19914 [] cert19914
  · simp
  · decide
def state19958 := stateFrom [24, 20, 7, 3, 0] 1610809368 87044736
def cert19958 : SearchTree := .node []
theorem tree19958 : Closed state19958 := by
  apply closeTree state19958 [] cert19958
  · simp
  · decide
def state19962 := stateFrom [20, 7, 3, 0] 1610809368 68165760
def cert19962 : SearchTree := .node [(11, .node []), (12, .node []), (15, .node []), (23, .node [(24, .node [(29, .node [(12, .node []), (13, .node [])])])]), (24, .hole 0)]
theorem tree19962 : Closed state19962 := by
  apply closeTree state19962 [state19958] cert19962
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree19958
  · decide
def state19995 := stateFrom [21, 7, 3, 0] 1610907672 69750912
def cert19995 : SearchTree := .node [(10, .node []), (11, .node []), (17, .node []), (22, .node [(25, .node [])]), (25, .node [])]
theorem tree19995 : Closed state19995 := by
  apply closeTree state19995 [] cert19995
  · simp
  · decide
def state20017 := stateFrom [22, 7, 3, 0] 1611153432 71600256
def cert20017 : SearchTree := .node [(21, .node []), (26, .node [])]
theorem tree20017 : Closed state20017 := by
  apply closeTree state20017 [] cert20017
  · simp
  · decide
def state20051 := stateFrom [23, 7, 3, 0] 1611669528 75695232
def cert20051 : SearchTree := .node [(10, .node []), (15, .node []), (19, .node []), (26, .node []), (27, .node [])]
theorem tree20051 : Closed state20051 := by
  apply closeTree state20051 [] cert20051
  · simp
  · decide
def state20068 := stateFrom [24, 7, 3, 0] 1612714008 84083328
def cert20068 : SearchTree := .node [(11, .node []), (27, .node []), (28, .node [])]
theorem tree20068 : Closed state20068 := by
  apply closeTree state20068 [] cert20068
  · simp
  · decide
def state20089 := stateFrom [25, 7, 3, 0] 1614809112 100958592
def cert20089 : SearchTree := .node [(21, .node []), (28, .node [])]
theorem tree20089 : Closed state20089 := by
  apply closeTree state20089 [] cert20089
  · simp
  · decide
def state20118 := stateFrom [26, 7, 3, 0] 1619002392 67649664
def cert20118 : SearchTree := .node [(11, .node []), (16, .node []), (22, .node [])]
theorem tree20118 : Closed state20118 := by
  apply closeTree state20118 [] cert20118
  · simp
  · decide
def state20152 := stateFrom [27, 7, 3, 0] 1627390488 202383552
def cert20152 : SearchTree := .node [(10, .node []), (16, .node []), (17, .node []), (23, .node []), (31, .node [])]
theorem tree20152 : Closed state20152 := by
  apply closeTree state20152 [] cert20152
  · simp
  · decide
def state20180 := stateFrom [28, 7, 3, 0] 1644167448 337645728
def cert20180 : SearchTree := .node [(1, .node []), (10, .node []), (15, .node []), (24, .node [])]
theorem tree20180 : Closed state20180 := by
  apply closeTree state20180 [] cert20180
  · simp
  · decide
def state20214 := stateFrom [31, 7, 3, 0] 1879048248 2231370372
def cert20214 : SearchTree := .node [(1, .node []), (2, .node []), (26, .node [])]
theorem tree20214 : Closed state20214 := by
  apply closeTree state20214 [] cert20214
  · simp
  · decide
def state20271 := stateFrom [18, 32, 7, 3, 0] 1615349784 4395925890
def cert20271 : SearchTree := .node [(21, .node [])]
theorem tree20271 : Closed state20271 := by
  apply closeTree state20271 [] cert20271
  · simp
  · decide
def state20274 := stateFrom [19, 32, 7, 3, 0] 1613770776 4396368258
def cert20274 : SearchTree := .node []
theorem tree20274 : Closed state20274 := by
  apply closeTree state20274 [] cert20274
  · simp
  · decide
def state20277 := stateFrom [21, 32, 7, 3, 0] 1615349784 4398027138
def cert20277 : SearchTree := .node []
theorem tree20277 : Closed state20277 := by
  apply closeTree state20277 [] cert20277
  · simp
  · decide
def state20280 := stateFrom [22, 32, 7, 3, 0] 1619297304 4400368002
def cert20280 : SearchTree := .node []
theorem tree20280 : Closed state20280 := by
  apply closeTree state20280 [] cert20280
  · simp
  · decide
def state20283 := stateFrom [27, 32, 7, 3, 0] 1880105016 4546626498
def cert20283 : SearchTree := .node []
theorem tree20283 : Closed state20283 := by
  apply closeTree state20283 [] cert20283
  · simp
  · decide
def state20284 := stateFrom [28, 32, 7, 3, 0] 1612714008 4664066466
def cert20284 : SearchTree := .node []
theorem tree20284 : Closed state20284 := by
  apply closeTree state20284 [] cert20284
  · simp
  · decide
end E34C.Sorted33

namespace E34C.Sorted33
set_option maxRecDepth 10000
def state20285 := stateFrom [32, 7, 3, 0] 1610612760 4395630978
def cert20285 : SearchTree := .node [(2, .node []), (9, .node []), (10, .node [(21, .node [(30, .node [(8, .node [])])])]), (11, .node []), (17, .node []), (18, .hole 0), (19, .hole 1), (21, .hole 2), (22, .hole 3), (27, .hole 4), (28, .hole 5)]
theorem tree20285 : Closed state20285 := by
  apply closeTree state20285 [state20271, state20274, state20277, state20280, state20283, state20284] cert20285
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree20271
    · exact tree20274
    · exact tree20277
    · exact tree20280
    · exact tree20283
    · exact tree20284
  · decide
def state20286 := stateFrom [7, 3, 0] 1610612760 67108992
def cert20286 : SearchTree := .node [(8, .hole 0), (9, .hole 1), (12, .node [(8, .node []), (10, .node []), (11, .node []), (15, .node []), (16, .node [])]), (13, .hole 2), (14, .hole 3), (15, .hole 4), (16, .hole 5), (17, .hole 6), (19, .hole 7), (20, .hole 8), (21, .hole 9), (22, .hole 10), (23, .hole 11), (24, .hole 12), (25, .hole 13), (26, .hole 14), (27, .hole 15), (28, .hole 16), (31, .hole 17), (32, .hole 18)]
theorem tree20286 : Closed state20286 := by
  apply closeTree state20286 [state19632, state19690, state19768, state19820, state19845, state19869, state19890, state19914, state19962, state19995, state20017, state20051, state20068, state20089, state20118, state20152, state20180, state20214, state20285] cert20286
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree19632
    · exact tree19690
    · exact tree19768
    · exact tree19820
    · exact tree19845
    · exact tree19869
    · exact tree19890
    · exact tree19914
    · exact tree19962
    · exact tree19995
    · exact tree20017
    · exact tree20051
    · exact tree20068
    · exact tree20089
    · exact tree20118
    · exact tree20152
    · exact tree20180
    · exact tree20214
    · exact tree20285
  · decide
def state20374 := stateFrom [10, 8, 3, 0] 1409286312 2189427972
def cert20374 : SearchTree := .node [(1, .node []), (9, .node []), (11, .node []), (13, .node []), (15, .node [])]
theorem tree20374 : Closed state20374 := by
  apply closeTree state20374 [] cert20374
  · simp
  · decide
def state20409 := stateFrom [12, 8, 3, 0] 1358955048 572526864
def cert20409 : SearchTree := .node [(7, .node []), (10, .node []), (17, .node [])]
theorem tree20409 : Closed state20409 := by
  apply closeTree state20409 [] cert20409
  · simp
  · decide
def state20442 := stateFrom [14, 8, 3, 0] 1346373672 168313152
def cert20442 : SearchTree := .node [(9, .node []), (17, .node []), (19, .node [])]
theorem tree20442 : Closed state20442 := by
  apply closeTree state20442 [] cert20442
  · simp
  · decide
def state20475 := stateFrom [15, 8, 3, 0] 1344278568 100958592
def cert20475 : SearchTree := .node [(10, .node []), (13, .node []), (18, .node []), (20, .node []), (27, .node [])]
theorem tree20475 : Closed state20475 := by
  apply closeTree state20475 [] cert20475
  · simp
  · decide
def state20523 := stateFrom [18, 16, 8, 3, 0] 3499107372 34046208
def cert20523 : SearchTree := .node [(21, .node [])]
theorem tree20523 : Closed state20523 := by
  apply closeTree state20523 [] cert20523
  · simp
  · decide
def state20527 := stateFrom [21, 16, 8, 3, 0] 1343234088 36147456
def cert20527 : SearchTree := .node []
theorem tree20527 : Closed state20527 := by
  apply closeTree state20527 [] cert20527
  · simp
  · decide
def state20529 := stateFrom [29, 16, 8, 3, 0] 1345335336 637731216
def cert20529 : SearchTree := .node []
theorem tree20529 : Closed state20529 := by
  apply closeTree state20529 [] cert20529
  · simp
  · decide
def state20530 := stateFrom [16, 8, 3, 0] 1343234088 33751296
def cert20530 : SearchTree := .node [(11, .node [(21, .node [(10, .node [(15, .node [])]), (20, .node [(15, .node [])])])]), (12, .node []), (18, .hole 0), (19, .node []), (21, .hole 1), (29, .hole 2)]
theorem tree20530 : Closed state20530 := by
  apply closeTree state20530 [state20523, state20527, state20529] cert20530
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree20523
    · exact tree20527
    · exact tree20529
  · decide
def state20553 := stateFrom [17, 8, 3, 0] 1342717992 50529024
def cert20553 : SearchTree := .node [(11, .node []), (20, .node []), (27, .node []), (29, .node [])]
theorem tree20553 : Closed state20553 := by
  apply closeTree state20553 [] cert20553
  · simp
  · decide
def state20589 := stateFrom [19, 8, 3, 0] 1342373928 38291712
def cert20589 : SearchTree := .node [(2, .node []), (13, .node []), (14, .node []), (24, .node []), (25, .node [])]
theorem tree20589 : Closed state20589 := by
  apply closeTree state20589 [] cert20589
  · simp
  · decide
def state20613 := stateFrom [20, 8, 3, 0] 1342373928 36712704
def cert20613 : SearchTree := .node [(14, .node []), (23, .node []), (25, .node [])]
theorem tree20613 : Closed state20613 := by
  apply closeTree state20613 [] cert20613
  · simp
  · decide
def state20646 := stateFrom [21, 8, 3, 0] 1342472232 36712704
def cert20646 : SearchTree := .node [(11, .node []), (23, .node [(26, .node [(15, .node [])])]), (26, .node [])]
theorem tree20646 : Closed state20646 := by
  apply closeTree state20646 [] cert20646
  · simp
  · decide
def state20680 := stateFrom [23, 8, 3, 0] 1343234088 42239232
def cert20680 : SearchTree := .node [(10, .node []), (11, .node []), (21, .node [])]
theorem tree20680 : Closed state20680 := by
  apply closeTree state20680 [] cert20680
  · simp
  · decide
def state20703 := stateFrom [24, 8, 3, 0] 1344278568 50529024
def cert20703 : SearchTree := .node [(11, .node []), (19, .node []), (27, .node []), (29, .node [])]
theorem tree20703 : Closed state20703 := by
  apply closeTree state20703 [] cert20703
  · simp
  · decide
def state20727 := stateFrom [25, 8, 3, 0] 1346373672 33751296
def cert20727 : SearchTree := .node [(19, .node []), (20, .node [])]
theorem tree20727 : Closed state20727 := by
  apply closeTree state20727 [] cert20727
  · simp
  · decide
def state20744 := stateFrom [26, 8, 3, 0] 1350566952 100958592
def cert20744 : SearchTree := .node [(21, .node [])]
theorem tree20744 : Closed state20744 := by
  apply closeTree state20744 [] cert20744
  · simp
  · decide
def state20764 := stateFrom [27, 8, 3, 0] 1358955048 168313152
def cert20764 : SearchTree := .node [(17, .node []), (18, .node []), (32, .node [])]
theorem tree20764 : Closed state20764 := by
  apply closeTree state20764 [] cert20764
  · simp
  · decide
def state20795 := stateFrom [29, 8, 3, 0] 1409286312 572526864
def cert20795 : SearchTree := .node [(1, .node []), (2, .node []), (11, .node [])]
theorem tree20795 : Closed state20795 := by
  apply closeTree state20795 [] cert20795
  · simp
  · decide
def state20860 := stateFrom [26, 11, 31, 8, 3, 0] 1343529000 2260733316
def cert20860 : SearchTree := .node [(15, .node [(2, .node []), (10, .node [])]), (20, .node [(2, .node []), (25, .node [])]), (30, .node [(10, .node [])])]
theorem tree20860 : Closed state20860 := by
  apply closeTree state20860 [] cert20860
  · simp
  · decide
def state20862 := stateFrom [11, 31, 8, 3, 0] 1343234088 2193624324
def cert20862 : SearchTree := .node [(26, .hole 0)]
theorem tree20862 : Closed state20862 := by
  apply closeTree state20862 [state20860] cert20862
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree20860
  · decide
def state20883 := stateFrom [26, 31, 8, 3, 0] 1342472232 2256536964
def cert20883 : SearchTree := .node []
theorem tree20883 : Closed state20883 := by
  apply closeTree state20883 [] cert20883
  · simp
  · decide
def state20884 := stateFrom [27, 31, 8, 3, 0] 1879588920 2340423492
def cert20884 : SearchTree := .node []
theorem tree20884 : Closed state20884 := by
  apply closeTree state20884 [] cert20884
  · simp
  · decide
def state20885 := stateFrom [31, 8, 3, 0] 1342177320 2189427972
def cert20885 : SearchTree := .node [(1, .node []), (2, .node []), (7, .node []), (9, .node []), (11, .hole 0), (13, .node []), (14, .node []), (24, .node []), (25, .node []), (26, .hole 1), (27, .hole 2)]
theorem tree20885 : Closed state20885 := by
  apply closeTree state20885 [state20862, state20883, state20884] cert20885
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree20862
    · exact tree20883
    · exact tree20884
  · decide
def state20920 := stateFrom [32, 8, 3, 0] 1879048248 4345299714
def cert20920 : SearchTree := .node [(2, .node []), (11, .node []), (13, .node []), (20, .node []), (27, .node [])]
theorem tree20920 : Closed state20920 := by
  apply closeTree state20920 [] cert20920
  · simp
  · decide
def state20921 := stateFrom [8, 3, 0] 1342177320 33554688
def cert20921 : SearchTree := .node [(9, .node [(2, .node []), (11, .node [(14, .node [])]), (12, .node []), (13, .node []), (14, .node []), (25, .node [])]), (10, .hole 0), (12, .hole 1), (14, .hole 2), (15, .hole 3), (16, .hole 4), (17, .hole 5), (19, .hole 6), (20, .hole 7), (21, .hole 8), (23, .hole 9), (24, .hole 10), (25, .hole 11), (26, .hole 12), (27, .hole 13), (29, .hole 14), (31, .hole 15), (32, .hole 16)]
theorem tree20921 : Closed state20921 := by
  apply closeTree state20921 [state20374, state20409, state20442, state20475, state20530, state20553, state20589, state20613, state20646, state20680, state20703, state20727, state20744, state20764, state20795, state20885, state20920] cert20921
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree20374
    · exact tree20409
    · exact tree20442
    · exact tree20475
    · exact tree20530
    · exact tree20553
    · exact tree20589
    · exact tree20613
    · exact tree20646
    · exact tree20680
    · exact tree20703
    · exact tree20727
    · exact tree20744
    · exact tree20764
    · exact tree20795
    · exact tree20885
    · exact tree20920
  · decide
end E34C.Sorted33
