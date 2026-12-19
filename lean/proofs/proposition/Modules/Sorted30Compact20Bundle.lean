import Sorted30Compact18Bundle

namespace E34C.Sorted30
set_option maxRecDepth 10000
def state14446 := stateFrom [18, 5, 3, 0] 402685964 33959968
def cert14446 : SearchTree := .node [(8, .node []), (16, .node []), (20, .node []), (21, .node [])]
theorem tree14446 : Closed state14446 := by
  apply closeTree state14446 [] cert14446
  · simp
  · decide
def state14472 := stateFrom [20, 5, 3, 0] 402792460 34636832
def cert14472 : SearchTree := .node [(7, .node []), (18, .node []), (22, .node [])]
theorem tree14472 : Closed state14472 := by
  apply closeTree state14472 [] cert14472
  · simp
  · decide
def state14484 := stateFrom [21, 5, 3, 0] 402919436 35734048
def cert14484 : SearchTree := .node []
theorem tree14484 : Closed state14484 := by
  apply closeTree state14484 [] cert14484
  · simp
  · decide
def state14503 := stateFrom [22, 5, 3, 0] 403179532 37888288
def cert14503 : SearchTree := .node [(8, .node []), (24, .node [])]
theorem tree14503 : Closed state14503 := by
  apply closeTree state14503 [] cert14503
  · simp
  · decide
def state14523 := stateFrom [23, 5, 3, 0] 403702796 42209440
def cert14523 : SearchTree := .node [(8, .node []), (25, .node [])]
theorem tree14523 : Closed state14523 := by
  apply closeTree state14523 [] cert14523
  · simp
  · decide
def state14534 := stateFrom [24, 5, 3, 0] 404750860 50858080
def cert14534 : SearchTree := .node [(26, .node [])]
theorem tree14534 : Closed state14534 := by
  apply closeTree state14534 [] cert14534
  · simp
  · decide
def state14551 := stateFrom [25, 5, 3, 0] 406847756 34604064
def cert14551 : SearchTree := .node [(13, .node []), (23, .node [])]
theorem tree14551 : Closed state14551 := by
  apply closeTree state14551 [] cert14551
  · simp
  · decide
def state14562 := stateFrom [26, 5, 3, 0] 411041932 102761008
def cert14562 : SearchTree := .node []
theorem tree14562 : Closed state14562 := by
  apply closeTree state14562 [] cert14562
  · simp
  · decide
def state14575 := stateFrom [29, 5, 3, 0] 469762076 587202658
def cert14575 : SearchTree := .node []
theorem tree14575 : Closed state14575 := by
  apply closeTree state14575 [] cert14575
  · simp
  · decide
def state14576 := stateFrom [5, 3, 0] 402653196 33554464
def cert14576 : SearchTree := .node [(6, .node [(8, .node []), (9, .node []), (20, .node [])]), (9, .hole 0), (10, .node [(8, .node []), (9, .node []), (12, .node [])]), (11, .hole 1), (12, .hole 2), (13, .hole 3), (14, .hole 4), (15, .hole 5), (16, .hole 6), (17, .hole 7), (18, .hole 8), (20, .hole 9), (21, .hole 10), (22, .hole 11), (23, .hole 12), (24, .hole 13), (25, .hole 14), (26, .hole 15), (29, .hole 16)]
theorem tree14576 : Closed state14576 := by
  apply closeTree state14576 [state14283, state14328, state14345, state14359, state14374, state14394, state14408, state14422, state14446, state14472, state14484, state14503, state14523, state14534, state14551, state14562, state14575] cert14576
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree14283
    · exact tree14328
    · exact tree14345
    · exact tree14359
    · exact tree14374
    · exact tree14394
    · exact tree14408
    · exact tree14422
    · exact tree14446
    · exact tree14472
    · exact tree14484
    · exact tree14503
    · exact tree14523
    · exact tree14534
    · exact tree14551
    · exact tree14562
    · exact tree14575
  · decide
def state14674 := stateFrom [8, 6, 3, 0] 167772200 289407300
def cert14674 : SearchTree := .node [(1, .node []), (7, .node []), (9, .node []), (11, .node []), (13, .node []), (22, .node []), (23, .node [])]
theorem tree14674 : Closed state14674 := by
  apply closeTree state14674 [] cert14674
  · simp
  · decide
def state14717 := stateFrom [10, 6, 3, 0] 142606472 84935760
def cert14717 : SearchTree := .node [(8, .node [(9, .node [(28, .node [])])]), (9, .node []), (13, .node []), (17, .node []), (25, .node []), (29, .node [])]
theorem tree14717 : Closed state14717 := by
  apply closeTree state14717 [] cert14717
  · simp
  · decide
def state14731 := stateFrom [12, 6, 3, 0] 136315400 17043520
def cert14731 : SearchTree := .node [(15, .node [])]
theorem tree14731 : Closed state14731 := by
  apply closeTree state14731 [] cert14731
  · simp
  · decide
def state14758 := stateFrom [13, 6, 3, 0] 135267336 25305280
def cert14758 : SearchTree := .node [(9, .node []), (16, .node []), (28, .node [])]
theorem tree14758 : Closed state14758 := by
  apply closeTree state14758 [] cert14758
  · simp
  · decide
def state14793 := stateFrom [16, 6, 3, 0] 134357000 17908800
def cert14793 : SearchTree := .node [(9, .node []), (11, .node []), (19, .node []), (29, .node [])]
theorem tree14793 : Closed state14793 := by
  apply closeTree state14793 [] cert14793
  · simp
  · decide
def state14851 := stateFrom [16, 18, 6, 3, 0] 403735564 17264704
def cert14851 : SearchTree := .node []
theorem tree14851 : Closed state14851 := by
  apply closeTree state14851 [] cert14851
  · simp
  · decide
def state14855 := stateFrom [19, 18, 6, 3, 0] 671260682 17651776
def cert14855 : SearchTree := .node []
theorem tree14855 : Closed state14855 := by
  apply closeTree state14855 [] cert14855
  · simp
  · decide
def state14856 := stateFrom [21, 18, 6, 3, 0] 134250504 19141184
def cert14856 : SearchTree := .node []
theorem tree14856 : Closed state14856 := by
  apply closeTree state14856 [] cert14856
  · simp
  · decide
def state14857 := stateFrom [18, 6, 3, 0] 134250504 17043520
def cert14857 : SearchTree := .node [(2, .node []), (4, .node [(20, .node [])]), (5, .node []), (8, .node []), (10, .node [(14, .node [])]), (13, .node []), (16, .hole 0), (19, .hole 1), (21, .hole 2)]
theorem tree14857 : Closed state14857 := by
  apply closeTree state14857 [state14851, state14855, state14856] cert14857
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree14851
    · exact tree14855
    · exact tree14856
  · decide
def state14898 := stateFrom [22, 19, 6, 3, 0] 134299656 21637440
def cert14898 : SearchTree := .node []
theorem tree14898 : Closed state14898 := by
  apply closeTree state14898 [] cert14898
  · simp
  · decide
def state14901 := stateFrom [29, 19, 6, 3, 0] 143737992 621422674
def cert14901 : SearchTree := .node []
theorem tree14901 : Closed state14901 := by
  apply closeTree state14901 [] cert14901
  · simp
  · decide
def state14902 := stateFrom [19, 6, 3, 0] 134299656 17442880
def cert14902 : SearchTree := .node [(4, .node []), (5, .node [(20, .node [(1, .node []), (15, .node [])])]), (9, .node [(29, .node [])]), (20, .node []), (22, .hole 0), (29, .hole 1)]
theorem tree14902 : Closed state14902 := by
  apply closeTree state14902 [state14898, state14901] cert14902
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree14898
    · exact tree14901
  · decide
def state14919 := stateFrom [21, 6, 3, 0] 134483976 18907712
def cert14919 : SearchTree := .node [(9, .node []), (24, .node [])]
theorem tree14919 : Closed state14919 := by
  apply closeTree state14919 [] cert14919
  · simp
  · decide
def state14933 := stateFrom [24, 6, 3, 0] 136315400 17043520
def cert14933 : SearchTree := .node [(15, .node [])]
theorem tree14933 : Closed state14933 := by
  apply closeTree state14933 [] cert14933
  · simp
  · decide
def state14934 := stateFrom [6, 3, 0] 134217736 16777280
def cert14934 : SearchTree := .node [(7, .node [(2, .node []), (9, .node [(11, .node [])]), (10, .node []), (11, .node []), (23, .node [])]), (8, .hole 0), (10, .hole 1), (12, .hole 2), (13, .hole 3), (15, .node []), (16, .hole 4), (18, .hole 5), (19, .hole 6), (21, .hole 7), (24, .hole 8)]
theorem tree14934 : Closed state14934 := by
  apply closeTree state14934 [state14674, state14717, state14731, state14758, state14793, state14857, state14902, state14919, state14933] cert14934
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree14674
    · exact tree14717
    · exact tree14731
    · exact tree14758
    · exact tree14793
    · exact tree14857
    · exact tree14902
    · exact tree14919
    · exact tree14933
  · decide
def state14989 := stateFrom [9, 7, 3, 0] 218103896 278921860
def cert14989 : SearchTree := .node [(8, .node []), (10, .node []), (13, .node [])]
theorem tree14989 : Closed state14989 := by
  apply closeTree state14989 [] cert14989
  · simp
  · decide
def state15019 := stateFrom [13, 7, 3, 0] 202376216 25305280
def cert15019 : SearchTree := .node [(17, .node [])]
theorem tree15019 : Closed state15019 := by
  apply closeTree state15019 [] cert15019
  · simp
  · decide
def state15051 := stateFrom [14, 7, 3, 0] 201852952 8470656
def cert15051 : SearchTree := .node [(10, .node [(18, .node [(19, .node [])]), (25, .node [])]), (18, .node []), (25, .node [])]
theorem tree15051 : Closed state15051 := by
  apply closeTree state15051 [] cert15051
  · simp
  · decide
def state15069 := stateFrom [15, 7, 3, 0] 201592856 12616064
def cert15069 : SearchTree := .node [(11, .node []), (19, .node [])]
theorem tree15069 : Closed state15069 := by
  apply closeTree state15069 [] cert15069
  · simp
  · decide
def state15084 := stateFrom [16, 7, 3, 0] 201465880 10568320
def cert15084 : SearchTree := .node [(10, .node [])]
theorem tree15084 : Closed state15084 := by
  apply closeTree state15084 [] cert15084
  · simp
  · decide
def state15103 := stateFrom [17, 7, 3, 0] 201408536 9577600
def cert15103 : SearchTree := .node [(13, .node []), (23, .node [])]
theorem tree15103 : Closed state15103 := by
  apply closeTree state15103 [] cert15103
  · simp
  · decide
def state15122 := stateFrom [18, 7, 3, 0] 201359384 9181312
def cert15122 : SearchTree := .node [(10, .node []), (22, .node [])]
theorem tree15122 : Closed state15122 := by
  apply closeTree state15122 [] cert15122
  · simp
  · decide
def state15137 := stateFrom [19, 7, 3, 0] 201408536 9181312
def cert15137 : SearchTree := .node [(22, .node []), (23, .node [])]
theorem tree15137 : Closed state15137 := by
  apply closeTree state15137 [] cert15137
  · simp
  · decide
def state15150 := stateFrom [21, 7, 3, 0] 201592856 10568320
def cert15150 : SearchTree := .node [(25, .node [])]
theorem tree15150 : Closed state15150 := by
  apply closeTree state15150 [] cert15150
  · simp
  · decide
end E34C.Sorted30

namespace E34C.Sorted30
set_option maxRecDepth 10000
def state15175 := stateFrom [22, 7, 3, 0] 201852952 12616064
def cert15175 : SearchTree := .node [(10, .node []), (18, .node []), (25, .node [])]
theorem tree15175 : Closed state15175 := by
  apply closeTree state15175 [] cert15175
  · simp
  · decide
def state15191 := stateFrom [23, 7, 3, 0] 202376216 8470656
def cert15191 : SearchTree := .node [(17, .node [])]
theorem tree15191 : Closed state15191 := by
  apply closeTree state15191 [] cert15191
  · simp
  · decide
def state15202 := stateFrom [24, 7, 3, 0] 203424280 25305280
def cert15202 : SearchTree := .node [(28, .node [])]
theorem tree15202 : Closed state15202 := by
  apply closeTree state15202 [] cert15202
  · simp
  · decide
def state15217 := stateFrom [25, 7, 3, 0] 205521176 42209440
def cert15217 : SearchTree := .node [(10, .node [])]
theorem tree15217 : Closed state15217 := by
  apply closeTree state15217 [] cert15217
  · simp
  · decide
def state15238 := stateFrom [28, 7, 3, 0] 234881080 278921860
def cert15238 : SearchTree := .node [(2, .node [])]
theorem tree15238 : Closed state15238 := by
  apply closeTree state15238 [] cert15238
  · simp
  · decide
def state15279 := stateFrom [29, 7, 3, 0] 201326616 549454210
def cert15279 : SearchTree := .node [(2, .node []), (9, .node []), (10, .node [(25, .node [])]), (11, .node []), (18, .node []), (25, .node [])]
theorem tree15279 : Closed state15279 := by
  apply closeTree state15279 [] cert15279
  · simp
  · decide
def state15280 := stateFrom [7, 3, 0] 201326616 8388736
def cert15280 : SearchTree := .node [(8, .node [(2, .node []), (10, .node []), (11, .node []), (12, .node [])]), (9, .hole 0), (12, .node [(16, .node [])]), (13, .hole 1), (14, .hole 2), (15, .hole 3), (16, .hole 4), (17, .hole 5), (18, .hole 6), (19, .hole 7), (21, .hole 8), (22, .hole 9), (23, .hole 10), (24, .hole 11), (25, .hole 12), (28, .hole 13), (29, .hole 14)]
theorem tree15280 : Closed state15280 := by
  apply closeTree state15280 [state14989, state15019, state15051, state15069, state15084, state15103, state15122, state15137, state15150, state15175, state15191, state15202, state15217, state15238, state15279] cert15280
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree14989
    · exact tree15019
    · exact tree15051
    · exact tree15069
    · exact tree15084
    · exact tree15103
    · exact tree15122
    · exact tree15137
    · exact tree15150
    · exact tree15175
    · exact tree15191
    · exact tree15202
    · exact tree15217
    · exact tree15238
    · exact tree15279
  · decide
def state15345 := stateFrom [14, 8, 3, 0] 168298536 21053760
def cert15345 : SearchTree := .node []
theorem tree15345 : Closed state15345 := by
  apply closeTree state15345 [] cert15345
  · simp
  · decide
def state15365 := stateFrom [15, 8, 3, 0] 168038440 12616064
def cert15365 : SearchTree := .node [(10, .node []), (13, .node []), (20, .node [])]
theorem tree15365 : Closed state15365 := by
  apply closeTree state15365 [] cert15365
  · simp
  · decide
def state15388 := stateFrom [16, 8, 3, 0] 167911464 4276480
def cert15388 : SearchTree := .node [(11, .node []), (12, .node []), (21, .node [])]
theorem tree15388 : Closed state15388 := by
  apply closeTree state15388 [] cert15388
  · simp
  · decide
def state15403 := stateFrom [17, 8, 3, 0] 167854120 6431488
def cert15403 : SearchTree := .node [(22, .node [])]
theorem tree15403 : Closed state15403 := by
  apply closeTree state15403 [] cert15403
  · simp
  · decide
def state15427 := stateFrom [18, 8, 3, 0] 167804968 5510400
def cert15427 : SearchTree := .node [(11, .node []), (13, .node []), (21, .node []), (23, .node [])]
theorem tree15427 : Closed state15427 := by
  apply closeTree state15427 [] cert15427
  · simp
  · decide
def state15446 := stateFrom [19, 8, 3, 0] 167854120 4720896
def cert15446 : SearchTree := .node [(22, .node []), (24, .node [])]
theorem tree15446 : Closed state15446 := by
  apply closeTree state15446 [] cert15446
  · simp
  · decide
def state15460 := stateFrom [20, 8, 3, 0] 167911464 5510400
def cert15460 : SearchTree := .node [(23, .node [])]
theorem tree15460 : Closed state15460 := by
  apply closeTree state15460 [] cert15460
  · simp
  · decide
def state15473 := stateFrom [21, 8, 3, 0] 168038440 6431488
def cert15473 : SearchTree := .node []
theorem tree15473 : Closed state15473 := by
  apply closeTree state15473 [] cert15473
  · simp
  · decide
def state15492 := stateFrom [22, 8, 3, 0] 168298536 4276480
def cert15492 : SearchTree := .node [(17, .node [])]
theorem tree15492 : Closed state15492 := by
  apply closeTree state15492 [] cert15492
  · simp
  · decide
def state15514 := stateFrom [23, 8, 3, 0] 168821800 12616064
def cert15514 : SearchTree := .node [(11, .node []), (18, .node []), (26, .node [])]
theorem tree15514 : Closed state15514 := by
  apply closeTree state15514 [] cert15514
  · simp
  · decide
def state15525 := stateFrom [24, 8, 3, 0] 169869864 21053760
def cert15525 : SearchTree := .node [(29, .node [])]
theorem tree15525 : Closed state15525 := by
  apply closeTree state15525 [] cert15525
  · simp
  · decide
def state15538 := stateFrom [26, 8, 3, 0] 176160936 71569680
def cert15538 : SearchTree := .node [(1, .node [])]
theorem tree15538 : Closed state15538 := by
  apply closeTree state15538 [] cert15538
  · simp
  · decide
def state15565 := stateFrom [28, 8, 3, 0] 167772200 273679620
def cert15565 : SearchTree := .node [(1, .node []), (11, .node []), (13, .node []), (23, .node [])]
theorem tree15565 : Closed state15565 := by
  apply closeTree state15565 [] cert15565
  · simp
  · decide
def state15583 := stateFrom [29, 8, 3, 0] 234881080 543163138
def cert15583 : SearchTree := .node [(2, .node [])]
theorem tree15583 : Closed state15583 := by
  apply closeTree state15583 [] cert15583
  · simp
  · decide
def state15584 := stateFrom [8, 3, 0] 167772200 4194560
def cert15584 : SearchTree := .node [(9, .node [(11, .node []), (14, .node [])]), (10, .node [(13, .node []), (15, .node [])]), (12, .node [(17, .node [])]), (14, .hole 0), (15, .hole 1), (16, .hole 2), (17, .hole 3), (18, .hole 4), (19, .hole 5), (20, .hole 6), (21, .hole 7), (22, .hole 8), (23, .hole 9), (24, .hole 10), (26, .hole 11), (28, .hole 12), (29, .hole 13)]
theorem tree15584 : Closed state15584 := by
  apply closeTree state15584 [state15345, state15365, state15388, state15403, state15427, state15446, state15460, state15473, state15492, state15514, state15525, state15538, state15565, state15583] cert15584
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree15345
    · exact tree15365
    · exact tree15388
    · exact tree15403
    · exact tree15427
    · exact tree15446
    · exact tree15460
    · exact tree15473
    · exact tree15492
    · exact tree15514
    · exact tree15525
    · exact tree15538
    · exact tree15565
    · exact tree15583
  · decide
def state15658 := stateFrom [29, 16, 9, 3, 0] 152183880 614548114
def cert15658 : SearchTree := .node []
theorem tree15658 : Closed state15658 := by
  apply closeTree state15658 [] cert15658
  · simp
  · decide
def state15659 := stateFrom [16, 9, 3, 0] 151134280 10568320
def cert15659 : SearchTree := .node [(19, .node [(22, .node []), (29, .node [])]), (22, .node []), (26, .node [(29, .node [(17, .node [(7, .node [])])])]), (29, .hole 0)]
theorem tree15659 : Closed state15659 := by
  apply closeTree state15659 [state15658] cert15659
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree15658
  · decide
def state15674 := stateFrom [18, 9, 3, 0] 151027784 2363904
def cert15674 : SearchTree := .node [(12, .node [])]
theorem tree15674 : Closed state15674 := by
  apply closeTree state15674 [] cert15674
  · simp
  · decide
def state15691 := stateFrom [19, 9, 3, 0] 151076936 3673600
def cert15691 : SearchTree := .node [(13, .node []), (22, .node []), (23, .node []), (25, .node [])]
theorem tree15691 : Closed state15691 := by
  apply closeTree state15691 [] cert15691
  · simp
  · decide
def state15692 := stateFrom [9, 3, 0] 150995016 2097664
def cert15692 : SearchTree := .node [(10, .node [(13, .node []), (16, .node [])]), (13, .node [(16, .node [(19, .node [])]), (19, .node []), (29, .node [])]), (16, .hole 0), (18, .hole 1), (19, .hole 2)]
theorem tree15692 : Closed state15692 := by
  apply closeTree state15692 [state15659, state15674, state15691] cert15692
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree15659
    · exact tree15674
    · exact tree15691
  · decide
def state15739 := stateFrom [14, 10, 3, 0] 143132808 68240400
def cert15739 : SearchTree := .node [(17, .node []), (21, .node []), (25, .node []), (29, .node [])]
theorem tree15739 : Closed state15739 := by
  apply closeTree state15739 [] cert15739
  · simp
  · decide
def state15759 := stateFrom [15, 10, 3, 0] 142872712 34636832
def cert15759 : SearchTree := .node [(8, .node []), (22, .node [])]
theorem tree15759 : Closed state15759 := by
  apply closeTree state15759 [] cert15759
  · simp
  · decide
def state15794 := stateFrom [18, 10, 3, 0] 142639240 5510400
def cert15794 : SearchTree := .node [(13, .node []), (14, .node []), (21, .node []), (25, .node []), (29, .node [])]
theorem tree15794 : Closed state15794 := by
  apply closeTree state15794 [] cert15794
  · simp
  · decide
def state15807 := stateFrom [19, 10, 3, 0] 142688392 3673600
def cert15807 : SearchTree := .node [(13, .node [])]
theorem tree15807 : Closed state15807 := by
  apply closeTree state15807 [] cert15807
  · simp
  · decide
def state15836 := stateFrom [21, 10, 3, 0] 142872712 3673600
def cert15836 : SearchTree := .node []
theorem tree15836 : Closed state15836 := by
  apply closeTree state15836 [] cert15836
  · simp
  · decide
def state15848 := stateFrom [22, 10, 3, 0] 143132808 5510400
def cert15848 : SearchTree := .node [(25, .node []), (29, .node [])]
theorem tree15848 : Closed state15848 := by
  apply closeTree state15848 [] cert15848
  · simp
  · decide
def state15867 := stateFrom [24, 10, 3, 0] 144704136 17908800
def cert15867 : SearchTree := .node [(1, .node []), (17, .node [])]
theorem tree15867 : Closed state15867 := by
  apply closeTree state15867 [] cert15867
  · simp
  · decide
end E34C.Sorted30
