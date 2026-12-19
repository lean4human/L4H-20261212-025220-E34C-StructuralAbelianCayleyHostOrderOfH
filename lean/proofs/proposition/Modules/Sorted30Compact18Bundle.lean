import Sorted30Compact16Bundle

namespace E34C.Sorted30
set_option maxRecDepth 10000
def state12759 := stateFrom [2, 0] 268435460 0
def cert12759 : SearchTree := .node [(3, .hole 0), (4, .hole 1), (5, .hole 2), (6, .hole 3), (7, .hole 4), (8, .hole 5), (9, .hole 6), (10, .hole 7), (11, .hole 8), (12, .hole 9), (13, .hole 10), (14, .hole 11), (15, .hole 12), (17, .hole 13), (18, .hole 14), (19, .hole 15), (20, .hole 16), (21, .hole 17), (22, .hole 18), (23, .hole 19), (24, .hole 20), (25, .node [(26, .node [(19, .node [])]), (29, .node [(1, .node []), (22, .node [])])]), (26, .hole 21), (27, .node []), (29, .node [])]
theorem tree12759 : Closed state12759 := by
  apply closeTree state12759 [state7176, state8100, state8547, state9069, state9401, state9692, state10037, state10269, state10603, state10866, state11149, state11362, state11643, state11949, state12146, state12278, state12392, state12516, state12583, state12647, state12694, state12756] cert12759
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree7176
    · exact tree8100
    · exact tree8547
    · exact tree9069
    · exact tree9401
    · exact tree9692
    · exact tree10037
    · exact tree10269
    · exact tree10603
    · exact tree10866
    · exact tree11149
    · exact tree11362
    · exact tree11643
    · exact tree11949
    · exact tree12146
    · exact tree12278
    · exact tree12392
    · exact tree12516
    · exact tree12583
    · exact tree12647
    · exact tree12694
    · exact tree12756
  · decide
def state12837 := stateFrom [6, 1, 3, 0] 402653196 587202658
def cert12837 : SearchTree := .node [(4, .node []), (8, .node []), (9, .node []), (29, .node [])]
theorem tree12837 : Closed state12837 := by
  apply closeTree state12837 [] cert12837
  · simp
  · decide
def state12887 := stateFrom [9, 1, 3, 0] 419430476 543163138
def cert12887 : SearchTree := .node [(4, .node []), (7, .node [])]
theorem tree12887 : Closed state12887 := by
  apply closeTree state12887 [] cert12887
  · simp
  · decide
def state12903 := stateFrom [10, 1, 3, 0] 411041932 540018178
def cert12903 : SearchTree := .node [(8, .node [])]
theorem tree12903 : Closed state12903 := by
  apply closeTree state12903 [] cert12903
  · simp
  · decide
def state12922 := stateFrom [11, 1, 3, 0] 406847756 538446850
def cert12922 : SearchTree := .node [(9, .node [])]
theorem tree12922 : Closed state12922 := by
  apply closeTree state12922 [] cert12922
  · simp
  · decide
def state12941 := stateFrom [12, 1, 3, 0] 404750860 537663490
def cert12941 : SearchTree := .node [(10, .node [])]
theorem tree12941 : Closed state12941 := by
  apply closeTree state12941 [] cert12941
  · simp
  · decide
def state12957 := stateFrom [13, 1, 3, 0] 403702796 537276418
def cert12957 : SearchTree := .node [(11, .node []), (16, .node [])]
theorem tree12957 : Closed state12957 := by
  apply closeTree state12957 [] cert12957
  · simp
  · decide
def state12976 := stateFrom [14, 1, 3, 0] 403179532 537092098
def cert12976 : SearchTree := .node [(16, .node [])]
theorem tree12976 : Closed state12976 := by
  apply closeTree state12976 [] cert12976
  · simp
  · decide
def state12992 := stateFrom [15, 1, 3, 0] 402919436 536985602
def cert12992 : SearchTree := .node [(13, .node [])]
theorem tree12992 : Closed state12992 := by
  apply closeTree state12992 [] cert12992
  · simp
  · decide
def state13032 := stateFrom [16, 1, 3, 0] 402792460 536985602
def cert13032 : SearchTree := .node [(4, .node []), (14, .node []), (18, .node []), (19, .node []), (29, .node [])]
theorem tree13032 : Closed state13032 := by
  apply closeTree state13032 [] cert13032
  · simp
  · decide
def state13064 := stateFrom [18, 1, 3, 0] 402685964 537276418
def cert13064 : SearchTree := .node [(4, .node []), (16, .node []), (21, .node [])]
theorem tree13064 : Closed state13064 := by
  apply closeTree state13064 [] cert13064
  · simp
  · decide
def state13081 := stateFrom [19, 1, 3, 0] 402735116 537663490
def cert13081 : SearchTree := .node [(4, .node [])]
theorem tree13081 : Closed state13081 := by
  apply closeTree state13081 [] cert13081
  · simp
  · decide
def state13104 := stateFrom [20, 1, 3, 0] 402792460 538446850
def cert13104 : SearchTree := .node [(4, .node [(18, .node [])]), (18, .node [])]
theorem tree13104 : Closed state13104 := by
  apply closeTree state13104 [] cert13104
  · simp
  · decide
def state13131 := stateFrom [22, 1, 3, 0] 403179532 543163138
def cert13131 : SearchTree := .node [(20, .node [])]
theorem tree13131 : Closed state13131 := by
  apply closeTree state13131 [] cert13131
  · simp
  · decide
def state13146 := stateFrom [23, 1, 3, 0] 403702796 549454210
def cert13146 : SearchTree := .node [(21, .node []), (26, .node [])]
theorem tree13146 : Closed state13146 := by
  apply closeTree state13146 [] cert13146
  · simp
  · decide
def state13159 := stateFrom [24, 1, 3, 0] 404750860 562036930
def cert13159 : SearchTree := .node [(22, .node []), (29, .node [])]
theorem tree13159 : Closed state13159 := by
  apply closeTree state13159 [] cert13159
  · simp
  · decide
def state13170 := stateFrom [25, 1, 3, 0] 406847756 587202658
def cert13170 : SearchTree := .node [(23, .node [])]
theorem tree13170 : Closed state13170 := by
  apply closeTree state13170 [] cert13170
  · simp
  · decide
def state13184 := stateFrom [26, 1, 3, 0] 411041932 637534258
def cert13184 : SearchTree := .node [(24, .node []), (29, .node [])]
theorem tree13184 : Closed state13184 := by
  apply closeTree state13184 [] cert13184
  · simp
  · decide
def state13185 := stateFrom [1, 3, 0] 402653196 536870914
def cert13185 : SearchTree := .node [(5, .node [(7, .node []), (8, .node []), (18, .node []), (29, .node [])]), (6, .hole 0), (7, .node []), (8, .node []), (9, .hole 1), (10, .hole 2), (11, .hole 3), (12, .hole 4), (13, .hole 5), (14, .hole 6), (15, .hole 7), (16, .hole 8), (18, .hole 9), (19, .hole 10), (20, .hole 11), (21, .node []), (22, .hole 12), (23, .hole 13), (24, .hole 14), (25, .hole 15), (26, .hole 16)]
theorem tree13185 : Closed state13185 := by
  apply closeTree state13185 [state12837, state12887, state12903, state12922, state12941, state12957, state12976, state12992, state13032, state13064, state13081, state13104, state13131, state13146, state13159, state13170, state13184] cert13185
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree12837
    · exact tree12887
    · exact tree12903
    · exact tree12922
    · exact tree12941
    · exact tree12957
    · exact tree12976
    · exact tree12992
    · exact tree13032
    · exact tree13064
    · exact tree13081
    · exact tree13104
    · exact tree13131
    · exact tree13146
    · exact tree13159
    · exact tree13170
    · exact tree13184
  · decide
def state13246 := stateFrom [19, 4, 2, 3, 0] 671260682 336152596
def cert13246 : SearchTree := .node []
theorem tree13246 : Closed state13246 := by
  apply closeTree state13246 [] cert13246
  · simp
  · decide
def state13249 := stateFrom [20, 4, 2, 3, 0] 671436810 336733204
def cert13249 : SearchTree := .node []
theorem tree13249 : Closed state13249 := by
  apply closeTree state13249 [] cert13249
  · simp
  · decide
def state13256 := stateFrom [4, 2, 3, 0] 671088650 335544340
def cert13256 : SearchTree := .node [(5, .node [(18, .node [(14, .node [(28, .node [])])]), (20, .node [])]), (7, .node []), (9, .node []), (18, .node []), (19, .hole 0), (20, .hole 1)]
theorem tree13256 : Closed state13256 := by
  apply closeTree state13256 [state13246, state13249] cert13256
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree13246
    · exact tree13249
  · decide
def state13336 := stateFrom [8, 2, 3, 0] 704643114 289407300
def cert13336 : SearchTree := .node [(7, .node [])]
theorem tree13336 : Closed state13336 := by
  apply closeTree state13336 [] cert13336
  · simp
  · decide
def state13365 := stateFrom [9, 2, 3, 0] 687865930 278921860
def cert13365 : SearchTree := .node [(5, .node [(8, .node [])]), (8, .node [])]
theorem tree13365 : Closed state13365 := by
  apply closeTree state13365 [] cert13365
  · simp
  · decide
def state13380 := stateFrom [10, 2, 3, 0] 679477386 273679620
def cert13380 : SearchTree := .node [(9, .node [])]
theorem tree13380 : Closed state13380 := by
  apply closeTree state13380 [] cert13380
  · simp
  · decide
def state13397 := stateFrom [11, 2, 3, 0] 675283210 271059460
def cert13397 : SearchTree := .node [(10, .node [])]
theorem tree13397 : Closed state13397 := by
  apply closeTree state13397 [] cert13397
  · simp
  · decide
def state13421 := stateFrom [12, 2, 3, 0] 673186314 269751300
def cert13421 : SearchTree := .node [(11, .node []), (13, .node []), (23, .node [])]
theorem tree13421 : Closed state13421 := by
  apply closeTree state13421 [] cert13421
  · simp
  · decide
def state13435 := stateFrom [13, 2, 3, 0] 672138250 269101060
def cert13435 : SearchTree := .node [(12, .node [])]
theorem tree13435 : Closed state13435 := by
  apply closeTree state13435 [] cert13435
  · simp
  · decide
def state13452 := stateFrom [14, 2, 3, 0] 671614986 268783620
def cert13452 : SearchTree := .node [(13, .node []), (17, .node [])]
theorem tree13452 : Closed state13452 := by
  apply closeTree state13452 [] cert13452
  · simp
  · decide
def state13466 := stateFrom [15, 2, 3, 0] 671354890 268607492
def cert13466 : SearchTree := .node [(14, .node [])]
theorem tree13466 : Closed state13466 := by
  apply closeTree state13466 [] cert13466
  · simp
  · decide
def state13490 := stateFrom [16, 2, 3, 0] 671227914 268517380
def cert13490 : SearchTree := .node [(15, .node []), (19, .node [])]
theorem tree13490 : Closed state13490 := by
  apply closeTree state13490 [] cert13490
  · simp
  · decide
def state13523 := stateFrom [17, 2, 3, 0] 671170570 268607492
def cert13523 : SearchTree := .node [(5, .node []), (18, .node []), (20, .node [])]
theorem tree13523 : Closed state13523 := by
  apply closeTree state13523 [] cert13523
  · simp
  · decide
def state13558 := stateFrom [18, 2, 3, 0] 671121418 268783620
def cert13558 : SearchTree := .node [(5, .node []), (17, .node []), (19, .node []), (21, .node [])]
theorem tree13558 : Closed state13558 := by
  apply closeTree state13558 [] cert13558
  · simp
  · decide
def state13589 := stateFrom [19, 2, 3, 0] 671170570 269101060
def cert13589 : SearchTree := .node [(5, .node [(20, .node [])]), (18, .node []), (20, .node [])]
theorem tree13589 : Closed state13589 := by
  apply closeTree state13589 [] cert13589
  · simp
  · decide
def state13610 := stateFrom [20, 2, 3, 0] 671227914 269751300
def cert13610 : SearchTree := .node [(5, .node []), (19, .node [])]
theorem tree13610 : Closed state13610 := by
  apply closeTree state13610 [] cert13610
  · simp
  · decide
def state13626 := stateFrom [21, 2, 3, 0] 671354890 271059460
def cert13626 : SearchTree := .node [(20, .node [])]
theorem tree13626 : Closed state13626 := by
  apply closeTree state13626 [] cert13626
  · simp
  · decide
def state13645 := stateFrom [22, 2, 3, 0] 671614986 273679620
def cert13645 : SearchTree := .node [(13, .node []), (21, .node []), (23, .node [])]
theorem tree13645 : Closed state13645 := by
  apply closeTree state13645 [] cert13645
  · simp
  · decide
def state13657 := stateFrom [23, 2, 3, 0] 672138250 278921860
def cert13657 : SearchTree := .node [(22, .node [])]
theorem tree13657 : Closed state13657 := by
  apply closeTree state13657 [] cert13657
  · simp
  · decide
end E34C.Sorted30

namespace E34C.Sorted30
set_option maxRecDepth 10000
def state13670 := stateFrom [24, 2, 3, 0] 673186314 289407300
def cert13670 : SearchTree := .node [(23, .node []), (28, .node [])]
theorem tree13670 : Closed state13670 := by
  apply closeTree state13670 [] cert13670
  · simp
  · decide
def state13683 := stateFrom [25, 2, 3, 0] 675283210 310378660
def cert13683 : SearchTree := .node [(24, .node []), (28, .node [])]
theorem tree13683 : Closed state13683 := by
  apply closeTree state13683 [] cert13683
  · simp
  · decide
def state13695 := stateFrom [26, 2, 3, 0] 679477386 352321620
def cert13695 : SearchTree := .node [(25, .node [])]
theorem tree13695 : Closed state13695 := by
  apply closeTree state13695 [] cert13695
  · simp
  · decide
def state13718 := stateFrom [28, 2, 3, 0] 704643114 335544340
def cert13718 : SearchTree := .node [(7, .node [])]
theorem tree13718 : Closed state13718 := by
  apply closeTree state13718 [] cert13718
  · simp
  · decide
def state13719 := stateFrom [2, 3, 0] 671088650 268435460
def cert13719 : SearchTree := .node [(4, .hole 0), (6, .node [(5, .node []), (7, .node []), (9, .node []), (19, .node [])]), (7, .node [(8, .node [])]), (8, .hole 1), (9, .hole 2), (10, .hole 3), (11, .hole 4), (12, .hole 5), (13, .hole 6), (14, .hole 7), (15, .hole 8), (16, .hole 9), (17, .hole 10), (18, .hole 11), (19, .hole 12), (20, .hole 13), (21, .hole 14), (22, .hole 15), (23, .hole 16), (24, .hole 17), (25, .hole 18), (26, .hole 19), (28, .hole 20)]
theorem tree13719 : Closed state13719 := by
  apply closeTree state13719 [state13256, state13336, state13365, state13380, state13397, state13421, state13435, state13452, state13466, state13490, state13523, state13558, state13589, state13610, state13626, state13645, state13657, state13670, state13683, state13695, state13718] cert13719
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree13256
    · exact tree13336
    · exact tree13365
    · exact tree13380
    · exact tree13397
    · exact tree13421
    · exact tree13435
    · exact tree13452
    · exact tree13466
    · exact tree13490
    · exact tree13523
    · exact tree13558
    · exact tree13589
    · exact tree13610
    · exact tree13626
    · exact tree13645
    · exact tree13657
    · exact tree13670
    · exact tree13683
    · exact tree13695
    · exact tree13718
  · decide
def state13775 := stateFrom [6, 4, 3, 0] 671088650 352321620
def cert13775 : SearchTree := .node [(5, .node [(20, .node [(15, .node []), (16, .node [])])]), (7, .node []), (9, .node []), (19, .node []), (20, .node [])]
theorem tree13775 : Closed state13775 := by
  apply closeTree state13775 [] cert13775
  · simp
  · decide
def state13819 := stateFrom [8, 4, 3, 0] 704643114 71303440
def cert13819 : SearchTree := .node [(7, .node [(9, .node [(27, .node [(24, .node []), (26, .node [])])]), (10, .node [])]), (9, .node []), (10, .node [])]
theorem tree13819 : Closed state13819 := by
  apply closeTree state13819 [] cert13819
  · simp
  · decide
def state13880 := stateFrom [11, 4, 3, 0] 675283210 76023952
def cert13880 : SearchTree := .node [(26, .node [])]
theorem tree13880 : Closed state13880 := by
  apply closeTree state13880 [] cert13880
  · simp
  · decide
def state13897 := stateFrom [12, 4, 3, 0] 673186314 71569680
def cert13897 : SearchTree := .node [(13, .node [])]
theorem tree13897 : Closed state13897 := by
  apply closeTree state13897 [] cert13897
  · simp
  · decide
def state13911 := stateFrom [13, 4, 3, 0] 672138250 69345808
def cert13911 : SearchTree := .node [(14, .node [])]
theorem tree13911 : Closed state13911 := by
  apply closeTree state13911 [] cert13911
  · simp
  · decide
def state13922 := stateFrom [14, 4, 3, 0] 671614986 68240400
def cert13922 : SearchTree := .node []
theorem tree13922 : Closed state13922 := by
  apply closeTree state13922 [] cert13922
  · simp
  · decide
def state13935 := stateFrom [15, 4, 3, 0] 671354890 67667984
def cert13935 : SearchTree := .node [(16, .node [])]
theorem tree13935 : Closed state13935 := by
  apply closeTree state13935 [] cert13935
  · simp
  · decide
def state13951 := stateFrom [16, 4, 3, 0] 671227914 67457040
def cert13951 : SearchTree := .node [(19, .node [])]
theorem tree13951 : Closed state13951 := by
  apply closeTree state13951 [] cert13951
  · simp
  · decide
def state13991 := stateFrom [17, 4, 3, 0] 671170570 67248144
def cert13991 : SearchTree := .node [(5, .node [(20, .node [])]), (18, .node [(20, .node [(29, .node [])])]), (20, .node [])]
theorem tree13991 : Closed state13991 := by
  apply closeTree state13991 [] cert13991
  · simp
  · decide
def state14020 := stateFrom [18, 4, 3, 0] 671121418 67457040
def cert14020 : SearchTree := .node [(5, .node []), (7, .node []), (19, .node []), (21, .node [])]
theorem tree14020 : Closed state14020 := by
  apply closeTree state14020 [] cert14020
  · simp
  · decide
def state14058 := stateFrom [18, 19, 4, 3, 0] 671170570 67934224
def cert14058 : SearchTree := .node [(20, .node [(14, .node [(13, .node [])]), (29, .node [])])]
theorem tree14058 : Closed state14058 := by
  apply closeTree state14058 [] cert14058
  · simp
  · decide
def state14067 := stateFrom [19, 4, 3, 0] 671170570 67667984
def cert14067 : SearchTree := .node [(5, .node [(18, .node [(14, .node [(28, .node [])]), (29, .node [])])]), (18, .hole 0), (20, .node [])]
theorem tree14067 : Closed state14067 := by
  apply closeTree state14067 [state14058] cert14067
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree14058
  · decide
def state14098 := stateFrom [20, 4, 3, 0] 671227914 68240400
def cert14098 : SearchTree := .node [(5, .node []), (7, .node []), (19, .node []), (21, .node [])]
theorem tree14098 : Closed state14098 := by
  apply closeTree state14098 [] cert14098
  · simp
  · decide
def state14113 := stateFrom [21, 4, 3, 0] 671354890 69345808
def cert14113 : SearchTree := .node []
theorem tree14113 : Closed state14113 := by
  apply closeTree state14113 [] cert14113
  · simp
  · decide
def state14132 := stateFrom [22, 4, 3, 0] 671614986 71569680
def cert14132 : SearchTree := .node [(7, .node []), (23, .node [])]
theorem tree14132 : Closed state14132 := by
  apply closeTree state14132 [] cert14132
  · simp
  · decide
def state14144 := stateFrom [23, 4, 3, 0] 672138250 76023952
def cert14144 : SearchTree := .node [(24, .node [])]
theorem tree14144 : Closed state14144 := by
  apply closeTree state14144 [] cert14144
  · simp
  · decide
def state14156 := stateFrom [24, 4, 3, 0] 673186314 84935760
def cert14156 : SearchTree := .node [(25, .node [])]
theorem tree14156 : Closed state14156 := by
  apply closeTree state14156 [] cert14156
  · simp
  · decide
def state14168 := stateFrom [25, 4, 3, 0] 675283210 102761008
def cert14168 : SearchTree := .node [(26, .node [])]
theorem tree14168 : Closed state14168 := by
  apply closeTree state14168 [] cert14168
  · simp
  · decide
def state14186 := stateFrom [26, 4, 3, 0] 679477386 71303440
def cert14186 : SearchTree := .node [(11, .node [])]
theorem tree14186 : Closed state14186 := by
  apply closeTree state14186 [] cert14186
  · simp
  · decide
def state14199 := stateFrom [28, 4, 3, 0] 704643114 352321620
def cert14199 : SearchTree := .node []
theorem tree14199 : Closed state14199 := by
  apply closeTree state14199 [] cert14199
  · simp
  · decide
def state14200 := stateFrom [4, 3, 0] 671088650 67108880
def cert14200 : SearchTree := .node [(6, .hole 0), (8, .hole 1), (9, .node [(7, .node [(10, .node [(29, .node [(26, .node [])])])]), (10, .node [])]), (10, .node [(11, .node [])]), (11, .hole 2), (12, .hole 3), (13, .hole 4), (14, .hole 5), (15, .hole 6), (16, .hole 7), (17, .hole 8), (18, .hole 9), (19, .hole 10), (20, .hole 11), (21, .hole 12), (22, .hole 13), (23, .hole 14), (24, .hole 15), (25, .hole 16), (26, .hole 17), (28, .hole 18)]
theorem tree14200 : Closed state14200 := by
  apply closeTree state14200 [state13775, state13819, state13880, state13897, state13911, state13922, state13935, state13951, state13991, state14020, state14067, state14098, state14113, state14132, state14144, state14156, state14168, state14186, state14199] cert14200
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree13775
    · exact tree13819
    · exact tree13880
    · exact tree13897
    · exact tree13911
    · exact tree13922
    · exact tree13935
    · exact tree13951
    · exact tree13991
    · exact tree14020
    · exact tree14067
    · exact tree14098
    · exact tree14113
    · exact tree14132
    · exact tree14144
    · exact tree14156
    · exact tree14168
    · exact tree14186
    · exact tree14199
  · decide
def state14273 := stateFrom [11, 9, 5, 3, 0] 419430476 107481904
def cert14273 : SearchTree := .node []
theorem tree14273 : Closed state14273 := by
  apply closeTree state14273 [] cert14273
  · simp
  · decide
def state14283 := stateFrom [9, 5, 3, 0] 419430476 102761008
def cert14283 : SearchTree := .node [(7, .node [(8, .node [(28, .node [(25, .node []), (26, .node [])])])]), (8, .node [(11, .node [(28, .node [])])]), (11, .hole 0)]
theorem tree14283 : Closed state14283 := by
  apply closeTree state14283 [state14273] cert14283
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree14273
  · decide
def state14328 := stateFrom [11, 5, 3, 0] 406847756 50858080
def cert14328 : SearchTree := .node [(13, .node [])]
theorem tree14328 : Closed state14328 := by
  apply closeTree state14328 [] cert14328
  · simp
  · decide
def state14345 := stateFrom [12, 5, 3, 0] 404750860 42209440
def cert14345 : SearchTree := .node [(14, .node [])]
theorem tree14345 : Closed state14345 := by
  apply closeTree state14345 [] cert14345
  · simp
  · decide
def state14359 := stateFrom [13, 5, 3, 0] 403702796 37888288
def cert14359 : SearchTree := .node [(15, .node [])]
theorem tree14359 : Closed state14359 := by
  apply closeTree state14359 [] cert14359
  · simp
  · decide
def state14374 := stateFrom [14, 5, 3, 0] 403179532 35734048
def cert14374 : SearchTree := .node [(16, .node [])]
theorem tree14374 : Closed state14374 := by
  apply closeTree state14374 [] cert14374
  · simp
  · decide
def state14394 := stateFrom [15, 5, 3, 0] 402919436 34636832
def cert14394 : SearchTree := .node [(13, .node []), (17, .node []), (23, .node [])]
theorem tree14394 : Closed state14394 := by
  apply closeTree state14394 [] cert14394
  · simp
  · decide
def state14408 := stateFrom [16, 5, 3, 0] 402792460 34162720
def cert14408 : SearchTree := .node [(18, .node [])]
theorem tree14408 : Closed state14408 := by
  apply closeTree state14408 [] cert14408
  · simp
  · decide
def state14422 := stateFrom [17, 5, 3, 0] 402735116 33959968
def cert14422 : SearchTree := .node [(20, .node [])]
theorem tree14422 : Closed state14422 := by
  apply closeTree state14422 [] cert14422
  · simp
  · decide
end E34C.Sorted30
