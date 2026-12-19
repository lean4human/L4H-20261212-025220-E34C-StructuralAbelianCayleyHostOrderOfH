import Sorted33Compact16Bundle

namespace E34C.Sorted33
set_option maxRecDepth 10000
def state10976 := stateFrom [29, 13, 1, 0] 4565504034 538124304
def cert10976 : SearchTree := .node [(8, .node []), (18, .node [(24, .node [(11, .node [])])]), (24, .node [])]
theorem tree10976 : Closed state10976 := by
  apply closeTree state10976 [] cert10976
  · simp
  · decide
def state11000 := stateFrom [30, 13, 1, 0] 4833939474 1074995208
def cert11000 : SearchTree := .node [(9, .node []), (18, .node []), (25, .node []), (31, .node [])]
theorem tree11000 : Closed state11000 := by
  apply closeTree state11000 [] cert11000
  · simp
  · decide
def state11038 := stateFrom [27, 25, 19, 31, 13, 1, 0] 5505028170 2803688340
def cert11038 : SearchTree := .node [(15, .node [])]
theorem tree11038 : Closed state11038 := by
  apply closeTree state11038 [] cert11038
  · simp
  · decide
def state11039 := stateFrom [25, 19, 31, 13, 1, 0] 5505028170 2199708420
def cert11039 : SearchTree := .node [(3, .node [(9, .node []), (15, .node [])]), (6, .node []), (21, .node [(9, .node []), (15, .node [])]), (27, .hole 0)]
theorem tree11039 : Closed state11039 := by
  apply closeTree state11039 [state11038] cert11039
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree11038
  · decide
def state11040 := stateFrom [19, 31, 13, 1, 0] 5505028170 2149376004
def cert11040 : SearchTree := .node [(25, .hole 0)]
theorem tree11040 : Closed state11040 := by
  apply closeTree state11040 [state11039] cert11040
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree11039
  · decide
def state11045 := stateFrom [31, 13, 1, 0] 5370810378 2148835332
def cert11045 : SearchTree := .node [(10, .node []), (14, .node []), (19, .hole 0), (25, .node [])]
theorem tree11045 : Closed state11045 := by
  apply closeTree state11045 [state11040] cert11045
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree11040
  · decide
def state11046 := stateFrom [13, 1, 0] 4297068546 1056768
def cert11046 : SearchTree := .node [(15, .node [(3, .node []), (16, .node []), (25, .node []), (27, .node []), (29, .node [])]), (16, .hole 0), (18, .hole 1), (19, .hole 2), (20, .hole 3), (22, .hole 4), (23, .hole 5), (24, .hole 6), (26, .hole 7), (27, .hole 8), (28, .hole 9), (29, .hole 10), (30, .hole 11), (31, .hole 12)]
theorem tree11046 : Closed state11046 := by
  apply closeTree state11046 [state10539, state10580, state10607, state10633, state10709, state10783, state10819, state10877, state10915, state10945, state10976, state11000, state11045] cert11046
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree10539
    · exact tree10580
    · exact tree10607
    · exact tree10633
    · exact tree10709
    · exact tree10783
    · exact tree10819
    · exact tree10877
    · exact tree10915
    · exact tree10945
    · exact tree10976
    · exact tree11000
    · exact tree11045
  · decide
def state11100 := stateFrom [18, 14, 1, 0] 4296220674 537706512
def cert11100 : SearchTree := .node [(15, .node []), (19, .node []), (30, .node [(31, .node [])]), (31, .node [])]
theorem tree11100 : Closed state11100 := by
  apply closeTree state11100 [] cert11100
  · simp
  · decide
def state11128 := stateFrom [19, 14, 1, 0] 4296318978 268976160
def cert11128 : SearchTree := .node [(4, .node []), (17, .node []), (27, .node []), (29, .node [])]
theorem tree11128 : Closed state11128 := by
  apply closeTree state11128 [] cert11128
  · simp
  · decide
def state11193 := stateFrom [22, 21, 14, 1, 0] 4329578754 73947264
def cert11193 : SearchTree := .node []
theorem tree11193 : Closed state11193 := by
  apply closeTree state11193 [] cert11193
  · simp
  · decide
def state11195 := stateFrom [23, 21, 14, 1, 0] 6460285446 82336896
def cert11195 : SearchTree := .node []
theorem tree11195 : Closed state11195 := by
  apply closeTree state11195 [] cert11195
  · simp
  · decide
def state11198 := stateFrom [29, 21, 14, 1, 0] 4329873666 875057328
def cert11198 : SearchTree := .node []
theorem tree11198 : Closed state11198 := by
  apply closeTree state11198 [] cert11198
  · simp
  · decide
def state11200 := stateFrom [31, 21, 14, 1, 0] 4304610306 3290976396
def cert11200 : SearchTree := .node []
theorem tree11200 : Closed state11200 := by
  apply closeTree state11200 [] cert11200
  · simp
  · decide
def state11201 := stateFrom [21, 14, 1, 0] 4296024066 69750912
def cert11201 : SearchTree := .node [(3, .node []), (4, .node []), (6, .node []), (8, .node []), (12, .node []), (15, .node []), (17, .node []), (18, .node []), (22, .hole 0), (23, .hole 1), (29, .hole 2), (31, .hole 3)]
theorem tree11201 : Closed state11201 := by
  apply closeTree state11201 [state11193, state11195, state11198, state11200] cert11201
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree11193
    · exact tree11195
    · exact tree11198
    · exact tree11200
  · decide
def state11241 := stateFrom [22, 14, 1, 0] 4298125314 38291712
def cert11241 : SearchTree := .node [(9, .node []), (10, .node []), (15, .node []), (18, .node []), (23, .node []), (26, .node []), (27, .node [])]
theorem tree11241 : Closed state11241 := by
  apply closeTree state11241 [] cert11241
  · simp
  · decide
def state11316 := stateFrom [16, 25, 14, 1, 0] 6460285446 38783232
def cert11316 : SearchTree := .node []
theorem tree11316 : Closed state11316 := by
  apply closeTree state11316 [] cert11316
  · simp
  · decide
def state11322 := stateFrom [23, 25, 14, 1, 0] 6460285446 46681344
def cert11322 : SearchTree := .node []
theorem tree11322 : Closed state11322 := by
  apply closeTree state11322 [] cert11322
  · simp
  · decide
def state11325 := stateFrom [26, 25, 14, 1, 0] 4314903042 105400704
def cert11325 : SearchTree := .node []
theorem tree11325 : Closed state11325 := by
  apply closeTree state11325 [] cert11325
  · simp
  · decide
def state11326 := stateFrom [27, 25, 14, 1, 0] 6460285446 239618496
def cert11326 : SearchTree := .node []
theorem tree11326 : Closed state11326 := by
  apply closeTree state11326 [] cert11326
  · simp
  · decide
def state11329 := stateFrom [25, 14, 1, 0] 4312801794 38291712
def cert11329 : SearchTree := .node [(4, .node []), (5, .node [(15, .node []), (26, .node [(9, .node [(30, .node [])])])]), (12, .node []), (15, .node []), (16, .hole 0), (23, .hole 1), (26, .hole 2), (27, .hole 3)]
theorem tree11329 : Closed state11329 := by
  apply closeTree state11329 [state11316, state11322, state11325, state11326] cert11329
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree11316
    · exact tree11322
    · exact tree11325
    · exact tree11326
  · decide
def state11363 := stateFrom [26, 14, 1, 0] 4329578754 69750912
def cert11363 : SearchTree := .node [(6, .node []), (15, .node []), (18, .node []), (22, .node []), (27, .node [])]
theorem tree11363 : Closed state11363 := by
  apply closeTree state11363 [] cert11363
  · simp
  · decide
def state11403 := stateFrom [28, 14, 1, 0] 4430241858 268976160
def cert11403 : SearchTree := .node [(8, .node []), (15, .node [(22, .node [])]), (22, .node []), (29, .node [])]
theorem tree11403 : Closed state11403 := by
  apply closeTree state11403 [] cert11403
  · simp
  · decide
def state11431 := stateFrom [29, 14, 1, 0] 4564459554 537706512
def cert11431 : SearchTree := .node [(9, .node []), (16, .node []), (19, .node []), (30, .node [])]
theorem tree11431 : Closed state11431 := by
  apply closeTree state11431 [] cert11431
  · simp
  · decide
def state11451 := stateFrom [30, 14, 1, 0] 4832894994 1074479112
def cert11451 : SearchTree := .node [(10, .node []), (18, .node []), (22, .node []), (26, .node [])]
theorem tree11451 : Closed state11451 := by
  apply closeTree state11451 [] cert11451
  · simp
  · decide
def state11474 := stateFrom [31, 14, 1, 0] 5369765898 2148220932
def cert11474 : SearchTree := .node [(11, .node []), (18, .node []), (27, .node [])]
theorem tree11474 : Closed state11474 := by
  apply closeTree state11474 [] cert11474
  · simp
  · decide
def state11475 := stateFrom [14, 1, 0] 4296024066 540672
def cert11475 : SearchTree := .node [(16, .node [(3, .node []), (17, .node []), (29, .node [])]), (18, .hole 0), (19, .hole 1), (21, .hole 2), (22, .hole 3), (23, .node [(3, .node []), (25, .node [])]), (25, .hole 4), (26, .hole 5), (28, .hole 6), (29, .hole 7), (30, .hole 8), (31, .hole 9)]
theorem tree11475 : Closed state11475 := by
  apply closeTree state11475 [state11100, state11128, state11201, state11241, state11329, state11363, state11403, state11431, state11451, state11474] cert11475
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree11100
    · exact tree11128
    · exact tree11201
    · exact tree11241
    · exact tree11329
    · exact tree11363
    · exact tree11403
    · exact tree11431
    · exact tree11451
    · exact tree11474
  · decide
def state11542 := stateFrom [6, 20, 15, 1, 0] 4312285698 404004960
def cert11542 : SearchTree := .node [(16, .node []), (29, .node [(9, .node [(8, .node []), (18, .node [])]), (23, .node [(4, .node []), (13, .node [])])])]
theorem tree11542 : Closed state11542 := by
  apply closeTree state11542 [] cert11542
  · simp
  · decide
def state11579 := stateFrom [17, 20, 15, 1, 0] 7516733454 269983776
def cert11579 : SearchTree := .node [(18, .node [(30, .node [(28, .node [])])])]
theorem tree11579 : Closed state11579 := by
  apply closeTree state11579 [] cert11579
  · simp
  · decide
def state11594 := stateFrom [26, 20, 15, 1, 0] 4433922114 370450848
def cert11594 : SearchTree := .node []
theorem tree11594 : Closed state11594 := by
  apply closeTree state11594 [] cert11594
  · simp
  · decide
def state11595 := stateFrom [29, 20, 15, 1, 0] 4312285698 806658096
def cert11595 : SearchTree := .node []
theorem tree11595 : Closed state11595 := by
  apply closeTree state11595 [] cert11595
  · simp
  · decide
def state11596 := stateFrom [31, 20, 15, 1, 0] 4299900930 3491012652
def cert11596 : SearchTree := .node []
theorem tree11596 : Closed state11596 := by
  apply closeTree state11596 [] cert11596
  · simp
  · decide
end E34C.Sorted33

namespace E34C.Sorted33
set_option maxRecDepth 10000
def state11597 := stateFrom [20, 15, 1, 0] 4295507970 269787168
def cert11597 : SearchTree := .node [(3, .node []), (4, .node []), (6, .hole 0), (11, .node []), (13, .node []), (16, .node []), (17, .hole 1), (18, .node []), (21, .node []), (22, .node []), (26, .hole 2), (29, .hole 3), (31, .hole 4)]
theorem tree11597 : Closed state11597 := by
  apply closeTree state11597 [state11542, state11579, state11594, state11595, state11596] cert11597
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree11542
    · exact tree11579
    · exact tree11594
    · exact tree11595
    · exact tree11596
  · decide
def state11642 := stateFrom [21, 15, 1, 0] 4296564738 136613952
def cert11642 : SearchTree := .node [(7, .node []), (16, .node []), (18, .node []), (22, .node [(29, .node [])]), (28, .node [(29, .node [])]), (29, .node [])]
theorem tree11642 : Closed state11642 := by
  apply closeTree state11642 [] cert11642
  · simp
  · decide
def state11688 := stateFrom [23, 15, 1, 0] 4299704322 42239232
def cert11688 : SearchTree := .node [(4, .node []), (16, .node []), (26, .node [])]
theorem tree11688 : Closed state11688 := by
  apply closeTree state11688 [] cert11688
  · simp
  · decide
def state11748 := stateFrom [24, 15, 1, 0] 4303897602 17072640
def cert11748 : SearchTree := .node [(3, .node []), (5, .node [(25, .node [(13, .node [(3, .node [])])])]), (13, .node []), (16, .node []), (25, .node [])]
theorem tree11748 : Closed state11748 := by
  apply closeTree state11748 [] cert11748
  · simp
  · decide
def state11789 := stateFrom [25, 15, 1, 0] 4312285698 42239232
def cert11789 : SearchTree := .node [(6, .node []), (11, .node [(16, .node [])]), (16, .node []), (26, .node [])]
theorem tree11789 : Closed state11789 := by
  apply closeTree state11789 [] cert11789
  · simp
  · decide
def state11821 := stateFrom [26, 15, 1, 0] 4329062658 71600256
def cert11821 : SearchTree := .node [(7, .node []), (12, .node []), (23, .node [])]
theorem tree11821 : Closed state11821 := by
  apply closeTree state11821 [] cert11821
  · simp
  · decide
def state11848 := stateFrom [27, 15, 1, 0] 4362616962 136613952
def cert11848 : SearchTree := .node [(13, .node []), (16, .node []), (22, .node []), (28, .node []), (29, .node [])]
theorem tree11848 : Closed state11848 := by
  apply closeTree state11848 [] cert11848
  · simp
  · decide
def state11903 := stateFrom [26, 22, 21, 28, 15, 1, 0] 4496834754 2993994036
def cert11903 : SearchTree := .node [(12, .node []), (25, .node [])]
theorem tree11903 : Closed state11903 := by
  apply closeTree state11903 [] cert11903
  · simp
  · decide
def state11915 := stateFrom [32, 22, 21, 28, 15, 1, 0] 4496834754 2969025588
def cert11915 : SearchTree := .node [(13, .node []), (25, .node [])]
theorem tree11915 : Closed state11915 := by
  apply closeTree state11915 [] cert11915
  · simp
  · decide
def state11916 := stateFrom [22, 21, 28, 15, 1, 0] 4496834754 276084768
def cert11916 : SearchTree := .node [(6, .node [(5, .node [(13, .node [])]), (12, .node []), (13, .node [])]), (19, .node [(12, .node []), (13, .node [])]), (26, .hole 0), (32, .hole 1)]
theorem tree11916 : Closed state11916 := by
  apply closeTree state11916 [state11903, state11915] cert11916
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree11903
    · exact tree11915
  · decide
def state11919 := stateFrom [21, 28, 15, 1, 0] 4496834754 271888416
def cert11919 : SearchTree := .node [(22, .hole 0)]
theorem tree11919 : Closed state11919 := by
  apply closeTree state11919 [state11916] cert11919
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree11916
  · decide
def state11941 := stateFrom [29, 28, 15, 1, 0] 4429725762 806658096
def cert11941 : SearchTree := .node []
theorem tree11941 : Closed state11941 := by
  apply closeTree state11941 [] cert11941
  · simp
  · decide
def state11942 := stateFrom [28, 15, 1, 0] 4429725762 269787168
def cert11942 : SearchTree := .node [(5, .node []), (9, .node []), (16, .node []), (21, .hole 0), (22, .node [(29, .node [(6, .node [(13, .node [])]), (26, .node [])])]), (29, .hole 1)]
theorem tree11942 : Closed state11942 := by
  apply closeTree state11942 [state11919, state11941] cert11942
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree11919
    · exact tree11941
  · decide
def state11994 := stateFrom [26, 30, 15, 1, 0] 4836575250 1174700424
def cert11994 : SearchTree := .node []
theorem tree11994 : Closed state11994 := by
  apply closeTree state11994 [] cert11994
  · simp
  · decide
def state11996 := stateFrom [31, 30, 15, 1, 0] 4832575506 3221520396
def cert11996 : SearchTree := .node []
theorem tree11996 : Closed state11996 := by
  apply closeTree state11996 [] cert11996
  · simp
  · decide
def state11997 := stateFrom [30, 15, 1, 0] 4832378898 1074036744
def cert11997 : SearchTree := .node [(6, .node []), (11, .node [(16, .node [])]), (13, .node []), (16, .node []), (17, .node []), (23, .node []), (25, .node []), (26, .hole 0), (31, .hole 1)]
theorem tree11997 : Closed state11997 := by
  apply closeTree state11997 [state11994, state11996] cert11997
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree11994
    · exact tree11996
  · decide
def state12022 := stateFrom [31, 15, 1, 0] 5369249802 2147975172
def cert12022 : SearchTree := .node [(12, .node []), (18, .node []), (28, .node [])]
theorem tree12022 : Closed state12022 := by
  apply closeTree state12022 [] cert12022
  · simp
  · decide
def state12023 := stateFrom [15, 1, 0] 4295507970 294912
def cert12023 : SearchTree := .node [(18, .node [(4, .node []), (29, .node []), (31, .node [])]), (20, .hole 0), (21, .hole 1), (22, .node [(3, .node []), (9, .node []), (27, .node [])]), (23, .hole 2), (24, .hole 3), (25, .hole 4), (26, .hole 5), (27, .hole 6), (28, .hole 7), (30, .hole 8), (31, .hole 9)]
theorem tree12023 : Closed state12023 := by
  apply closeTree state12023 [state11597, state11642, state11688, state11748, state11789, state11821, state11848, state11942, state11997, state12022] cert12023
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree11597
    · exact tree11642
    · exact tree11688
    · exact tree11748
    · exact tree11789
    · exact tree11821
    · exact tree11848
    · exact tree11942
    · exact tree11997
    · exact tree12022
  · decide
def state12070 := stateFrom [7, 19, 16, 1, 0] 4314141186 1275805896
def cert12070 : SearchTree := .node [(31, .node [(9, .node [(27, .node [])]), (21, .node [(3, .node [])]), (24, .node [(3, .node [])])])]
theorem tree12070 : Closed state12070 := by
  apply closeTree state12070 [] cert12070
  · simp
  · decide
def state12075 := stateFrom [9, 19, 16, 1, 0] 4370760834 1124811528
def cert12075 : SearchTree := .node []
theorem tree12075 : Closed state12075 := by
  apply closeTree state12075 [] cert12075
  · simp
  · decide
def state12081 := stateFrom [12, 19, 16, 1, 0] 4899242130 1080776712
def cert12081 : SearchTree := .node []
theorem tree12081 : Closed state12081 := by
  apply closeTree state12081 [] cert12081
  · simp
  · decide
def state12085 := stateFrom [14, 19, 16, 1, 0] 6711181350 1075535880
def cert12085 : SearchTree := .node []
theorem tree12085 : Closed state12085 := by
  apply closeTree state12085 [] cert12085
  · simp
  · decide
def state12092 := stateFrom [17, 19, 16, 1, 0] 6442745862 1074479112
def cert12092 : SearchTree := .node []
theorem tree12092 : Closed state12092 := by
  apply closeTree state12092 [] cert12092
  · simp
  · decide
def state12097 := stateFrom [20, 19, 16, 1, 0] 4832133138 1075535880
def cert12097 : SearchTree := .node []
theorem tree12097 : Closed state12097 := by
  apply closeTree state12097 [] cert12097
  · simp
  · decide
def state12099 := stateFrom [21, 19, 16, 1, 0] 6711181350 1077637128
def cert12099 : SearchTree := .node []
theorem tree12099 : Closed state12099 := by
  apply closeTree state12099 [] cert12099
  · simp
  · decide
def state12102 := stateFrom [23, 19, 16, 1, 0] 4899242130 1087065096
def cert12102 : SearchTree := .node []
theorem tree12102 : Closed state12102 := by
  apply closeTree state12102 [] cert12102
  · simp
  · decide
def state12107 := stateFrom [27, 19, 16, 1, 0] 4333013250 1275805896
def cert12107 : SearchTree := .node []
theorem tree12107 : Closed state12107 := by
  apply closeTree state12107 [] cert12107
  · simp
  · decide
def state12109 := stateFrom [28, 19, 16, 1, 0] 4314141186 1477132392
def cert12109 : SearchTree := .node []
theorem tree12109 : Closed state12109 := by
  apply closeTree state12109 [] cert12109
  · simp
  · decide
def state12111 := stateFrom [31, 19, 16, 1, 0] 4297363458 3221962764
def cert12111 : SearchTree := .node []
theorem tree12111 : Closed state12111 := by
  apply closeTree state12111 [] cert12111
  · simp
  · decide
def state12112 := stateFrom [19, 16, 1, 0] 4295262210 1074479112
def cert12112 : SearchTree := .node [(4, .node [(31, .node [(6, .node [(24, .node [])]), (12, .node [(24, .node [])]), (21, .node [(9, .node [])])])]), (7, .hole 0), (9, .hole 1), (12, .hole 2), (14, .hole 3), (17, .hole 4), (20, .hole 5), (21, .hole 6), (23, .hole 7), (27, .hole 8), (28, .hole 9), (31, .hole 10)]
theorem tree12112 : Closed state12112 := by
  apply closeTree state12112 [state12070, state12075, state12081, state12085, state12092, state12097, state12099, state12102, state12107, state12109, state12111] cert12112
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree12070
    · exact tree12075
    · exact tree12081
    · exact tree12085
    · exact tree12092
    · exact tree12097
    · exact tree12099
    · exact tree12102
    · exact tree12107
    · exact tree12109
    · exact tree12111
  · decide
def state12169 := stateFrom [21, 16, 1, 0] 4296318978 270733344
def cert12169 : SearchTree := .node [(3, .node []), (31, .node [])]
theorem tree12169 : Closed state12169 := by
  apply closeTree state12169 [] cert12169
  · simp
  · decide
end E34C.Sorted33
