import Sorted28CompactBase

namespace E34C.Sorted28
set_option maxRecDepth 10000
def state84 := stateFrom [6, 2, 1, 0] 142606370 88080468
def cert84 : SearchTree := .node [(7, .node []), (11, .node []), (18, .node []), (25, .node [])]
theorem tree84 : Closed state84 := by
  apply closeTree state84 [] cert84
  · simp
  · decide
def state121 := stateFrom [13, 7, 2, 1, 0] 138545218 77705380
def cert121 : SearchTree := .node [(24, .node [(11, .node [(5, .node [])]), (17, .node [(16, .node [])]), (22, .node [(5, .node [])])])]
theorem tree121 : Closed state121 := by
  apply closeTree state121 [] cert121
  · simp
  · decide
def state129 := stateFrom [7, 2, 1, 0] 138412098 77594788
def cert129 : SearchTree := .node [(3, .node []), (8, .node []), (13, .hole 0), (24, .node [])]
theorem tree129 : Closed state129 := by
  apply closeTree state129 [state121] cert129
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree121
  · decide
def state162 := stateFrom [8, 2, 1, 0] 136315010 72352068
def cert162 : SearchTree := .node [(3, .node []), (5, .node []), (9, .node [(23, .node [])]), (23, .node [])]
theorem tree162 : Closed state162 := by
  apply closeTree state162 [] cert162
  · simp
  · decide
def state187 := stateFrom [9, 2, 1, 0] 135266562 69730948
def cert187 : SearchTree := .node [(3, .node []), (10, .node []), (17, .node []), (22, .node [])]
theorem tree187 : Closed state187 := by
  apply closeTree state187 [] cert187
  · simp
  · decide
def state218 := stateFrom [10, 2, 1, 0] 134742530 68420868
def cert218 : SearchTree := .node [(3, .node []), (6, .node []), (11, .node []), (21, .node [])]
theorem tree218 : Closed state218 := by
  apply closeTree state218 [] cert218
  · simp
  · decide
def state241 := stateFrom [11, 2, 1, 0] 134480898 67766788
def cert241 : SearchTree := .node [(3, .node []), (12, .node [])]
theorem tree241 : Closed state241 := by
  apply closeTree state241 [] cert241
  · simp
  · decide
def state268 := stateFrom [12, 2, 1, 0] 134350850 67441668
def cert268 : SearchTree := .node [(3, .node []), (7, .node []), (13, .node []), (19, .node []), (21, .node [])]
theorem tree268 : Closed state268 := by
  apply closeTree state268 [] cert268
  · simp
  · decide
def state292 := stateFrom [13, 2, 1, 0] 134287362 67282948
def cert292 : SearchTree := .node [(3, .node []), (14, .node []), (18, .node [])]
theorem tree292 : Closed state292 := by
  apply closeTree state292 [] cert292
  · simp
  · decide
def state322 := stateFrom [14, 2, 1, 0] 134258690 67194884
def cert322 : SearchTree := .node [(3, .node []), (8, .node []), (17, .node []), (22, .node [])]
theorem tree322 : Closed state322 := by
  apply closeTree state322 [] cert322
  · simp
  · decide
def state377 := stateFrom [15, 2, 1, 0] 134234114 67149828
def cert377 : SearchTree := .node [(3, .node []), (9, .node [(16, .node [])]), (16, .node [(23, .node [])]), (18, .node []), (23, .node [])]
theorem tree377 : Closed state377 := by
  apply closeTree state377 [] cert377
  · simp
  · decide
def state413 := stateFrom [16, 2, 1, 0] 134258690 67194884
def cert413 : SearchTree := .node [(3, .node []), (9, .node []), (17, .node []), (23, .node [])]
theorem tree413 : Closed state413 := by
  apply closeTree state413 [] cert413
  · simp
  · decide
def state450 := stateFrom [17, 2, 1, 0] 134287362 67282948
def cert450 : SearchTree := .node [(3, .node []), (5, .node []), (14, .node []), (18, .node [])]
theorem tree450 : Closed state450 := by
  apply closeTree state450 [] cert450
  · simp
  · decide
def state480 := stateFrom [18, 2, 1, 0] 134350850 67441668
def cert480 : SearchTree := .node [(3, .node []), (7, .node []), (10, .node []), (13, .node []), (19, .node []), (24, .node [])]
theorem tree480 : Closed state480 := by
  apply closeTree state480 [] cert480
  · simp
  · decide
def state510 := stateFrom [19, 2, 1, 0] 134480898 67766788
def cert510 : SearchTree := .node [(3, .node []), (9, .node []), (12, .node []), (20, .node [])]
theorem tree510 : Closed state510 := by
  apply closeTree state510 [] cert510
  · simp
  · decide
def state537 := stateFrom [20, 2, 1, 0] 134742530 68420868
def cert537 : SearchTree := .node [(3, .node []), (11, .node []), (21, .node []), (25, .node [])]
theorem tree537 : Closed state537 := by
  apply closeTree state537 [] cert537
  · simp
  · decide
def state560 := stateFrom [21, 2, 1, 0] 135266562 69730948
def cert560 : SearchTree := .node [(3, .node []), (10, .node []), (22, .node [])]
theorem tree560 : Closed state560 := by
  apply closeTree state560 [] cert560
  · simp
  · decide
def state585 := stateFrom [22, 2, 1, 0] 136315010 72352068
def cert585 : SearchTree := .node [(3, .node []), (9, .node [(23, .node [])]), (23, .node []), (26, .node [])]
theorem tree585 : Closed state585 := by
  apply closeTree state585 [] cert585
  · simp
  · decide
def state608 := stateFrom [23, 2, 1, 0] 138412098 77594788
def cert608 : SearchTree := .node [(3, .node []), (8, .node []), (17, .node []), (24, .node [])]
theorem tree608 : Closed state608 := by
  apply closeTree state608 [] cert608
  · simp
  · decide
def state633 := stateFrom [24, 2, 1, 0] 142606370 88080468
def cert633 : SearchTree := .node [(3, .node []), (7, .node []), (13, .node []), (19, .node []), (25, .node [])]
theorem tree633 : Closed state633 := by
  apply closeTree state633 [] cert633
  · simp
  · decide
def state662 := stateFrom [25, 2, 1, 0] 150994962 109051948
def cert662 : SearchTree := .node [(3, .node []), (6, .node []), (26, .node [])]
theorem tree662 : Closed state662 := by
  apply closeTree state662 [] cert662
  · simp
  · decide
def state689 := stateFrom [26, 2, 1, 0] 167772170 83886100
def cert689 : SearchTree := .node [(5, .node []), (14, .node []), (23, .node [])]
theorem tree689 : Closed state689 := by
  apply closeTree state689 [] cert689
  · simp
  · decide
def state690 := stateFrom [2, 1, 0] 134217730 67108868
def cert690 : SearchTree := .node [(4, .node [(5, .node []), (7, .node []), (17, .node [])]), (5, .node [(6, .node []), (26, .node [])]), (6, .hole 0), (7, .hole 1), (8, .hole 2), (9, .hole 3), (10, .hole 4), (11, .hole 5), (12, .hole 6), (13, .hole 7), (14, .hole 8), (15, .hole 9), (16, .hole 10), (17, .hole 11), (18, .hole 12), (19, .hole 13), (20, .hole 14), (21, .hole 15), (22, .hole 16), (23, .hole 17), (24, .hole 18), (25, .hole 19), (26, .hole 20)]
theorem tree690 : Closed state690 := by
  apply closeTree state690 [state84, state129, state162, state187, state218, state241, state268, state292, state322, state377, state413, state450, state480, state510, state537, state560, state585, state608, state633, state662, state689] cert690
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree84
    · exact tree129
    · exact tree162
    · exact tree187
    · exact tree218
    · exact tree241
    · exact tree268
    · exact tree292
    · exact tree322
    · exact tree377
    · exact tree413
    · exact tree450
    · exact tree480
    · exact tree510
    · exact tree537
    · exact tree560
    · exact tree585
    · exact tree608
    · exact tree633
    · exact tree662
    · exact tree689
  · decide
def state760 := stateFrom [8, 3, 1, 0] 203423878 42991912
def cert760 : SearchTree := .node [(10, .node [])]
theorem tree760 : Closed state760 := by
  apply closeTree state760 [] cert760
  · simp
  · decide
def state772 := stateFrom [9, 3, 1, 0] 202375430 38273608
def cert772 : SearchTree := .node [(11, .node [])]
theorem tree772 : Closed state772 := by
  apply closeTree state772 [] cert772
  · simp
  · decide
end E34C.Sorted28

namespace E34C.Sorted28
set_option maxRecDepth 10000
def state785 := stateFrom [10, 3, 1, 0] 201851398 35914888
def cert785 : SearchTree := .node [(12, .node [])]
theorem tree785 : Closed state785 := by
  apply closeTree state785 [] cert785
  · simp
  · decide
def state804 := stateFrom [11, 3, 1, 0] 201589766 34736392
def cert804 : SearchTree := .node [(12, .node [(21, .node [])]), (13, .node []), (21, .node [])]
theorem tree804 : Closed state804 := by
  apply closeTree state804 [] cert804
  · simp
  · decide
def state814 := stateFrom [12, 3, 1, 0] 201459718 34148872
def cert814 : SearchTree := .node [(14, .node [])]
theorem tree814 : Closed state814 := by
  apply closeTree state814 [] cert814
  · simp
  · decide
def state830 := stateFrom [13, 3, 1, 0] 201396230 33858568
def cert830 : SearchTree := .node [(15, .node [])]
theorem tree830 : Closed state830 := by
  apply closeTree state830 [] cert830
  · simp
  · decide
def state842 := stateFrom [14, 3, 1, 0] 201367558 33703944
def cert842 : SearchTree := .node []
theorem tree842 : Closed state842 := by
  apply closeTree state842 [] cert842
  · simp
  · decide
def state864 := stateFrom [15, 3, 1, 0] 201342982 33665032
def cert864 : SearchTree := .node [(4, .node []), (17, .node [])]
theorem tree864 : Closed state864 := by
  apply closeTree state864 [] cert864
  · simp
  · decide
def state909 := stateFrom [19, 17, 3, 1, 0] 201396230 34491912
def cert909 : SearchTree := .node []
theorem tree909 : Closed state909 := by
  apply closeTree state909 [] cert909
  · simp
  · decide
def state914 := stateFrom [17, 3, 1, 0] 201396230 33703944
def cert914 : SearchTree := .node [(4, .node [(5, .node []), (19, .node [])]), (5, .node [(18, .node [])]), (15, .node []), (18, .node [(19, .node [])]), (19, .hole 0)]
theorem tree914 : Closed state914 := by
  apply closeTree state914 [state909] cert914
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree909
  · decide
def state927 := stateFrom [18, 3, 1, 0] 201459718 33858568
def cert927 : SearchTree := .node [(4, .node []), (20, .node [])]
theorem tree927 : Closed state927 := by
  apply closeTree state927 [] cert927
  · simp
  · decide
def state939 := stateFrom [19, 3, 1, 0] 201589766 34148872
def cert939 : SearchTree := .node [(21, .node [])]
theorem tree939 : Closed state939 := by
  apply closeTree state939 [] cert939
  · simp
  · decide
def state959 := stateFrom [20, 3, 1, 0] 201851398 34736392
def cert959 : SearchTree := .node [(21, .node [(22, .node [(9, .node [])])]), (22, .node [])]
theorem tree959 : Closed state959 := by
  apply closeTree state959 [] cert959
  · simp
  · decide
def state969 := stateFrom [21, 3, 1, 0] 202375430 35914888
def cert969 : SearchTree := .node [(12, .node []), (23, .node [])]
theorem tree969 : Closed state969 := by
  apply closeTree state969 [] cert969
  · simp
  · decide
def state980 := stateFrom [22, 3, 1, 0] 203423878 38273608
def cert980 : SearchTree := .node [(24, .node [])]
theorem tree980 : Closed state980 := by
  apply closeTree state980 [] cert980
  · simp
  · decide
def state992 := stateFrom [23, 3, 1, 0] 205520966 42991912
def cert992 : SearchTree := .node [(25, .node [])]
theorem tree992 : Closed state992 := by
  apply closeTree state992 [] cert992
  · simp
  · decide
def state1004 := stateFrom [24, 3, 1, 0] 209715238 52428952
def cert1004 : SearchTree := .node []
theorem tree1004 : Closed state1004 := by
  apply closeTree state1004 [] cert1004
  · simp
  · decide
def state1017 := stateFrom [25, 3, 1, 0] 218103830 37748808
def cert1017 : SearchTree := .node []
theorem tree1017 : Closed state1017 := by
  apply closeTree state1017 [] cert1017
  · simp
  · decide
def state1018 := stateFrom [3, 1, 0] 201326598 33554440
def cert1018 : SearchTree := .node [(6, .node [(4, .node []), (7, .node [(8, .node [])]), (8, .node [])]), (7, .node [(5, .node []), (9, .node [])]), (8, .hole 0), (9, .hole 1), (10, .hole 2), (11, .hole 3), (12, .hole 4), (13, .hole 5), (14, .hole 6), (15, .hole 7), (17, .hole 8), (18, .hole 9), (19, .hole 10), (20, .hole 11), (21, .hole 12), (22, .hole 13), (23, .hole 14), (24, .hole 15), (25, .hole 16)]
theorem tree1018 : Closed state1018 := by
  apply closeTree state1018 [state760, state772, state785, state804, state814, state830, state842, state864, state914, state927, state939, state959, state969, state980, state992, state1004, state1017] cert1018
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree760
    · exact tree772
    · exact tree785
    · exact tree804
    · exact tree814
    · exact tree830
    · exact tree842
    · exact tree864
    · exact tree914
    · exact tree927
    · exact tree939
    · exact tree959
    · exact tree969
    · exact tree980
    · exact tree992
    · exact tree1004
    · exact tree1017
  · decide
def state1090 := stateFrom [10, 4, 1, 0] 168296970 21234768
def cert1090 : SearchTree := .node [(7, .node [])]
theorem tree1090 : Closed state1090 := by
  apply closeTree state1090 [] cert1090
  · simp
  · decide
def state1099 := stateFrom [11, 4, 1, 0] 168035338 19007632
def cert1099 : SearchTree := .node []
theorem tree1099 : Closed state1099 := by
  apply closeTree state1099 [] cert1099
  · simp
  · decide
def state1111 := stateFrom [12, 4, 1, 0] 167905290 17895696
def cert1111 : SearchTree := .node []
theorem tree1111 : Closed state1111 := by
  apply closeTree state1111 [] cert1111
  · simp
  · decide
def state1121 := stateFrom [13, 4, 1, 0] 167841802 17342992
def cert1121 : SearchTree := .node []
theorem tree1121 : Closed state1121 := by
  apply closeTree state1121 [] cert1121
  · simp
  · decide
def state1132 := stateFrom [14, 4, 1, 0] 167813130 17056784
def cert1132 : SearchTree := .node [(17, .node [])]
theorem tree1132 : Closed state1132 := by
  apply closeTree state1132 [] cert1132
  · simp
  · decide
def state1146 := stateFrom [15, 4, 1, 0] 167788554 16951312
def cert1146 : SearchTree := .node [(18, .node [])]
theorem tree1146 : Closed state1146 := by
  apply closeTree state1146 [] cert1146
  · simp
  · decide
def state1163 := stateFrom [16, 4, 1, 0] 167813130 16846864
def cert1163 : SearchTree := .node [(17, .node []), (19, .node [])]
theorem tree1163 : Closed state1163 := by
  apply closeTree state1163 [] cert1163
  · simp
  · decide
def state1177 := stateFrom [17, 4, 1, 0] 167841802 16951312
def cert1177 : SearchTree := .node [(5, .node [])]
theorem tree1177 : Closed state1177 := by
  apply closeTree state1177 [] cert1177
  · simp
  · decide
def state1191 := stateFrom [18, 4, 1, 0] 167905290 17056784
def cert1191 : SearchTree := .node [(15, .node [])]
theorem tree1191 : Closed state1191 := by
  apply closeTree state1191 [] cert1191
  · simp
  · decide
def state1200 := stateFrom [19, 4, 1, 0] 168035338 17342992
def cert1200 : SearchTree := .node []
theorem tree1200 : Closed state1200 := by
  apply closeTree state1200 [] cert1200
  · simp
  · decide
def state1213 := stateFrom [20, 4, 1, 0] 168296970 17895696
def cert1213 : SearchTree := .node []
theorem tree1213 : Closed state1213 := by
  apply closeTree state1213 [] cert1213
  · simp
  · decide
def state1224 := stateFrom [21, 4, 1, 0] 168821002 19007632
def cert1224 : SearchTree := .node []
theorem tree1224 : Closed state1224 := by
  apply closeTree state1224 [] cert1224
  · simp
  · decide
def state1235 := stateFrom [22, 4, 1, 0] 169869450 21234768
def cert1235 : SearchTree := .node []
theorem tree1235 : Closed state1235 := by
  apply closeTree state1235 [] cert1235
  · simp
  · decide
def state1244 := stateFrom [23, 4, 1, 0] 171966538 25690672
def cert1244 : SearchTree := .node []
theorem tree1244 : Closed state1244 := by
  apply closeTree state1244 [] cert1244
  · simp
  · decide
def state1257 := stateFrom [24, 4, 1, 0] 176160810 17826064
def cert1257 : SearchTree := .node []
theorem tree1257 : Closed state1257 := by
  apply closeTree state1257 [] cert1257
  · simp
  · decide
def state1282 := stateFrom [26, 4, 1, 0] 167772170 88080468
def cert1282 : SearchTree := .node [(5, .node []), (7, .node []), (15, .node []), (23, .node [])]
theorem tree1282 : Closed state1282 := by
  apply closeTree state1282 [] cert1282
  · simp
  · decide
def state1283 := stateFrom [4, 1, 0] 167772170 16777232
def cert1283 : SearchTree := .node [(6, .node [(7, .node []), (9, .node [])]), (8, .node [(5, .node []), (6, .node []), (11, .node [])]), (9, .node []), (10, .hole 0), (11, .hole 1), (12, .hole 2), (13, .hole 3), (14, .hole 4), (15, .hole 5), (16, .hole 6), (17, .hole 7), (18, .hole 8), (19, .hole 9), (20, .hole 10), (21, .hole 11), (22, .hole 12), (23, .hole 13), (24, .hole 14), (26, .hole 15)]
theorem tree1283 : Closed state1283 := by
  apply closeTree state1283 [state1090, state1099, state1111, state1121, state1132, state1146, state1163, state1177, state1191, state1200, state1213, state1224, state1235, state1244, state1257, state1282] cert1283
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1090
    · exact tree1099
    · exact tree1111
    · exact tree1121
    · exact tree1132
    · exact tree1146
    · exact tree1163
    · exact tree1177
    · exact tree1191
    · exact tree1200
    · exact tree1213
    · exact tree1224
    · exact tree1235
    · exact tree1244
    · exact tree1257
    · exact tree1282
  · decide
def state1351 := stateFrom [12, 5, 1, 0] 151128082 10555552
def cert1351 : SearchTree := .node []
theorem tree1351 : Closed state1351 := by
  apply closeTree state1351 [] cert1351
  · simp
  · decide
def state1363 := stateFrom [13, 5, 1, 0] 151064594 9478432
def cert1363 : SearchTree := .node [(9, .node [])]
theorem tree1363 : Closed state1363 := by
  apply closeTree state1363 [] cert1363
  · simp
  · decide
def state1372 := stateFrom [14, 5, 1, 0] 151035922 8929824
def cert1372 : SearchTree := .node []
theorem tree1372 : Closed state1372 := by
  apply closeTree state1372 [] cert1372
  · simp
  · decide
def state1386 := stateFrom [15, 5, 1, 0] 151011346 8692768
def cert1386 : SearchTree := .node [(6, .node []), (19, .node [])]
theorem tree1386 : Closed state1386 := by
  apply closeTree state1386 [] cert1386
  · simp
  · decide
def state1396 := stateFrom [16, 5, 1, 0] 151035922 8591392
def cert1396 : SearchTree := .node []
theorem tree1396 : Closed state1396 := by
  apply closeTree state1396 [] cert1396
  · simp
  · decide
def state1405 := stateFrom [18, 5, 1, 0] 151128082 8692768
def cert1405 : SearchTree := .node []
theorem tree1405 : Closed state1405 := by
  apply closeTree state1405 [] cert1405
  · simp
  · decide
def state1430 := stateFrom [19, 5, 1, 0] 151258130 8929824
def cert1430 : SearchTree := .node [(9, .node []), (15, .node []), (23, .node [])]
theorem tree1430 : Closed state1430 := by
  apply closeTree state1430 [] cert1430
  · simp
  · decide
def state1441 := stateFrom [20, 5, 1, 0] 151519762 9478432
def cert1441 : SearchTree := .node [(6, .node [])]
theorem tree1441 : Closed state1441 := by
  apply closeTree state1441 [] cert1441
  · simp
  · decide
def state1454 := stateFrom [21, 5, 1, 0] 152043794 10555552
def cert1454 : SearchTree := .node [(13, .node [])]
theorem tree1454 : Closed state1454 := by
  apply closeTree state1454 [] cert1454
  · simp
  · decide
def state1466 := stateFrom [22, 5, 1, 0] 153092242 12716128
def cert1466 : SearchTree := .node [(26, .node [])]
theorem tree1466 : Closed state1466 := by
  apply closeTree state1466 [] cert1466
  · simp
  · decide
def state1475 := stateFrom [23, 5, 1, 0] 155189330 8651808
def cert1475 : SearchTree := .node []
theorem tree1475 : Closed state1475 := by
  apply closeTree state1475 [] cert1475
  · simp
  · decide
def state1514 := stateFrom [25, 5, 1, 0] 150994962 42991912
def cert1514 : SearchTree := .node [(6, .node []), (9, .node [(21, .node [(12, .node []), (16, .node [])])]), (21, .node []), (26, .node [])]
theorem tree1514 : Closed state1514 := by
  apply closeTree state1514 [] cert1514
  · simp
  · decide
def state1526 := stateFrom [26, 5, 1, 0] 184549402 77594788
def cert1526 : SearchTree := .node []
theorem tree1526 : Closed state1526 := by
  apply closeTree state1526 [] cert1526
  · simp
  · decide
def state1527 := stateFrom [5, 1, 0] 150994962 8388640
def cert1527 : SearchTree := .node [(7, .node []), (8, .node [(6, .node []), (9, .node [])]), (10, .node [(6, .node []), (14, .node [])]), (11, .node []), (12, .hole 0), (13, .hole 1), (14, .hole 2), (15, .hole 3), (16, .hole 4), (18, .hole 5), (19, .hole 6), (20, .hole 7), (21, .hole 8), (22, .hole 9), (23, .hole 10), (25, .hole 11), (26, .hole 12)]
theorem tree1527 : Closed state1527 := by
  apply closeTree state1527 [state1351, state1363, state1372, state1386, state1396, state1405, state1430, state1441, state1454, state1466, state1475, state1514, state1526] cert1527
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1351
    · exact tree1363
    · exact tree1372
    · exact tree1386
    · exact tree1396
    · exact tree1405
    · exact tree1430
    · exact tree1441
    · exact tree1454
    · exact tree1466
    · exact tree1475
    · exact tree1514
    · exact tree1526
  · decide
end E34C.Sorted28
