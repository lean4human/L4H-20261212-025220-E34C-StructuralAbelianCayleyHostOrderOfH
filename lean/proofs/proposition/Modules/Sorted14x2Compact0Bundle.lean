import Sorted14x2CompactBase

namespace E34C.Sorted14x2
set_option maxRecDepth 10000
def state75 := stateFrom [8, 2, 1, 0] 136315402 72352068
def cert75 : SearchTree := .node [(11, .node []), (17, .node []), (23, .node [])]
theorem tree75 : Closed state75 := by
  apply closeTree state75 [] cert75
  · simp
  · decide
def state87 := stateFrom [9, 2, 1, 0] 135266570 77595268
def cert87 : SearchTree := .node [(10, .node []), (17, .node []), (22, .node [])]
theorem tree87 : Closed state87 := by
  apply closeTree state87 [] cert87
  · simp
  · decide
def state103 := stateFrom [10, 2, 1, 0] 134744074 68420868
def cert103 : SearchTree := .node [(13, .node []), (21, .node [])]
theorem tree103 : Closed state103 := by
  apply closeTree state103 [] cert103
  · simp
  · decide
def state118 := stateFrom [11, 2, 1, 0] 134480906 69732868
def cert118 : SearchTree := .node [(12, .node [])]
theorem tree118 : Closed state118 := by
  apply closeTree state118 [] cert118
  · simp
  · decide
def state129 := stateFrom [12, 2, 1, 0] 134357002 67441668
def cert129 : SearchTree := .node [(15, .node [])]
theorem tree129 : Closed state129 := by
  apply closeTree state129 [] cert129
  · simp
  · decide
def state140 := stateFrom [13, 2, 1, 0] 134287370 67774468
def cert140 : SearchTree := .node [(14, .node [])]
theorem tree140 : Closed state140 := by
  apply closeTree state140 [] cert140
  · simp
  · decide
def state178 := stateFrom [14, 2, 1, 0] 134250506 67194884
def cert178 : SearchTree := .node [(5, .node []), (8, .node []), (9, .node []), (13, .node []), (17, .node []), (22, .node []), (23, .node [])]
theorem tree178 : Closed state178 := by
  apply closeTree state178 [] cert178
  · simp
  · decide
def state208 := stateFrom [15, 2, 1, 0] 134234122 67280900
def cert208 : SearchTree := .node [(5, .node []), (12, .node []), (16, .node [])]
theorem tree208 : Closed state208 := by
  apply closeTree state208 [] cert208
  · simp
  · decide
def state232 := stateFrom [16, 2, 1, 0] 134357002 67194884
def cert232 : SearchTree := .node [(5, .node []), (15, .node []), (19, .node [])]
theorem tree232 : Closed state232 := by
  apply closeTree state232 [] cert232
  · simp
  · decide
def state256 := stateFrom [17, 2, 1, 0] 134287370 67280900
def cert256 : SearchTree := .node [(5, .node []), (14, .node []), (18, .node [])]
theorem tree256 : Closed state256 := by
  apply closeTree state256 [] cert256
  · simp
  · decide
def state274 := stateFrom [18, 2, 1, 0] 134744074 67441668
def cert274 : SearchTree := .node [(5, .node []), (17, .node []), (21, .node [])]
theorem tree274 : Closed state274 := by
  apply closeTree state274 [] cert274
  · simp
  · decide
def state292 := stateFrom [19, 2, 1, 0] 134480906 67774468
def cert292 : SearchTree := .node [(5, .node []), (16, .node []), (20, .node [])]
theorem tree292 : Closed state292 := by
  apply closeTree state292 [] cert292
  · simp
  · decide
def state303 := stateFrom [20, 2, 1, 0] 136315402 68420868
def cert303 : SearchTree := .node [(23, .node [])]
theorem tree303 : Closed state303 := by
  apply closeTree state303 [] cert303
  · simp
  · decide
def state313 := stateFrom [21, 2, 1, 0] 135266570 69732868
def cert313 : SearchTree := .node [(22, .node [])]
theorem tree313 : Closed state313 := by
  apply closeTree state313 [] cert313
  · simp
  · decide
def state330 := stateFrom [22, 2, 1, 0] 142606474 72352068
def cert330 : SearchTree := .node [(9, .node []), (17, .node []), (25, .node [])]
theorem tree330 : Closed state330 := by
  apply closeTree state330 [] cert330
  · simp
  · decide
def state347 := stateFrom [23, 2, 1, 0] 138412106 77595268
def cert347 : SearchTree := .node [(8, .node []), (17, .node []), (24, .node [])]
theorem tree347 : Closed state347 := by
  apply closeTree state347 [] cert347
  · simp
  · decide
def state371 := stateFrom [25, 2, 1, 0] 150994970 109052068
def cert371 : SearchTree := .node []
theorem tree371 : Closed state371 := by
  apply closeTree state371 [] cert371
  · simp
  · decide
def state429 := stateFrom [25, 26, 2, 1, 0] 142606474 117440564
def cert429 : SearchTree := .node []
theorem tree429 : Closed state429 := by
  apply closeTree state429 [] cert429
  · simp
  · decide
def state430 := stateFrom [26, 2, 1, 0] 134217738 83886100
def cert430 : SearchTree := .node [(5, .node []), (12, .node []), (13, .node []), (14, .node [(15, .node [])]), (15, .node []), (16, .node []), (17, .node []), (25, .hole 0)]
theorem tree430 : Closed state430 := by
  apply closeTree state430 [state429] cert430
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree429
  · decide
def state431 := stateFrom [2, 1, 0] 134217738 67108868
def cert431 : SearchTree := .node [(4, .node [(7, .node [])]), (6, .node [(5, .node []), (9, .node [])]), (7, .node [(8, .node [])]), (8, .hole 0), (9, .hole 1), (10, .hole 2), (11, .hole 3), (12, .hole 4), (13, .hole 5), (14, .hole 6), (15, .hole 7), (16, .hole 8), (17, .hole 9), (18, .hole 10), (19, .hole 11), (20, .hole 12), (21, .hole 13), (22, .hole 14), (23, .hole 15), (24, .node []), (25, .hole 16), (26, .hole 17)]
theorem tree431 : Closed state431 := by
  apply closeTree state431 [state75, state87, state103, state118, state129, state140, state178, state208, state232, state256, state274, state292, state303, state313, state330, state347, state371, state430] cert431
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree75
    · exact tree87
    · exact tree103
    · exact tree118
    · exact tree129
    · exact tree140
    · exact tree178
    · exact tree208
    · exact tree232
    · exact tree256
    · exact tree274
    · exact tree292
    · exact tree303
    · exact tree313
    · exact tree330
    · exact tree347
    · exact tree371
    · exact tree430
  · decide
def state483 := stateFrom [13, 4, 1, 0] 33624098 19014160
def cert483 : SearchTree := .node []
theorem tree483 : Closed state483 := by
  apply closeTree state483 [] cert483
  · simp
  · decide
def state509 := stateFrom [14, 4, 1, 0] 33587234 17056784
def cert509 : SearchTree := .node [(9, .node []), (11, .node []), (19, .node [])]
theorem tree509 : Closed state509 := by
  apply closeTree state509 [] cert509
  · simp
  · decide
def state517 := stateFrom [16, 4, 1, 0] 33693730 16846864
def cert517 : SearchTree := .node [(21, .node [])]
theorem tree517 : Closed state517 := by
  apply closeTree state517 [] cert517
  · simp
  · decide
def state525 := stateFrom [17, 4, 1, 0] 33624098 16916496
def cert525 : SearchTree := .node [(20, .node [])]
theorem tree525 : Closed state525 := by
  apply closeTree state525 [] cert525
  · simp
  · decide
def state545 := stateFrom [18, 4, 1, 0] 34080802 17056784
def cert545 : SearchTree := .node [(9, .node []), (15, .node []), (23, .node [])]
theorem tree545 : Closed state545 := by
  apply closeTree state545 [] cert545
  · simp
  · decide
def state556 := stateFrom [20, 4, 1, 0] 35652130 17895696
def cert556 : SearchTree := .node [(13, .node [])]
theorem tree556 : Closed state556 := by
  apply closeTree state556 [] cert556
  · simp
  · decide
def state562 := stateFrom [21, 4, 1, 0] 34603298 19014160
def cert562 : SearchTree := .node []
theorem tree562 : Closed state562 := by
  apply closeTree state562 [] cert562
  · simp
  · decide
def state577 := stateFrom [22, 4, 1, 0] 41943202 21234768
def cert577 : SearchTree := .node [(9, .node []), (19, .node []), (27, .node [])]
theorem tree577 : Closed state577 := by
  apply closeTree state577 [] cert577
  · simp
  · decide
def state607 := stateFrom [24, 4, 1, 0] 33554466 17826064
def cert607 : SearchTree := .node [(9, .node [(21, .node [])]), (10, .node []), (14, .node [(15, .node [])]), (18, .node []), (21, .node [])]
theorem tree607 : Closed state607 := by
  apply closeTree state607 [] cert607
  · simp
  · decide
def state619 := stateFrom [26, 4, 1, 0] 167772202 88080468
def cert619 : SearchTree := .node []
theorem tree619 : Closed state619 := by
  apply closeTree state619 [] cert619
  · simp
  · decide
def state620 := stateFrom [4, 1, 0] 33554466 16777232
def cert620 : SearchTree := .node [(6, .node [(11, .node [])]), (8, .node [(13, .node [])]), (10, .node [(15, .node [])]), (12, .node [(9, .node [])]), (13, .hole 0), (14, .hole 1), (16, .hole 2), (17, .hole 3), (18, .hole 4), (20, .hole 5), (21, .hole 6), (22, .hole 7), (24, .hole 8), (26, .hole 9)]
theorem tree620 : Closed state620 := by
  apply closeTree state620 [state483, state509, state517, state525, state545, state556, state562, state577, state607, state619] cert620
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree483
    · exact tree509
    · exact tree517
    · exact tree525
    · exact tree545
    · exact tree556
    · exact tree562
    · exact tree577
    · exact tree607
    · exact tree619
  · decide
def state671 := stateFrom [13, 5, 1, 0] 16846866 34742560
def cert671 : SearchTree := .node [(9, .node [])]
theorem tree671 : Closed state671 := by
  apply closeTree state671 [] cert671
  · simp
  · decide
def state697 := stateFrom [14, 5, 1, 0] 16810002 34097184
def cert697 : SearchTree := .node [(9, .node []), (10, .node []), (18, .node [])]
theorem tree697 : Closed state697 := by
  apply closeTree state697 [] cert697
  · simp
  · decide
def state717 := stateFrom [18, 5, 1, 0] 17303570 33850400
def cert717 : SearchTree := .node [(9, .node []), (14, .node []), (22, .node [])]
theorem tree717 : Closed state717 := by
  apply closeTree state717 [] cert717
  · simp
  · decide
def state734 := stateFrom [21, 5, 1, 0] 17826066 35721760
def cert734 : SearchTree := .node [(13, .node [])]
theorem tree734 : Closed state734 := by
  apply closeTree state734 [] cert734
  · simp
  · decide
end E34C.Sorted14x2

namespace E34C.Sorted14x2
set_option maxRecDepth 10000
def state749 := stateFrom [22, 5, 1, 0] 25165970 38275168
def cert749 : SearchTree := .node [(9, .node []), (18, .node []), (26, .node [])]
theorem tree749 : Closed state749 := by
  apply closeTree state749 [] cert749
  · simp
  · decide
def state815 := stateFrom [21, 25, 5, 1, 0] 16846866 36700960
def cert815 : SearchTree := .node []
theorem tree815 : Closed state815 := by
  apply closeTree state815 [] cert815
  · simp
  · decide
def state817 := stateFrom [25, 5, 1, 0] 16777234 34603296
def cert817 : SearchTree := .node [(9, .node [(21, .node [(12, .node []), (16, .node [])])]), (10, .node []), (14, .node [(15, .node [])]), (18, .node []), (21, .hole 0)]
theorem tree817 : Closed state817 := by
  apply closeTree state817 [state815] cert817
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree815
  · decide
def state829 := stateFrom [26, 5, 1, 0] 150994970 109052068
def cert829 : SearchTree := .node []
theorem tree829 : Closed state829 := by
  apply closeTree state829 [] cert829
  · simp
  · decide
def state830 := stateFrom [5, 1, 0] 16777234 33554464
def cert830 : SearchTree := .node [(6, .node [(10, .node [])]), (8, .node [(12, .node [])]), (10, .node [(14, .node [])]), (12, .node []), (13, .hole 0), (14, .hole 1), (18, .hole 2), (20, .node []), (21, .hole 3), (22, .hole 4), (25, .hole 5), (26, .hole 6)]
theorem tree830 : Closed state830 := by
  apply closeTree state830 [state671, state697, state717, state734, state749, state817, state829] cert830
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree671
    · exact tree697
    · exact tree717
    · exact tree734
    · exact tree749
    · exact tree817
    · exact tree829
  · decide
def state832 := stateFrom [1, 0] 2 0
def cert832 : SearchTree := .node [(2, .hole 0), (4, .hole 1), (5, .hole 2), (14, .node [])]
theorem tree832 : Closed state832 := by
  apply closeTree state832 [state431, state620, state830] cert832
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree431
    · exact tree620
    · exact tree830
  · decide
def state912 := stateFrom [6, 1, 2, 0] 218103836 12583106
def cert912 : SearchTree := .node []
theorem tree912 : Closed state912 := by
  apply closeTree state912 [] cert912
  · simp
  · decide
def state926 := stateFrom [7, 1, 2, 0] 234881068 12583106
def cert926 : SearchTree := .node []
theorem tree926 : Closed state926 := by
  apply closeTree state926 [] cert926
  · simp
  · decide
def state939 := stateFrom [8, 1, 2, 0] 205520972 3146498
def cert939 : SearchTree := .node [(7, .node [])]
theorem tree939 : Closed state939 := by
  apply closeTree state939 [] cert939
  · simp
  · decide
def state954 := stateFrom [9, 1, 2, 0] 209715340 3146498
def cert954 : SearchTree := .node [(6, .node [])]
theorem tree954 : Closed state954 := by
  apply closeTree state954 [] cert954
  · simp
  · decide
def state965 := stateFrom [10, 1, 2, 0] 202375436 789506
def cert965 : SearchTree := .node []
theorem tree965 : Closed state965 := by
  apply closeTree state965 [] cert965
  · simp
  · decide
def state978 := stateFrom [11, 1, 2, 0] 203424268 789506
def cert978 : SearchTree := .node []
theorem tree978 : Closed state978 := by
  apply closeTree state978 [] cert978
  · simp
  · decide
def state987 := stateFrom [12, 1, 2, 0] 201589772 208898
def cert987 : SearchTree := .node []
theorem tree987 : Closed state987 := by
  apply closeTree state987 [] cert987
  · simp
  · decide
def state999 := stateFrom [13, 1, 2, 0] 201852940 208898
def cert999 : SearchTree := .node []
theorem tree999 : Closed state999 := by
  apply closeTree state999 [] cert999
  · simp
  · decide
def state1020 := stateFrom [14, 1, 2, 0] 201396236 49154
def cert1020 : SearchTree := .node [(13, .node []), (17, .node [])]
theorem tree1020 : Closed state1020 := by
  apply closeTree state1020 [] cert1020
  · simp
  · decide
def state1044 := stateFrom [15, 1, 2, 0] 201465868 49154
def cert1044 : SearchTree := .node [(12, .node []), (16, .node [])]
theorem tree1044 : Closed state1044 := by
  apply closeTree state1044 [] cert1044
  · simp
  · decide
def state1062 := stateFrom [16, 1, 2, 0] 201342988 208898
def cert1062 : SearchTree := .node [(15, .node [])]
theorem tree1062 : Closed state1062 := by
  apply closeTree state1062 [] cert1062
  · simp
  · decide
def state1084 := stateFrom [17, 1, 2, 0] 201359372 208898
def cert1084 : SearchTree := .node [(14, .node [])]
theorem tree1084 : Closed state1084 := by
  apply closeTree state1084 [] cert1084
  · simp
  · decide
def state1098 := stateFrom [18, 1, 2, 0] 201396236 789506
def cert1098 : SearchTree := .node [(17, .node [])]
theorem tree1098 : Closed state1098 := by
  apply closeTree state1098 [] cert1098
  · simp
  · decide
def state1114 := stateFrom [19, 1, 2, 0] 201465868 789506
def cert1114 : SearchTree := .node [(16, .node [])]
theorem tree1114 : Closed state1114 := by
  apply closeTree state1114 [] cert1114
  · simp
  · decide
def state1124 := stateFrom [20, 1, 2, 0] 201589772 3146498
def cert1124 : SearchTree := .node []
theorem tree1124 : Closed state1124 := by
  apply closeTree state1124 [] cert1124
  · simp
  · decide
def state1145 := stateFrom [21, 1, 2, 0] 201852940 3146498
def cert1145 : SearchTree := .node [(10, .node [])]
theorem tree1145 : Closed state1145 := by
  apply closeTree state1145 [] cert1145
  · simp
  · decide
def state1155 := stateFrom [22, 1, 2, 0] 202375436 12583106
def cert1155 : SearchTree := .node []
theorem tree1155 : Closed state1155 := by
  apply closeTree state1155 [] cert1155
  · simp
  · decide
def state1167 := stateFrom [23, 1, 2, 0] 203424268 12583106
def cert1167 : SearchTree := .node []
theorem tree1167 : Closed state1167 := by
  apply closeTree state1167 [] cert1167
  · simp
  · decide
def state1179 := stateFrom [24, 1, 2, 0] 205520972 50331698
def cert1179 : SearchTree := .node [(23, .node [])]
theorem tree1179 : Closed state1179 := by
  apply closeTree state1179 [] cert1179
  · simp
  · decide
def state1193 := stateFrom [25, 1, 2, 0] 209715340 50331698
def cert1193 : SearchTree := .node [(22, .node [])]
theorem tree1193 : Closed state1193 := by
  apply closeTree state1193 [] cert1193
  · simp
  · decide
def state1194 := stateFrom [1, 2, 0] 201326604 2
def cert1194 : SearchTree := .node [(4, .node [(6, .node []), (7, .node [])]), (5, .node [(6, .node []), (7, .node []), (16, .node []), (17, .node [])]), (6, .hole 0), (7, .hole 1), (8, .hole 2), (9, .hole 3), (10, .hole 4), (11, .hole 5), (12, .hole 6), (13, .hole 7), (14, .hole 8), (15, .hole 9), (16, .hole 10), (17, .hole 11), (18, .hole 12), (19, .hole 13), (20, .hole 14), (21, .hole 15), (22, .hole 16), (23, .hole 17), (24, .hole 18), (25, .hole 19)]
theorem tree1194 : Closed state1194 := by
  apply closeTree state1194 [state912, state926, state939, state954, state965, state978, state987, state999, state1020, state1044, state1062, state1084, state1098, state1114, state1124, state1145, state1155, state1167, state1179, state1193] cert1194
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree912
    · exact tree926
    · exact tree939
    · exact tree954
    · exact tree965
    · exact tree978
    · exact tree987
    · exact tree999
    · exact tree1020
    · exact tree1044
    · exact tree1062
    · exact tree1084
    · exact tree1098
    · exact tree1114
    · exact tree1124
    · exact tree1145
    · exact tree1155
    · exact tree1167
    · exact tree1179
    · exact tree1193
  · decide
def state1288 := stateFrom [6, 3, 2, 0] 83886102 171966568
def cert1288 : SearchTree := .node [(7, .node []), (8, .node [])]
theorem tree1288 : Closed state1288 := by
  apply closeTree state1288 [] cert1288
  · simp
  · decide
def state1311 := stateFrom [7, 3, 2, 0] 100663334 159383704
def cert1311 : SearchTree := .node [(6, .node [])]
theorem tree1311 : Closed state1311 := by
  apply closeTree state1311 [] cert1311
  · simp
  · decide
def state1328 := stateFrom [8, 3, 2, 0] 71303238 143655304
def cert1328 : SearchTree := .node [(9, .node [])]
theorem tree1328 : Closed state1328 := by
  apply closeTree state1328 [] cert1328
  · simp
  · decide
def state1355 := stateFrom [9, 3, 2, 0] 75497606 140509768
def cert1355 : SearchTree := .node [(5, .node []), (8, .node [])]
theorem tree1355 : Closed state1355 := by
  apply closeTree state1355 [] cert1355
  · simp
  · decide
def state1383 := stateFrom [10, 3, 2, 0] 68157702 136578568
def cert1383 : SearchTree := .node [(11, .node []), (12, .node [])]
theorem tree1383 : Closed state1383 := by
  apply closeTree state1383 [] cert1383
  · simp
  · decide
def state1411 := stateFrom [11, 3, 2, 0] 69206534 135792904
def cert1411 : SearchTree := .node [(10, .node []), (13, .node [])]
theorem tree1411 : Closed state1411 := by
  apply closeTree state1411 [] cert1411
  · simp
  · decide
def state1425 := stateFrom [12, 3, 2, 0] 67372038 134813704
def cert1425 : SearchTree := .node [(13, .node []), (22, .node [])]
theorem tree1425 : Closed state1425 := by
  apply closeTree state1425 [] cert1425
  · simp
  · decide
def state1452 := stateFrom [13, 3, 2, 0] 67635206 134620168
def cert1452 : SearchTree := .node [(12, .node []), (20, .node [(22, .node [(19, .node [(17, .node [])])])]), (22, .node [])]
theorem tree1452 : Closed state1452 := by
  apply closeTree state1452 [] cert1452
  · simp
  · decide
def state1469 := stateFrom [14, 3, 2, 0] 67178502 134373384
def cert1469 : SearchTree := .node [(15, .node [])]
theorem tree1469 : Closed state1469 := by
  apply closeTree state1469 [] cert1469
  · simp
  · decide
def state1490 := stateFrom [15, 3, 2, 0] 67248134 134320136
def cert1490 : SearchTree := .node [(14, .node [])]
theorem tree1490 : Closed state1490 := by
  apply closeTree state1490 [] cert1490
  · simp
  · decide
def state1520 := stateFrom [16, 3, 2, 0] 67125254 134320136
def cert1520 : SearchTree := .node [(5, .node []), (17, .node []), (18, .node [])]
theorem tree1520 : Closed state1520 := by
  apply closeTree state1520 [] cert1520
  · simp
  · decide
def state1561 := stateFrom [17, 3, 2, 0] 67141638 134373384
def cert1561 : SearchTree := .node [(5, .node []), (16, .node []), (19, .node [])]
theorem tree1561 : Closed state1561 := by
  apply closeTree state1561 [] cert1561
  · simp
  · decide
def state1585 := stateFrom [18, 3, 2, 0] 67178502 134620168
def cert1585 : SearchTree := .node [(5, .node [(19, .node [])]), (19, .node [])]
theorem tree1585 : Closed state1585 := by
  apply closeTree state1585 [] cert1585
  · simp
  · decide
def state1617 := stateFrom [19, 3, 2, 0] 67248134 134813704
def cert1617 : SearchTree := .node [(5, .node [(18, .node [])]), (18, .node [])]
theorem tree1617 : Closed state1617 := by
  apply closeTree state1617 [] cert1617
  · simp
  · decide
def state1636 := stateFrom [20, 3, 2, 0] 67372038 135792904
def cert1636 : SearchTree := .node [(13, .node []), (21, .node []), (22, .node [])]
theorem tree1636 : Closed state1636 := by
  apply closeTree state1636 [] cert1636
  · simp
  · decide
def state1654 := stateFrom [21, 3, 2, 0] 67635206 136578568
def cert1654 : SearchTree := .node [(20, .node []), (23, .node [])]
theorem tree1654 : Closed state1654 := by
  apply closeTree state1654 [] cert1654
  · simp
  · decide
def state1665 := stateFrom [22, 3, 2, 0] 68157702 140509768
def cert1665 : SearchTree := .node [(23, .node [])]
theorem tree1665 : Closed state1665 := by
  apply closeTree state1665 [] cert1665
  · simp
  · decide
def state1686 := stateFrom [23, 3, 2, 0] 69206534 143655304
def cert1686 : SearchTree := .node [(12, .node []), (13, .node []), (22, .node [])]
theorem tree1686 : Closed state1686 := by
  apply closeTree state1686 [] cert1686
  · simp
  · decide
end E34C.Sorted14x2
