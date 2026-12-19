import Sorted8x4CompactBase

namespace E34C.Sorted8x4
set_option maxRecDepth 10000
def state56 := stateFrom [4, 2, 1, 0] 536871050 1342177364
def cert56 : SearchTree := .node [(5, .node []), (9, .node []), (11, .node []), (16, .node []), (18, .node []), (20, .node []), (22, .node []), (31, .node [])]
theorem tree56 : Closed state56 := by
  apply closeTree state56 [] cert56
  · simp
  · decide
def state113 := stateFrom [9, 2, 1, 0] 16777482 167774724
def cert113 : SearchTree := .node [(4, .node [(10, .node [(30, .node [])])]), (10, .node [(26, .node [])]), (26, .node [])]
theorem tree113 : Closed state113 := by
  apply closeTree state113 [] cert113
  · simp
  · decide
def state153 := stateFrom [17, 2, 1, 0] 65546 655364
def cert153 : SearchTree := .node [(4, .node []), (8, .node [(18, .node [])]), (18, .node [])]
theorem tree153 : Closed state153 := by
  apply closeTree state153 [] cert153
  · simp
  · decide
def state165 := stateFrom [18, 2, 1, 0] 655370 327684
def cert165 : SearchTree := .node [(4, .node []), (8, .node [])]
theorem tree165 : Closed state165 := by
  apply closeTree state165 [] cert165
  · simp
  · decide
def state197 := stateFrom [19, 2, 1, 0] 262154 655364
def cert197 : SearchTree := .node [(4, .node []), (9, .node [(16, .node [])]), (16, .node [])]
theorem tree197 : Closed state197 := by
  apply closeTree state197 [] cert197
  · simp
  · decide
def state198 := stateFrom [2, 1, 0] 10 4
def cert198 : SearchTree := .node [(4, .hole 0), (8, .node [(5, .node []), (9, .node [(27, .node [])]), (27, .node [])]), (9, .hole 1), (16, .node [(4, .node []), (9, .node [])]), (17, .hole 2), (18, .hole 3), (19, .hole 4)]
theorem tree198 : Closed state198 := by
  apply closeTree state198 [state56, state113, state153, state165, state197] cert198
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree56
    · exact tree113
    · exact tree153
    · exact tree165
    · exact tree197
  · decide
def state277 := stateFrom [8, 4, 1, 0] 570427530 285212944
def cert277 : SearchTree := .node [(5, .node []), (9, .node []), (10, .node []), (15, .node []), (19, .node [])]
theorem tree277 : Closed state277 := by
  apply closeTree state277 [] cert277
  · simp
  · decide
def state315 := stateFrom [9, 4, 1, 0] 553648522 2550137392
def cert315 : SearchTree := .node [(6, .node []), (10, .node []), (11, .node []), (12, .node [])]
theorem tree315 : Closed state315 := by
  apply closeTree state315 [] cert315
  · simp
  · decide
def state341 := stateFrom [10, 4, 1, 0] 671089290 1409287248
def cert341 : SearchTree := .node [(11, .node []), (13, .node []), (19, .node []), (31, .node [])]
theorem tree341 : Closed state341 := by
  apply closeTree state341 [] cert341
  · simp
  · decide
def state376 := stateFrom [12, 4, 1, 0] 539000970 286265616
def cert376 : SearchTree := .node [(5, .node []), (10, .node []), (13, .node []), (19, .node []), (26, .node [])]
theorem tree376 : Closed state376 := by
  apply closeTree state376 [] cert376
  · simp
  · decide
def state414 := stateFrom [13, 4, 1, 0] 537923722 411050512
def cert414 : SearchTree := .node [(5, .node []), (10, .node []), (11, .node []), (14, .node []), (16, .node []), (24, .node []), (25, .node [])]
theorem tree414 : Closed state414 := by
  apply closeTree state414 [] cert414
  · simp
  · decide
def state461 := stateFrom [27, 14, 4, 1, 0] 545267850 473974288
def cert461 : SearchTree := .node []
theorem tree461 : Closed state461 := by
  apply closeTree state461 [] cert461
  · simp
  · decide
def state464 := stateFrom [14, 4, 1, 0] 545267850 339756048
def cert464 : SearchTree := .node [(11, .node [(27, .node [(16, .node []), (23, .node [(22, .node [])]), (29, .node [(28, .node [])])])]), (17, .node []), (27, .hole 0)]
theorem tree464 : Closed state464 := by
  apply closeTree state464 [state461] cert464
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree461
  · decide
def state483 := stateFrom [15, 4, 1, 0] 541081738 304121872
def cert483 : SearchTree := .node [(18, .node [])]
theorem tree483 : Closed state483 := by
  apply closeTree state483 [] cert483
  · simp
  · decide
def state505 := stateFrom [16, 4, 1, 0] 537526410 269553680
def cert505 : SearchTree := .node [(6, .node []), (22, .node []), (23, .node [])]
theorem tree505 : Closed state505 := by
  apply closeTree state505 [] cert505
  · simp
  · decide
def state551 := stateFrom [18, 17, 4, 1, 0] 541147274 277749776
def cert551 : SearchTree := .node []
theorem tree551 : Closed state551 := by
  apply closeTree state551 [] cert551
  · simp
  · decide
def state554 := stateFrom [19, 17, 4, 1, 0] 539066510 277749776
def cert554 : SearchTree := .node []
theorem tree554 : Closed state554 := by
  apply closeTree state554 [] cert554
  · simp
  · decide
def state559 := stateFrom [20, 17, 4, 1, 0] 536936586 278540304
def cert559 : SearchTree := .node []
theorem tree559 : Closed state559 := by
  apply closeTree state559 [] cert559
  · simp
  · decide
def state565 := stateFrom [17, 4, 1, 0] 536936586 277487632
def cert565 : SearchTree := .node [(5, .node []), (14, .node [(20, .node [(10, .node [(9, .node [])]), (26, .node []), (29, .node [(28, .node [])])])]), (18, .hole 0), (19, .hole 1), (20, .hole 2)]
theorem tree565 : Closed state565 := by
  apply closeTree state565 [state551, state554, state559] cert565
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree551
    · exact tree554
    · exact tree559
  · decide
def state583 := stateFrom [18, 4, 1, 0] 537526410 272908304
def cert583 : SearchTree := .node [(6, .node []), (20, .node []), (21, .node [])]
theorem tree583 : Closed state583 := by
  apply closeTree state583 [] cert583
  · simp
  · decide
def state629 := stateFrom [19, 4, 1, 0] 537133194 271220752
def cert629 : SearchTree := .node [(5, .node []), (11, .node []), (12, .node []), (13, .node []), (16, .node []), (17, .node []), (22, .node []), (31, .node [])]
theorem tree629 : Closed state629 := by
  apply closeTree state629 [] cert629
  · simp
  · decide
def state683 := stateFrom [20, 4, 1, 0] 545267850 269553680
def cert683 : SearchTree := .node [(5, .node []), (6, .node []), (11, .node []), (17, .node []), (21, .node []), (22, .node []), (27, .node [])]
theorem tree683 : Closed state683 := by
  apply closeTree state683 [] cert683
  · simp
  · decide
def state711 := stateFrom [21, 4, 1, 0] 537923722 271220752
def cert711 : SearchTree := .node [(5, .node []), (22, .node []), (24, .node [])]
theorem tree711 : Closed state711 := by
  apply closeTree state711 [] cert711
  · simp
  · decide
end E34C.Sorted8x4

namespace E34C.Sorted8x4
set_option maxRecDepth 10000
def state766 := stateFrom [22, 4, 1, 0] 539000970 272908304
def cert766 : SearchTree := .node [(5, .node []), (6, .node []), (11, .node []), (19, .node []), (20, .node []), (23, .node []), (25, .node [])]
theorem tree766 : Closed state766 := by
  apply closeTree state766 [] cert766
  · simp
  · decide
def state793 := stateFrom [23, 4, 1, 0] 541081738 277487632
def cert793 : SearchTree := .node [(5, .node []), (20, .node []), (26, .node [])]
theorem tree793 : Closed state793 := by
  apply closeTree state793 [] cert793
  · simp
  · decide
def state814 := stateFrom [24, 4, 1, 0] 671089290 286265616
def cert814 : SearchTree := .node [(13, .node []), (19, .node []), (22, .node []), (31, .node [])]
theorem tree814 : Closed state814 := by
  apply closeTree state814 [] cert814
  · simp
  · decide
def state845 := stateFrom [25, 4, 1, 0] 553648522 304121872
def cert845 : SearchTree := .node [(5, .node []), (11, .node []), (22, .node []), (26, .node []), (28, .node [])]
theorem tree845 : Closed state845 := by
  apply closeTree state845 [] cert845
  · simp
  · decide
def state867 := stateFrom [26, 4, 1, 0] 570427530 339756048
def cert867 : SearchTree := .node [(5, .node []), (19, .node []), (27, .node [])]
theorem tree867 : Closed state867 := by
  apply closeTree state867 [] cert867
  · simp
  · decide
def state882 := stateFrom [27, 4, 1, 0] 603980938 411050512
def cert882 : SearchTree := .node [(20, .node [])]
theorem tree882 : Closed state882 := by
  apply closeTree state882 [] cert882
  · simp
  · decide
def state956 := stateFrom [11, 30, 4, 1, 0] 545267850 1442843728
def cert956 : SearchTree := .node [(27, .node [(13, .node [(12, .node [])]), (16, .node []), (23, .node [(22, .node [])])])]
theorem tree956 : Closed state956 := by
  apply closeTree state956 [] cert956
  · simp
  · decide
def state980 := stateFrom [30, 4, 1, 0] 536871050 1409287248
def cert980 : SearchTree := .node [(5, .node []), (6, .node []), (11, .hole 0), (17, .node []), (19, .node []), (27, .node []), (28, .node []), (31, .node [])]
theorem tree980 : Closed state980 := by
  apply closeTree state980 [state956] cert980
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree956
  · decide
def state1016 := stateFrom [31, 4, 1, 0] 1610612938 2550137392
def cert1016 : SearchTree := .node [(5, .node []), (10, .node []), (24, .node []), (28, .node [])]
theorem tree1016 : Closed state1016 := by
  apply closeTree state1016 [] cert1016
  · simp
  · decide
def state1017 := stateFrom [4, 1, 0] 536871050 268435472
def cert1017 : SearchTree := .node [(6, .node [(9, .node []), (11, .node []), (20, .node []), (21, .node []), (22, .node []), (23, .node [])]), (8, .hole 0), (9, .hole 1), (10, .hole 2), (12, .hole 3), (13, .hole 4), (14, .hole 5), (15, .hole 6), (16, .hole 7), (17, .hole 8), (18, .hole 9), (19, .hole 10), (20, .hole 11), (21, .hole 12), (22, .hole 13), (23, .hole 14), (24, .hole 15), (25, .hole 16), (26, .hole 17), (27, .hole 18), (28, .node []), (30, .hole 19), (31, .hole 20)]
theorem tree1017 : Closed state1017 := by
  apply closeTree state1017 [state277, state315, state341, state376, state414, state464, state483, state505, state565, state583, state629, state683, state711, state766, state793, state814, state845, state867, state882, state980, state1016] cert1017
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree277
    · exact tree315
    · exact tree341
    · exact tree376
    · exact tree414
    · exact tree464
    · exact tree483
    · exact tree505
    · exact tree565
    · exact tree583
    · exact tree629
    · exact tree683
    · exact tree711
    · exact tree766
    · exact tree793
    · exact tree814
    · exact tree845
    · exact tree867
    · exact tree882
    · exact tree980
    · exact tree1016
  · decide
def state1071 := stateFrom [13, 8, 1, 0] 34609162 2172657952
def cert1071 : SearchTree := .node [(9, .node []), (14, .node []), (19, .node [])]
theorem tree1071 : Closed state1071 := by
  apply closeTree state1071 [] cert1071
  · simp
  · decide
def state1092 := stateFrom [16, 8, 1, 0] 34211850 16843008
def cert1092 : SearchTree := .node [(9, .node [(27, .node [])]), (27, .node [])]
theorem tree1092 : Closed state1092 := by
  apply closeTree state1092 [] cert1092
  · simp
  · decide
def state1129 := stateFrom [17, 8, 1, 0] 33622026 151651072
def cert1129 : SearchTree := .node [(10, .node [(24, .node [])]), (18, .node [(19, .node []), (24, .node [])]), (19, .node []), (24, .node [])]
theorem tree1129 : Closed state1129 := by
  apply closeTree state1129 [] cert1129
  · simp
  · decide
def state1133 := stateFrom [18, 8, 1, 0] 34211850 84149504
def cert1133 : SearchTree := .node []
theorem tree1133 : Closed state1133 := by
  apply closeTree state1133 [] cert1133
  · simp
  · decide
def state1166 := stateFrom [24, 8, 1, 0] 167774730 16843008
def cert1166 : SearchTree := .node [(17, .node [(18, .node []), (19, .node [])]), (18, .node [(19, .node [])]), (19, .node [])]
theorem tree1166 : Closed state1166 := by
  apply closeTree state1166 [] cert1166
  · simp
  · decide
def state1206 := stateFrom [17, 26, 8, 1, 0] 167774730 84870400
def cert1206 : SearchTree := .node [(19, .node [])]
theorem tree1206 : Closed state1206 := by
  apply closeTree state1206 [] cert1206
  · simp
  · decide
def state1213 := stateFrom [24, 26, 8, 1, 0] 33622030 218367744
def cert1213 : SearchTree := .node [(27, .node [])]
theorem tree1213 : Closed state1213 := by
  apply closeTree state1213 [] cert1213
  · simp
  · decide
def state1214 := stateFrom [27, 26, 8, 1, 0] 34211850 218367744
def cert1214 : SearchTree := .node []
theorem tree1214 : Closed state1214 := by
  apply closeTree state1214 [] cert1214
  · simp
  · decide
def state1215 := stateFrom [26, 8, 1, 0] 33556490 84149504
def cert1215 : SearchTree := .node [(5, .node []), (9, .node [(10, .node []), (24, .node [])]), (10, .node [(27, .node [])]), (12, .node []), (17, .hole 0), (19, .node []), (24, .hole 1), (27, .hole 2)]
theorem tree1215 : Closed state1215 := by
  apply closeTree state1215 [state1206, state1213, state1214] cert1215
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree1206
    · exact tree1213
    · exact tree1214
  · decide
def state1221 := stateFrom [27, 8, 1, 0] 100666378 151651072
def cert1221 : SearchTree := .node [(9, .node []), (24, .node [])]
theorem tree1221 : Closed state1221 := by
  apply closeTree state1221 [] cert1221
  · simp
  · decide
def state1222 := stateFrom [8, 1, 0] 33556490 16777472
def cert1222 : SearchTree := .node [(10, .node [(17, .node []), (19, .node [])]), (12, .node [(5, .node []), (19, .node []), (23, .node []), (30, .node [])]), (13, .hole 0), (16, .hole 1), (17, .hole 2), (18, .hole 3), (24, .hole 4), (26, .hole 5), (27, .hole 6)]
theorem tree1222 : Closed state1222 := by
  apply closeTree state1222 [state1071, state1092, state1129, state1133, state1166, state1215, state1221] cert1222
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1071
    · exact tree1092
    · exact tree1129
    · exact tree1133
    · exact tree1166
    · exact tree1215
    · exact tree1221
  · decide
def state1259 := stateFrom [12, 9, 1, 0] 18907402 672141952
def cert1259 : SearchTree := .node [(10, .node []), (13, .node []), (20, .node []), (27, .node []), (30, .node [])]
theorem tree1259 : Closed state1259 := by
  apply closeTree state1259 [] cert1259
  · simp
  · decide
def state1294 := stateFrom [18, 9, 1, 0] 17432842 134480384
def cert1294 : SearchTree := .node [(10, .node [(26, .node [])]), (26, .node [])]
theorem tree1294 : Closed state1294 := by
  apply closeTree state1294 [] cert1294
  · simp
  · decide
def state1355 := stateFrom [19, 9, 1, 0] 17039626 201983488
def cert1355 : SearchTree := .node [(11, .node [(27, .node [])]), (16, .node [(17, .node []), (27, .node [])]), (17, .node []), (27, .node [])]
theorem tree1355 : Closed state1355 := by
  apply closeTree state1355 [] cert1355
  · simp
  · decide
def state1433 := stateFrom [26, 25, 9, 1, 0] 17432842 234950144
def cert1433 : SearchTree := .node [(27, .node [])]
theorem tree1433 : Closed state1433 := by
  apply closeTree state1433 [] cert1433
  · simp
  · decide
end E34C.Sorted8x4
