import Sorted34Compact10Bundle

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state6262 := stateFrom [30, 28, 3, 1, 0] 13019119750 4060086904
def cert6262 : SearchTree := .node []
theorem tree6262 : Closed state6262 := by
  apply closeTree state6262 [] cert6262
  · simp
  · decide
def state6263 := stateFrom [28, 3, 1, 0] 13019119750 2449474120
def cert6263 : SearchTree := .node [(4, .node []), (5, .node []), (10, .node [(11, .node [])]), (11, .node []), (20, .node []), (21, .node []), (26, .node []), (29, .hole 0), (30, .hole 1)]
theorem tree6263 : Closed state6263 := by
  apply closeTree state6263 [state6261, state6262] cert6263
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree6261
    · exact tree6262
  · decide
def state6328 := stateFrom [30, 29, 3, 1, 0] 13287555270 3825205560
def cert6328 : SearchTree := .node [(31, .node [(6, .node [(12, .node []), (13, .node [])])])]
theorem tree6328 : Closed state6328 := by
  apply closeTree state6328 [] cert6328
  · simp
  · decide
def state6330 := stateFrom [29, 3, 1, 0] 13153337414 2751463720
def cert6330 : SearchTree := .node [(4, .node []), (5, .node []), (9, .node []), (23, .node []), (27, .node []), (30, .hole 0), (31, .node [])]
theorem tree6330 : Closed state6330 := by
  apply closeTree state6330 [state6328] cert6330
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6328
  · decide
def state6370 := stateFrom [30, 3, 1, 0] 13421772838 3355443352
def cert6370 : SearchTree := .node [(4, .node []), (8, .node []), (25, .node []), (28, .node []), (31, .node [])]
theorem tree6370 : Closed state6370 := by
  apply closeTree state6370 [] cert6370
  · simp
  · decide
def state6415 := stateFrom [31, 3, 1, 0] 13958643734 2415919176
def cert6415 : SearchTree := .node [(7, .node []), (8, .node []), (17, .node []), (18, .node []), (27, .node []), (29, .node [])]
theorem tree6415 : Closed state6415 := by
  apply closeTree state6415 [] cert6415
  · simp
  · decide
def state6416 := stateFrom [3, 1, 0] 12884901894 2147483656
def cert6416 : SearchTree := .node [(6, .hole 0), (7, .hole 1), (8, .hole 2), (9, .hole 3), (10, .hole 4), (11, .hole 5), (12, .hole 6), (13, .hole 7), (14, .hole 8), (15, .hole 9), (16, .hole 10), (17, .node [(4, .node []), (5, .node []), (10, .node []), (15, .node []), (21, .node []), (22, .node []), (27, .node [])]), (18, .hole 11), (20, .hole 12), (21, .hole 13), (22, .hole 14), (23, .hole 15), (24, .hole 16), (25, .hole 17), (26, .hole 18), (27, .hole 19), (28, .hole 20), (29, .hole 21), (30, .hole 22), (31, .hole 23)]
theorem tree6416 : Closed state6416 := by
  apply closeTree state6416 [state4478, state4547, state4601, state4697, state4771, state4860, state4938, state5074, state5130, state5201, state5266, state5421, state5658, state5739, state5830, state5908, state5982, state6047, state6098, state6183, state6263, state6330, state6370, state6415] cert6416
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree4478
    · exact tree4547
    · exact tree4601
    · exact tree4697
    · exact tree4771
    · exact tree4860
    · exact tree4938
    · exact tree5074
    · exact tree5130
    · exact tree5201
    · exact tree5266
    · exact tree5421
    · exact tree5658
    · exact tree5739
    · exact tree5830
    · exact tree5908
    · exact tree5982
    · exact tree6047
    · exact tree6098
    · exact tree6183
    · exact tree6263
    · exact tree6330
    · exact tree6370
    · exact tree6415
  · decide
def state6482 := stateFrom [6, 5, 8, 4, 1, 0] 15166603406 1946157424
def cert6482 : SearchTree := .node [(27, .node [(25, .node [(29, .node []), (30, .node [])]), (26, .node [(30, .node [])]), (29, .node []), (30, .node [])])]
theorem tree6482 : Closed state6482 := by
  apply closeTree state6482 [] cert6482
  · simp
  · decide
def state6500 := stateFrom [5, 8, 4, 1, 0] 10871636106 1677721904
def cert6500 : SearchTree := .node [(6, .hole 0), (11, .node [])]
theorem tree6500 : Closed state6500 := by
  apply closeTree state6500 [state6482] cert6500
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6482
  · decide
def state6556 := stateFrom [18, 8, 4, 1, 0] 10889479306 1141309712
def cert6556 : SearchTree := .node []
theorem tree6556 : Closed state6556 := by
  apply closeTree state6556 [] cert6556
  · simp
  · decide
def state6561 := stateFrom [23, 8, 4, 1, 0] 10872193162 1153440016
def cert6561 : SearchTree := .node []
theorem tree6561 : Closed state6561 := by
  apply closeTree state6561 [] cert6561
  · simp
  · decide
def state6566 := stateFrom [8, 4, 1, 0] 10871636106 1140850960
def cert6566 : SearchTree := .node [(5, .hole 0), (6, .node []), (9, .node [(10, .node []), (11, .node [])]), (10, .node [(11, .node [])]), (11, .node []), (15, .node []), (18, .hole 1), (23, .hole 2)]
theorem tree6566 : Closed state6566 := by
  apply closeTree state6566 [state6500, state6556, state6561] cert6566
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree6500
    · exact tree6556
    · exact tree6561
  · decide
def state6597 := stateFrom [6, 9, 4, 1, 0] 15099494670 1912603248
def cert6597 : SearchTree := .node [(7, .node [(26, .node [(25, .node []), (28, .node []), (29, .node [])]), (31, .node [(28, .node []), (29, .node [])])])]
theorem tree6597 : Closed state6597 := by
  apply closeTree state6597 [] cert6597
  · simp
  · decide
def state6631 := stateFrom [9, 4, 1, 0] 10804527370 1644167728
def cert6631 : SearchTree := .node [(6, .hole 0), (7, .node []), (10, .node []), (12, .node []), (30, .node [])]
theorem tree6631 : Closed state6631 := by
  apply closeTree state6631 [state6597] cert6631
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6597
  · decide
def state6666 := stateFrom [10, 4, 1, 0] 10770973194 1358955600
def cert6666 : SearchTree := .node [(7, .node []), (11, .node []), (13, .node []), (29, .node [])]
theorem tree6666 : Closed state6666 := by
  apply closeTree state6666 [] cert6666
  · simp
  · decide
def state6700 := stateFrom [11, 4, 1, 0] 10754196490 1216350352
def cert6700 : SearchTree := .node [(5, .node []), (9, .node []), (14, .node []), (21, .node []), (28, .node [])]
theorem tree6700 : Closed state6700 := by
  apply closeTree state6700 [] cert6700
  · simp
  · decide
def state6749 := stateFrom [12, 4, 1, 0] 10745808906 1145049360
def cert6749 : SearchTree := .node [(5, .node []), (7, .node []), (9, .node []), (13, .node []), (15, .node []), (25, .node []), (27, .node [])]
theorem tree6749 : Closed state6749 := by
  apply closeTree state6749 [] cert6749
  · simp
  · decide
def state6788 := stateFrom [13, 4, 1, 0] 10741616650 1109402128
def cert6788 : SearchTree := .node [(5, .node []), (10, .node []), (14, .node []), (15, .node []), (16, .node [])]
theorem tree6788 : Closed state6788 := by
  apply closeTree state6788 [] cert6788
  · simp
  · decide
def state6827 := stateFrom [14, 4, 1, 0] 10739523594 1091585040
def cert6827 : SearchTree := .node [(11, .node []), (15, .node []), (17, .node []), (25, .node [(26, .node [])]), (26, .node [])]
theorem tree6827 : Closed state6827 := by
  apply closeTree state6827 [] cert6827
  · simp
  · decide
def state6858 := stateFrom [15, 4, 1, 0] 10738483210 1082689552
def cert6858 : SearchTree := .node [(5, .node []), (9, .node []), (10, .node []), (18, .node [])]
theorem tree6858 : Closed state6858 := by
  apply closeTree state6858 [] cert6858
  · simp
  · decide
def state6913 := stateFrom [16, 4, 1, 0] 10737975306 1078267920
def cert6913 : SearchTree := .node [(5, .node []), (7, .node []), (10, .node []), (13, .node []), (17, .node []), (18, .node []), (23, .node []), (27, .node [])]
theorem tree6913 : Closed state6913 := by
  apply closeTree state6913 [] cert6913
  · simp
  · decide
end E34C.Sorted34

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state6949 := stateFrom [17, 4, 1, 0] 10737745930 1075978256
def cert6949 : SearchTree := .node [(5, .node []), (14, .node []), (20, .node []), (22, .node [])]
theorem tree6949 : Closed state6949 := by
  apply closeTree state6949 [] cert6949
  · simp
  · decide
def state6999 := stateFrom [18, 4, 1, 0] 10737549322 1075134480
def cert6999 : SearchTree := .node [(5, .node []), (7, .node []), (11, .node []), (15, .node []), (16, .node []), (21, .node []), (25, .node []), (28, .node [])]
theorem tree6999 : Closed state6999 := by
  apply closeTree state6999 [] cert6999
  · simp
  · decide
def state7083 := stateFrom [22, 20, 19, 4, 1, 0] 15032713230 1081667600
def cert7083 : SearchTree := .node [(31, .node [(14, .node []), (15, .node [(30, .node [])]), (29, .node []), (30, .node [])])]
theorem tree7083 : Closed state7083 := by
  apply closeTree state7083 [] cert7083
  · simp
  · decide
def state7089 := stateFrom [20, 19, 4, 1, 0] 10737745930 1075363856
def cert7089 : SearchTree := .node [(21, .node [(31, .node [(13, .node []), (14, .node []), (15, .node [(30, .node [])]), (30, .node [])])]), (22, .hole 0)]
theorem tree7089 : Closed state7089 := by
  apply closeTree state7089 [state7083] cert7089
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree7083
  · decide
def state7113 := stateFrom [21, 19, 4, 1, 0] 15032844302 1077469200
def cert7113 : SearchTree := .node [(22, .node [(31, .node [(14, .node []), (15, .node [(30, .node [])]), (30, .node [])])])]
theorem tree7113 : Closed state7113 := by
  apply closeTree state7113 [] cert7113
  · simp
  · decide
def state7124 := stateFrom [19, 4, 1, 0] 10737745930 1074298896
def cert7124 : SearchTree := .node [(5, .node [(22, .node [])]), (6, .node []), (7, .node []), (13, .node []), (20, .hole 0), (21, .hole 1), (22, .node [])]
theorem tree7124 : Closed state7124 := by
  apply closeTree state7124 [state7089, state7113] cert7124
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree7089
    · exact tree7113
  · decide
def state7183 := stateFrom [20, 4, 1, 0] 10737975306 1075134480
def cert7183 : SearchTree := .node [(5, .node []), (7, .node []), (12, .node []), (17, .node []), (21, .node [(23, .node [(15, .node [])])]), (23, .node [])]
theorem tree7183 : Closed state7183 := by
  apply closeTree state7183 [] cert7183
  · simp
  · decide
def state7248 := stateFrom [22, 21, 4, 1, 0] 10738810890 1080176656
def cert7248 : SearchTree := .node [(23, .node [])]
theorem tree7248 : Closed state7248 := by
  apply closeTree state7248 [] cert7248
  · simp
  · decide
def state7254 := stateFrom [24, 21, 4, 1, 0] 10738483210 1101147152
def cert7254 : SearchTree := .node []
theorem tree7254 : Closed state7254 := by
  apply closeTree state7254 [] cert7254
  · simp
  · decide
def state7259 := stateFrom [21, 4, 1, 0] 10738483210 1075978256
def cert7259 : SearchTree := .node [(5, .node [(6, .node []), (23, .node [])]), (6, .node [(22, .node [])]), (7, .node []), (18, .node []), (22, .hole 0), (23, .node []), (24, .hole 1)]
theorem tree7259 : Closed state7259 := by
  apply closeTree state7259 [state7248, state7254] cert7259
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree7248
    · exact tree7254
  · decide
def state7286 := stateFrom [22, 4, 1, 0] 10739523594 1078267920
def cert7286 : SearchTree := .node [(5, .node []), (9, .node []), (23, .node []), (25, .node []), (30, .node [])]
theorem tree7286 : Closed state7286 := by
  apply closeTree state7286 [] cert7286
  · simp
  · decide
def state7320 := stateFrom [23, 4, 1, 0] 10741616650 1082689552
def cert7320 : SearchTree := .node [(5, .node []), (20, .node []), (21, .node []), (26, .node [])]
theorem tree7320 : Closed state7320 := by
  apply closeTree state7320 [] cert7320
  · simp
  · decide
def state7361 := stateFrom [24, 4, 1, 0] 10745808906 1091585040
def cert7361 : SearchTree := .node [(5, .node []), (7, .node []), (13, .node []), (21, .node []), (25, .node []), (26, .node []), (27, .node [])]
theorem tree7361 : Closed state7361 := by
  apply closeTree state7361 [] cert7361
  · simp
  · decide
def state7407 := stateFrom [18, 25, 4, 1, 0] 10889479306 1109860880
def cert7407 : SearchTree := .node []
theorem tree7407 : Closed state7407 := by
  apply closeTree state7407 [] cert7407
  · simp
  · decide
def state7413 := stateFrom [26, 25, 4, 1, 0] 10758394890 1176511248
def cert7413 : SearchTree := .node []
theorem tree7413 : Closed state7413 := by
  apply closeTree state7413 [] cert7413
  · simp
  · decide
def state7415 := stateFrom [28, 25, 4, 1, 0] 10754196490 1512055504
def cert7415 : SearchTree := .node []
theorem tree7415 : Closed state7415 := by
  apply closeTree state7415 [] cert7415
  · simp
  · decide
def state7416 := stateFrom [25, 4, 1, 0] 10754196490 1109402128
def cert7416 : SearchTree := .node [(5, .node []), (14, .node [(15, .node [(23, .node []), (33, .node [])]), (26, .node [])]), (15, .node [(26, .node [])]), (18, .hole 0), (26, .hole 1), (28, .hole 2)]
theorem tree7416 : Closed state7416 := by
  apply closeTree state7416 [state7407, state7413, state7415] cert7416
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree7407
    · exact tree7413
    · exact tree7415
  · decide
def state7472 := stateFrom [27, 4, 1, 0] 10804527370 1216350352
def cert7472 : SearchTree := .node [(5, .node []), (12, .node []), (30, .node [])]
theorem tree7472 : Closed state7472 := by
  apply closeTree state7472 [] cert7472
  · simp
  · decide
def state7511 := stateFrom [28, 4, 1, 0] 10871636106 1358955600
def cert7511 : SearchTree := .node [(5, .node []), (11, .node []), (21, .node []), (25, .node []), (29, .node [])]
theorem tree7511 : Closed state7511 := by
  apply closeTree state7511 [] cert7511
  · simp
  · decide
def state7546 := stateFrom [29, 4, 1, 0] 11005853770 1644167728
def cert7546 : SearchTree := .node [(5, .node []), (10, .node []), (23, .node []), (26, .node []), (30, .node [])]
theorem tree7546 : Closed state7546 := by
  apply closeTree state7546 [] cert7546
  · simp
  · decide
def state7587 := stateFrom [30, 4, 1, 0] 11274289194 1140850960
def cert7587 : SearchTree := .node [(7, .node []), (9, .node []), (17, .node []), (25, .node []), (27, .node []), (28, .node [])]
theorem tree7587 : Closed state7587 := by
  apply closeTree state7587 [] cert7587
  · simp
  · decide
def state7654 := stateFrom [18, 32, 4, 1, 0] 10738483210 5637603412
def cert7654 : SearchTree := .node []
theorem tree7654 : Closed state7654 := by
  apply closeTree state7654 [] cert7654
  · simp
  · decide
def state7658 := stateFrom [20, 32, 4, 1, 0] 10741944330 5638766676
def cert7658 : SearchTree := .node []
theorem tree7658 : Closed state7658 := by
  apply closeTree state7658 [] cert7658
  · simp
  · decide
def state7661 := stateFrom [21, 32, 4, 1, 0] 10745939978 5640314964
def cert7661 : SearchTree := .node []
theorem tree7661 : Closed state7661 := by
  apply closeTree state7661 [] cert7661
  · simp
  · decide
def state7664 := stateFrom [23, 32, 4, 1, 0] 10771530250 5649733716
def cert7664 : SearchTree := .node []
theorem tree7664 : Closed state7664 := by
  apply closeTree state7664 [] cert7664
  · simp
  · decide
def state7666 := stateFrom [25, 32, 4, 1, 0] 10873741450 5687477844
def cert7666 : SearchTree := .node []
theorem tree7666 : Closed state7666 := by
  apply closeTree state7666 [] cert7666
  · simp
  · decide
def state7667 := stateFrom [27, 32, 4, 1, 0] 11282679850 5838471636
def cert7667 : SearchTree := .node []
theorem tree7667 : Closed state7667 := by
  apply closeTree state7667 [] cert7667
  · simp
  · decide
def state7668 := stateFrom [29, 32, 4, 1, 0] 10770973194 6174015604
def cert7668 : SearchTree := .node []
theorem tree7668 : Closed state7668 := by
  apply closeTree state7668 [] cert7668
  · simp
  · decide
end E34C.Sorted34
