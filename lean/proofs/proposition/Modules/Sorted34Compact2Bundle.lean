import Sorted34Compact0Bundle

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state1068 := stateFrom [21, 11, 2, 1, 0] 8607269890 4340083204
def cert1068 : SearchTree := .node [(26, .node [(5, .node []), (15, .node [(14, .node [])]), (24, .node []), (29, .node [])])]
theorem tree1068 : Closed state1068 := by
  apply closeTree state1068 [] cert1068
  · simp
  · decide
def state1072 := stateFrom [26, 11, 2, 1, 0] 8607269890 4404022020
def cert1072 : SearchTree := .node []
theorem tree1072 : Closed state1072 := by
  apply closeTree state1072 [] cert1072
  · simp
  · decide
def state1074 := stateFrom [28, 11, 2, 1, 0] 8673953026 4739566276
def cert1074 : SearchTree := .node []
theorem tree1074 : Closed state1074 := by
  apply closeTree state1074 [] cert1074
  · simp
  · decide
def state1076 := stateFrom [30, 11, 2, 1, 0] 8875705410 5947525684
def cert1076 : SearchTree := .node []
theorem tree1076 : Closed state1076 := by
  apply closeTree state1076 [] cert1076
  · simp
  · decide
def state1077 := stateFrom [31, 11, 2, 1, 0] 9144648738 7558138396
def cert1077 : SearchTree := .node []
theorem tree1077 : Closed state1077 := by
  apply closeTree state1077 [] cert1077
  · simp
  · decide
def state1079 := stateFrom [11, 2, 1, 0] 8606712834 4336912900
def cert1079 : SearchTree := .node [(3, .node []), (5, .node []), (7, .node [(12, .node [(29, .node [])])]), (8, .node []), (12, .hole 0), (14, .node []), (16, .node []), (19, .hole 1), (21, .hole 2), (26, .hole 3), (28, .hole 4), (30, .hole 5), (31, .hole 6)]
theorem tree1079 : Closed state1079 := by
  apply closeTree state1079 [state1030, state1045, state1068, state1072, state1074, state1076, state1077] cert1079
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1030
    · exact tree1045
    · exact tree1068
    · exact tree1072
    · exact tree1074
    · exact tree1076
    · exact tree1077
  · decide
def state1140 := stateFrom [15, 12, 2, 1, 0] 10747914250 4317565956
def cert1140 : SearchTree := .node []
theorem tree1140 : Closed state1140 := by
  apply closeTree state1140 [] cert1140
  · simp
  · decide
def state1145 := stateFrom [19, 12, 2, 1, 0] 8732674178 4316828676
def cert1145 : SearchTree := .node []
theorem tree1145 : Closed state1145 := by
  apply closeTree state1145 [] cert1145
  · simp
  · decide
def state1149 := stateFrom [20, 12, 2, 1, 0] 8665762050 4317565956
def cert1149 : SearchTree := .node []
theorem tree1149 : Closed state1149 := by
  apply closeTree state1149 [] cert1149
  · simp
  · decide
def state1153 := stateFrom [21, 12, 2, 1, 0] 8632437250 4319114244
def cert1153 : SearchTree := .node []
theorem tree1153 : Closed state1153 := by
  apply closeTree state1153 [] cert1153
  · simp
  · decide
def state1158 := stateFrom [25, 12, 2, 1, 0] 8600430594 4349498884
def cert1158 : SearchTree := .node []
theorem tree1158 : Closed state1158 := by
  apply closeTree state1158 [] cert1158
  · simp
  · decide
def state1161 := stateFrom [27, 12, 2, 1, 0] 8632437250 4517270916
def cert1161 : SearchTree := .node []
theorem tree1161 : Closed state1161 := by
  apply closeTree state1161 [] cert1161
  · simp
  · decide
def state1163 := stateFrom [28, 12, 2, 1, 0] 8665762050 4718597316
def cert1163 : SearchTree := .node []
theorem tree1163 : Closed state1163 := by
  apply closeTree state1163 [] cert1163
  · simp
  · decide
def state1164 := stateFrom [29, 12, 2, 1, 0] 8732674178 5121250404
def cert1164 : SearchTree := .node []
theorem tree1164 : Closed state1164 := by
  apply closeTree state1164 [] cert1164
  · simp
  · decide
def state1165 := stateFrom [30, 12, 2, 1, 0] 8867088450 5926556724
def cert1165 : SearchTree := .node []
theorem tree1165 : Closed state1165 := by
  apply closeTree state1165 [] cert1165
  · simp
  · decide
def state1168 := stateFrom [12, 2, 1, 0] 8598325250 4315943940
def cert1168 : SearchTree := .node [(3, .node []), (5, .node []), (7, .node []), (8, .node []), (13, .node [(19, .node [(17, .node [])]), (30, .node [])]), (15, .hole 0), (19, .hole 1), (20, .hole 2), (21, .hole 3), (25, .hole 4), (27, .hole 5), (28, .hole 6), (29, .hole 7), (30, .hole 8)]
theorem tree1168 : Closed state1168 := by
  apply closeTree state1168 [state1140, state1145, state1149, state1153, state1158, state1161, state1163, state1164, state1165] cert1168
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1140
    · exact tree1145
    · exact tree1149
    · exact tree1153
    · exact tree1158
    · exact tree1161
    · exact tree1163
    · exact tree1164
    · exact tree1165
  · decide
def state1224 := stateFrom [27, 13, 2, 1, 0] 8628752898 4506790276
def cert1224 : SearchTree := .node []
theorem tree1224 : Closed state1224 := by
  apply closeTree state1224 [] cert1224
  · simp
  · decide
def state1227 := stateFrom [30, 13, 2, 1, 0] 8862699586 5916076084
def cert1227 : SearchTree := .node []
theorem tree1227 : Closed state1227 := by
  apply closeTree state1227 [] cert1227
  · simp
  · decide
def state1230 := stateFrom [13, 2, 1, 0] 8594132994 4305463300
def cert1230 : SearchTree := .node [(3, .node []), (5, .node []), (8, .node [(14, .node [(28, .node [])])]), (14, .node []), (16, .node []), (19, .node []), (27, .hole 0), (30, .hole 1)]
theorem tree1230 : Closed state1230 := by
  apply closeTree state1230 [state1224, state1227] cert1230
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree1224
    · exact tree1227
  · decide
def state1293 := stateFrom [11, 14, 2, 1, 0] 10773078538 4325399556
def cert1293 : SearchTree := .node []
theorem tree1293 : Closed state1293 := by
  apply closeTree state1293 [] cert1293
  · simp
  · decide
def state1323 := stateFrom [15, 14, 2, 1, 0] 8592039938 4300787716
def cert1323 : SearchTree := .node [(23, .node [(8, .node []), (33, .node [(12, .node [])])]), (32, .node [])]
theorem tree1323 : Closed state1323 := by
  apply closeTree state1323 [] cert1323
  · simp
  · decide
def state1327 := stateFrom [17, 14, 2, 1, 0] 10740080650 4300689412
def cert1327 : SearchTree := .node []
theorem tree1327 : Closed state1327 := by
  apply closeTree state1327 [] cert1327
  · simp
  · decide
def state1330 := stateFrom [19, 14, 2, 1, 0] 9129041954 4301115396
def cert1330 : SearchTree := .node []
theorem tree1330 : Closed state1330 := by
  apply closeTree state1330 [] cert1330
  · simp
  · decide
def state1335 := stateFrom [20, 14, 2, 1, 0] 8860803138 4300787716
def cert1335 : SearchTree := .node []
theorem tree1335 : Closed state1335 := by
  apply closeTree state1335 [] cert1335
  · simp
  · decide
def state1340 := stateFrom [23, 14, 2, 1, 0] 8625594882 4308621316
def cert1340 : SearchTree := .node []
theorem tree1340 : Closed state1340 := by
  apply closeTree state1340 [] cert1340
  · simp
  · decide
def state1344 := stateFrom [25, 14, 2, 1, 0] 8600430594 4350563844
def cert1344 : SearchTree := .node []
theorem tree1344 : Closed state1344 := by
  apply closeTree state1344 [] cert1344
  · simp
  · decide
def state1347 := stateFrom [27, 14, 2, 1, 0] 8625594882 4501557636
def cert1347 : SearchTree := .node []
theorem tree1347 : Closed state1347 := by
  apply closeTree state1347 [] cert1347
  · simp
  · decide
def state1348 := stateFrom [29, 14, 2, 1, 0] 8726814850 5105537124
def cert1348 : SearchTree := .node []
theorem tree1348 : Closed state1348 := by
  apply closeTree state1348 [] cert1348
  · simp
  · decide
def state1350 := stateFrom [31, 14, 2, 1, 0] 9129041954 7521456156
def cert1350 : SearchTree := .node []
theorem tree1350 : Closed state1350 := by
  apply closeTree state1350 [] cert1350
  · simp
  · decide
def state1351 := stateFrom [32, 14, 2, 1, 0] 9666109458 6447714316
def cert1351 : SearchTree := .node []
theorem tree1351 : Closed state1351 := by
  apply closeTree state1351 [] cert1351
  · simp
  · decide
def state1352 := stateFrom [14, 2, 1, 0] 8592039938 4300230660
def cert1352 : SearchTree := .node [(3, .node [(27, .node [])]), (5, .node []), (6, .node []), (8, .node []), (9, .node [(15, .node [])]), (10, .node []), (11, .hole 0), (15, .hole 1), (17, .hole 2), (19, .hole 3), (20, .hole 4), (23, .hole 5), (25, .hole 6), (27, .hole 7), (29, .hole 8), (31, .hole 9), (32, .hole 10)]
theorem tree1352 : Closed state1352 := by
  apply closeTree state1352 [state1293, state1323, state1327, state1330, state1335, state1340, state1344, state1347, state1348, state1350, state1351] cert1352
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1293
    · exact tree1323
    · exact tree1327
    · exact tree1330
    · exact tree1335
    · exact tree1340
    · exact tree1344
    · exact tree1347
    · exact tree1348
    · exact tree1350
    · exact tree1351
  · decide
def state1408 := stateFrom [20, 16, 9, 15, 2, 1, 0] 8993652930 6017624884
def cert1408 : SearchTree := .node [(13, .node [(26, .node [])]), (19, .node []), (26, .node [])]
theorem tree1408 : Closed state1408 := by
  apply closeTree state1408 [] cert1408
  · simp
  · decide
def state1418 := stateFrom [27, 16, 9, 15, 2, 1, 0] 8993652930 4411210500
def cert1418 : SearchTree := .node [(13, .node [(26, .node [])]), (26, .node [])]
theorem tree1418 : Closed state1418 := by
  apply closeTree state1418 [] cert1418
  · simp
  · decide
def state1429 := stateFrom [33, 16, 9, 15, 2, 1, 0] 8993652930 6563014412
def cert1429 : SearchTree := .node [(13, .node [(26, .node [])]), (26, .node [])]
theorem tree1429 : Closed state1429 := by
  apply closeTree state1429 [] cert1429
  · simp
  · decide
def state1430 := stateFrom [16, 9, 15, 2, 1, 0] 8993652930 4398621444
def cert1430 : SearchTree := .node [(6, .node [(12, .node []), (13, .node [(26, .node [])]), (26, .node [])]), (20, .hole 0), (27, .hole 1), (33, .hole 2)]
theorem tree1430 : Closed state1430 := by
  apply closeTree state1430 [state1408, state1418, state1429] cert1430
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree1408
    · exact tree1418
    · exact tree1429
  · decide
def state1435 := stateFrom [9, 15, 2, 1, 0] 8993652930 4398293764
def cert1435 : SearchTree := .node [(16, .hole 0)]
theorem tree1435 : Closed state1435 := by
  apply closeTree state1435 [state1430] cert1435
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1430
  · decide
def state1463 := stateFrom [20, 22, 16, 15, 2, 1, 0] 8993652930 5912768564
def cert1463 : SearchTree := .node [(13, .node [(26, .node [])]), (19, .node []), (26, .node [])]
theorem tree1463 : Closed state1463 := by
  apply closeTree state1463 [] cert1463
  · simp
  · decide
def state1472 := stateFrom [27, 22, 16, 15, 2, 1, 0] 8993652930 4948081444
def cert1472 : SearchTree := .node [(13, .node [(26, .node [])]), (26, .node [])]
theorem tree1472 : Closed state1472 := by
  apply closeTree state1472 [] cert1472
  · simp
  · decide
def state1485 := stateFrom [33, 22, 16, 15, 2, 1, 0] 8993652930 6458161164
def cert1485 : SearchTree := .node [(13, .node [(26, .node [])]), (26, .node [])]
theorem tree1485 : Closed state1485 := by
  apply closeTree state1485 [] cert1485
  · simp
  · decide
def state1486 := stateFrom [22, 16, 15, 2, 1, 0] 8993652930 4302155780
def cert1486 : SearchTree := .node [(6, .node [(12, .node []), (13, .node [(26, .node [])]), (26, .node [])]), (20, .hole 0), (27, .hole 1), (33, .hole 2)]
theorem tree1486 : Closed state1486 := by
  apply closeTree state1486 [state1463, state1472, state1485] cert1486
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree1463
    · exact tree1472
    · exact tree1485
  · decide
def state1503 := stateFrom [16, 15, 2, 1, 0] 8590999554 4297957380
def cert1503 : SearchTree := .node [(22, .hole 0), (26, .node [(10, .node []), (23, .node [])])]
theorem tree1503 : Closed state1503 := by
  apply closeTree state1503 [state1486] cert1503
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1486
  · decide
def state1548 := stateFrom [13, 20, 29, 22, 15, 2, 1, 0] 8725217410 5149407844
def cert1548 : SearchTree := .node [(19, .node [(12, .node [])])]
theorem tree1548 : Closed state1548 := by
  apply closeTree state1548 [] cert1548
  · simp
  · decide
def state1554 := stateFrom [20, 29, 22, 15, 2, 1, 0] 8725217410 5141017188
def cert1554 : SearchTree := .node [(6, .node [(12, .node []), (19, .node [(5, .node []), (26, .node [])])]), (12, .node []), (13, .hole 0), (19, .node [])]
theorem tree1554 : Closed state1554 := by
  apply closeTree state1554 [state1548] cert1554
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1548
  · decide
end E34C.Sorted34

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state1567 := stateFrom [26, 29, 22, 15, 2, 1, 0] 8792326530 8387083900
def cert1567 : SearchTree := .node [(6, .node []), (18, .node []), (19, .node [])]
theorem tree1567 : Closed state1567 := by
  apply closeTree state1567 [] cert1567
  · simp
  · decide
def state1580 := stateFrom [27, 29, 22, 15, 2, 1, 0] 8725217410 5207798628
def cert1580 : SearchTree := .node [(10, .node []), (13, .node [(26, .node [(6, .node []), (12, .node [])])]), (26, .node [])]
theorem tree1580 : Closed state1580 := by
  apply closeTree state1580 [] cert1580
  · simp
  · decide
def state1597 := stateFrom [13, 33, 29, 22, 15, 2, 1, 0] 8725217410 8370633340
def cert1597 : SearchTree := .node [(19, .node [(12, .node [])]), (26, .node [(12, .node [])]), (32, .node [(12, .node [])])]
theorem tree1597 : Closed state1597 := by
  apply closeTree state1597 [] cert1597
  · simp
  · decide
def state1604 := stateFrom [19, 33, 29, 22, 15, 2, 1, 0] 8725217410 8353987708
def cert1604 : SearchTree := .node [(32, .node [(5, .node []), (12, .node [])])]
theorem tree1604 : Closed state1604 := by
  apply closeTree state1604 [] cert1604
  · simp
  · decide
def state1610 := stateFrom [32, 33, 29, 22, 15, 2, 1, 0] 8725217410 8353987708
def cert1610 : SearchTree := .node []
theorem tree1610 : Closed state1610 := by
  apply closeTree state1610 [] cert1610
  · simp
  · decide
def state1611 := stateFrom [33, 29, 22, 15, 2, 1, 0] 8725217410 8337078396
def cert1611 : SearchTree := .node [(6, .node [(19, .node [(5, .node [])]), (32, .node [(5, .node [])])]), (13, .hole 0), (19, .hole 1), (26, .node [(32, .node [(12, .node [])])]), (32, .hole 2)]
theorem tree1611 : Closed state1611 := by
  apply closeTree state1611 [state1597, state1604, state1610] cert1611
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree1597
    · exact tree1604
    · exact tree1610
  · decide
def state1612 := stateFrom [29, 22, 15, 2, 1, 0] 8725217410 5107134564
def cert1612 : SearchTree := .node [(7, .node [(6, .node [])]), (17, .node [(10, .node [(31, .node [])]), (24, .node []), (31, .node [])]), (20, .hole 0), (26, .hole 1), (27, .hole 2), (33, .hole 3)]
theorem tree1612 : Closed state1612 := by
  apply closeTree state1612 [state1554, state1567, state1580, state1611] cert1612
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree1554
    · exact tree1567
    · exact tree1580
    · exact tree1611
  · decide
def state1615 := stateFrom [22, 15, 2, 1, 0] 8725217410 4301828100
def cert1615 : SearchTree := .node [(29, .hole 0)]
theorem tree1615 : Closed state1615 := by
  apply closeTree state1615 [state1612] cert1615
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1612
  · decide
def state1623 := stateFrom [26, 15, 2, 1, 0] 8616168450 4398293764
def cert1623 : SearchTree := .node []
theorem tree1623 : Closed state1623 := by
  apply closeTree state1623 [] cert1623
  · simp
  · decide
def state1625 := stateFrom [29, 15, 2, 1, 0] 8725217410 5102936164
def cert1625 : SearchTree := .node []
theorem tree1625 : Closed state1625 := by
  apply closeTree state1625 [] cert1625
  · simp
  · decide
def state1626 := stateFrom [31, 15, 2, 1, 0] 9128198178 7518855196
def cert1626 : SearchTree := .node []
theorem tree1626 : Closed state1626 := by
  apply closeTree state1626 [] cert1626
  · simp
  · decide
def state1627 := stateFrom [32, 15, 2, 1, 0] 9664872466 6445113356
def cert1627 : SearchTree := .node []
theorem tree1627 : Closed state1627 := by
  apply closeTree state1627 [] cert1627
  · simp
  · decide
def state1628 := stateFrom [15, 2, 1, 0] 8590999554 4297629700
def cert1628 : SearchTree := .node [(3, .node [(26, .node [(33, .node [])])]), (5, .node []), (7, .node []), (9, .hole 0), (12, .node []), (16, .hole 1), (19, .node []), (22, .hole 2), (24, .node []), (26, .hole 3), (29, .hole 4), (31, .hole 5), (32, .hole 6)]
theorem tree1628 : Closed state1628 := by
  apply closeTree state1628 [state1435, state1503, state1615, state1623, state1625, state1626, state1627] cert1628
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1435
    · exact tree1503
    · exact tree1615
    · exact tree1623
    · exact tree1625
    · exact tree1626
    · exact tree1627
  · decide
def state1693 := stateFrom [17, 16, 2, 1, 0] 8590491650 4296491012
def cert1693 : SearchTree := .node [(21, .node [(33, .node [])])]
theorem tree1693 : Closed state1693 := by
  apply closeTree state1693 [] cert1693
  · simp
  · decide
def state1747 := stateFrom [31, 21, 16, 2, 1, 0] 9144140834 7519690780
def cert1747 : SearchTree := .node [(5, .node []), (10, .node []), (24, .node [(14, .node [])]), (29, .node [])]
theorem tree1747 : Closed state1747 := by
  apply closeTree state1747 [] cert1747
  · simp
  · decide
def state1748 := stateFrom [21, 16, 2, 1, 0] 9127362594 4298465284
def cert1748 : SearchTree := .node [(26, .node [(5, .node []), (10, .node []), (24, .node [(14, .node [])]), (29, .node [])]), (31, .hole 0)]
theorem tree1748 : Closed state1748 := by
  apply closeTree state1748 [state1747] cert1748
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1747
  · decide
def state1776 := stateFrom [26, 16, 2, 1, 0] 8607269890 4397024004
def cert1776 : SearchTree := .node [(31, .node [(5, .node []), (10, .node []), (24, .node [(14, .node [])]), (29, .node [])])]
theorem tree1776 : Closed state1776 := by
  apply closeTree state1776 [] cert1776
  · simp
  · decide
def state1780 := stateFrom [31, 16, 2, 1, 0] 9127362594 7517585436
def cert1780 : SearchTree := .node []
theorem tree1780 : Closed state1780 := by
  apply closeTree state1780 [] cert1780
  · simp
  · decide
def state1781 := stateFrom [16, 2, 1, 0] 8590491650 4296359940
def cert1781 : SearchTree := .node [(3, .node []), (5, .node []), (6, .node []), (9, .node []), (11, .node []), (13, .node []), (17, .hole 0), (21, .hole 1), (23, .node []), (26, .hole 2), (29, .node []), (31, .hole 3)]
theorem tree1781 : Closed state1781 := by
  apply closeTree state1781 [state1693, state1748, state1776, state1780] cert1781
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree1693
    · exact tree1748
    · exact tree1776
    · exact tree1780
  · decide
def state1847 := stateFrom [20, 17, 2, 1, 0] 10737745930 4296720388
def cert1847 : SearchTree := .node []
theorem tree1847 : Closed state1847 := by
  apply closeTree state1847 [] cert1847
  · simp
  · decide
def state1851 := stateFrom [22, 17, 2, 1, 0] 9128198178 4301959172
def cert1851 : SearchTree := .node []
theorem tree1851 : Closed state1851 := by
  apply closeTree state1851 [] cert1851
  · simp
  · decide
def state1857 := stateFrom [25, 17, 2, 1, 0] 8665762050 4345988612
def cert1857 : SearchTree := .node []
theorem tree1857 : Closed state1857 := by
  apply closeTree state1857 [] cert1857
  · simp
  · decide
def state1859 := stateFrom [27, 17, 2, 1, 0] 8640595458 4496982404
def cert1859 : SearchTree := .node []
theorem tree1859 : Closed state1859 := by
  apply closeTree state1859 [] cert1859
  · simp
  · decide
def state1860 := stateFrom [28, 17, 2, 1, 0] 8665762050 4698308804
def cert1860 : SearchTree := .node []
theorem tree1860 : Closed state1860 := by
  apply closeTree state1860 [] cert1860
  · simp
  · decide
def state1861 := stateFrom [29, 17, 2, 1, 0] 8728678530 5100961892
def cert1861 : SearchTree := .node []
theorem tree1861 : Closed state1861 := by
  apply closeTree state1861 [] cert1861
  · simp
  · decide
def state1863 := stateFrom [31, 17, 2, 1, 0] 9128198178 7516880924
def cert1863 : SearchTree := .node []
theorem tree1863 : Closed state1863 := by
  apply closeTree state1863 [] cert1863
  · simp
  · decide
def state1864 := stateFrom [17, 2, 1, 0] 8590262274 4295655428
def cert1864 : SearchTree := .node [(3, .node []), (5, .node []), (7, .node []), (8, .node []), (10, .node []), (11, .node []), (12, .node []), (14, .node []), (20, .hole 0), (22, .hole 1), (25, .hole 2), (27, .hole 3), (28, .hole 4), (29, .hole 5), (31, .hole 6)]
theorem tree1864 : Closed state1864 := by
  apply closeTree state1864 [state1847, state1851, state1857, state1859, state1860, state1861, state1863] cert1864
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1847
    · exact tree1851
    · exact tree1857
    · exact tree1859
    · exact tree1860
    · exact tree1861
    · exact tree1863
  · decide
def state1945 := stateFrom [6, 18, 2, 1, 0] 9668005906 5100601444
def cert1945 : SearchTree := .node []
theorem tree1945 : Closed state1945 := by
  apply closeTree state1945 [] cert1945
  · simp
  · decide
def state1968 := stateFrom [7, 18, 2, 1, 0] 9135327266 4697948356
def cert1968 : SearchTree := .node [(19, .node [(11, .node [(28, .node [])]), (22, .node [])])]
theorem tree1968 : Closed state1968 := by
  apply closeTree state1968 [] cert1968
  · simp
  · decide
def state1979 := stateFrom [8, 18, 2, 1, 0] 8875279426 4496621956
def cert1979 : SearchTree := .node []
theorem tree1979 : Closed state1979 := by
  apply closeTree state1979 [] cert1979
  · simp
  · decide
def state1991 := stateFrom [10, 18, 2, 1, 0] 8657174786 4345628164
def cert1991 : SearchTree := .node []
theorem tree1991 : Closed state1991 := by
  apply closeTree state1991 [] cert1991
  · simp
  · decide
def state2017 := stateFrom [33, 19, 11, 18, 2, 1, 0] 8824947586 6473767948
def cert2017 : SearchTree := .node [(16, .node [(32, .node [])]), (24, .node []), (32, .node [])]
theorem tree2017 : Closed state2017 := by
  apply closeTree state2017 [] cert2017
  · simp
  · decide
def state2018 := stateFrom [19, 11, 18, 2, 1, 0] 8824947586 4321020932
def cert2018 : SearchTree := .node [(7, .node [(15, .node []), (16, .node []), (24, .node [])]), (33, .hole 0)]
theorem tree2018 : Closed state2018 := by
  apply closeTree state2018 [state2017] cert2018
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2017
  · decide
def state2023 := stateFrom [11, 18, 2, 1, 0] 8757838466 4320463876
def cert2023 : SearchTree := .node [(19, .hole 0)]
theorem tree2023 : Closed state2023 := by
  apply closeTree state2023 [state2018] cert2023
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2018
  · decide
def state2043 := stateFrom [12, 18, 2, 1, 0] 8875279426 4307884036
def cert2043 : SearchTree := .node [(19, .node [(10, .node []), (27, .node [])])]
theorem tree2043 : Closed state2043 := by
  apply closeTree state2043 [] cert2043
  · simp
  · decide
end E34C.Sorted34
