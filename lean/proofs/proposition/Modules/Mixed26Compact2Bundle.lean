import Mixed26Compact0Bundle

namespace E34C.Mixed26
set_option maxRecDepth 10000
def state1111 := stateFrom [14, 10, 1, 0] 33694210 4281360
def cert1111 : SearchTree := .node [(23, .node [])]
theorem tree1111 : Closed state1111 := by
  apply closeTree state1111 [] cert1111
  · simp
  · decide
def state1116 := stateFrom [16, 10, 1, 0] 33720834 1115200
def cert1116 : SearchTree := .node []
theorem tree1116 : Closed state1116 := by
  apply closeTree state1116 [] cert1116
  · simp
  · decide
def state1133 := stateFrom [18, 10, 1, 0] 33686018 328960
def cert1133 : SearchTree := .node [(11, .node []), (14, .node []), (19, .node [])]
theorem tree1133 : Closed state1133 := by
  apply closeTree state1133 [] cert1133
  · simp
  · decide
def state1140 := stateFrom [20, 10, 1, 0] 34210434 1115200
def cert1140 : SearchTree := .node [(11, .node [])]
theorem tree1140 : Closed state1140 := by
  apply closeTree state1140 [] cert1140
  · simp
  · decide
def state1148 := stateFrom [22, 10, 1, 0] 35783202 4281360
def cert1148 : SearchTree := .node []
theorem tree1148 : Closed state1148 := by
  apply closeTree state1148 [] cert1148
  · simp
  · decide
def state1154 := stateFrom [23, 10, 1, 0] 37880338 8463368
def cert1154 : SearchTree := .node []
theorem tree1154 : Closed state1154 := by
  apply closeTree state1154 [] cert1154
  · simp
  · decide
def state1161 := stateFrom [24, 10, 1, 0] 42074634 16864260
def cert1161 : SearchTree := .node []
theorem tree1161 : Closed state1161 := by
  apply closeTree state1161 [] cert1161
  · simp
  · decide
def state1162 := stateFrom [10, 1, 0] 33686018 66560
def cert1162 : SearchTree := .node [(2, .node [(3, .node []), (11, .node []), (19, .node [])]), (3, .node []), (4, .node []), (5, .hole 0), (6, .node []), (8, .node []), (12, .hole 1), (13, .hole 2), (14, .hole 3), (16, .hole 4), (18, .hole 5), (20, .hole 6), (22, .hole 7), (23, .hole 8), (24, .hole 9)]
theorem tree1162 : Closed state1162 := by
  apply closeTree state1162 [state1081, state1099, state1105, state1111, state1116, state1133, state1140, state1148, state1154, state1161] cert1162
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1081
    · exact tree1099
    · exact tree1105
    · exact tree1111
    · exact tree1116
    · exact tree1133
    · exact tree1140
    · exact tree1148
    · exact tree1154
    · exact tree1161
  · decide
def state1211 := stateFrom [13, 11, 1, 0] 33641474 16820228
def cert1211 : SearchTree := .node []
theorem tree1211 : Closed state1211 := by
  apply closeTree state1211 [] cert1211
  · simp
  · decide
def state1217 := stateFrom [14, 11, 1, 0] 33629186 8443912
def cert1217 : SearchTree := .node [(24, .node [])]
theorem tree1217 : Closed state1217 := by
  apply closeTree state1217 [] cert1217
  · simp
  · decide
def state1221 := stateFrom [15, 11, 1, 0] 33641474 4229136
def cert1221 : SearchTree := .node []
theorem tree1221 : Closed state1221 := by
  apply closeTree state1221 [] cert1221
  · simp
  · decide
def state1233 := stateFrom [17, 11, 1, 0] 33620994 1215040
def cert1233 : SearchTree := .node [(12, .node [])]
theorem tree1233 : Closed state1233 := by
  apply closeTree state1233 [] cert1233
  · simp
  · decide
def state1238 := stateFrom [18, 11, 1, 0] 33752578 821632
def cert1238 : SearchTree := .node []
theorem tree1238 : Closed state1238 := by
  apply closeTree state1238 [] cert1238
  · simp
  · decide
def state1244 := stateFrom [20, 11, 1, 0] 34145410 1215040
def cert1244 : SearchTree := .node []
theorem tree1244 : Closed state1244 := by
  apply closeTree state1244 [] cert1244
  · simp
  · decide
def state1247 := stateFrom [22, 11, 1, 0] 35718178 4229136
def cert1247 : SearchTree := .node [(12, .node [])]
theorem tree1247 : Closed state1247 := by
  apply closeTree state1247 [] cert1247
  · simp
  · decide
def state1254 := stateFrom [24, 11, 1, 0] 42009610 16820228
def cert1254 : SearchTree := .node [(14, .node [])]
theorem tree1254 : Closed state1254 := by
  apply closeTree state1254 [] cert1254
  · simp
  · decide
def state1255 := stateFrom [11, 1, 0] 33620994 34816
def cert1255 : SearchTree := .node [(2, .node [(3, .node []), (12, .node []), (18, .node [])]), (3, .node []), (5, .node []), (7, .node []), (9, .node []), (13, .hole 0), (14, .hole 1), (15, .hole 2), (17, .hole 3), (18, .hole 4), (20, .hole 5), (22, .hole 6), (24, .hole 7)]
theorem tree1255 : Closed state1255 := by
  apply closeTree state1255 [state1211, state1217, state1221, state1233, state1238, state1244, state1247, state1254] cert1255
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1211
    · exact tree1217
    · exact tree1221
    · exact tree1233
    · exact tree1238
    · exact tree1244
    · exact tree1247
    · exact tree1254
  · decide
def state1295 := stateFrom [6, 12, 1, 0] 35686434 1069120
def cert1295 : SearchTree := .node [(7, .node []), (17, .node [])]
theorem tree1295 : Closed state1295 := by
  apply closeTree state1295 [] cert1295
  · simp
  · decide
def state1307 := stateFrom [8, 12, 1, 0] 34113666 4477200
def cert1307 : SearchTree := .node []
theorem tree1307 : Closed state1307 := by
  apply closeTree state1307 [] cert1307
  · simp
  · decide
def state1313 := stateFrom [10, 12, 1, 0] 33720834 16864260
def cert1313 : SearchTree := .node []
theorem tree1313 : Closed state1313 := by
  apply closeTree state1313 [] cert1313
  · simp
  · decide
def state1316 := stateFrom [14, 12, 1, 0] 33597442 16797700
def cert1316 : SearchTree := .node []
theorem tree1316 : Closed state1316 := by
  apply closeTree state1316 [] cert1316
  · simp
  · decide
def state1328 := stateFrom [16, 12, 1, 0] 33589250 4281360
def cert1328 : SearchTree := .node [(14, .node []), (17, .node [])]
theorem tree1328 : Closed state1328 := by
  apply closeTree state1328 [] cert1328
  · simp
  · decide
def state1332 := stateFrom [17, 12, 1, 0] 33655810 2249248
def cert1332 : SearchTree := .node []
theorem tree1332 : Closed state1332 := by
  apply closeTree state1332 [] cert1332
  · simp
  · decide
def state1338 := stateFrom [18, 12, 1, 0] 33720834 1331520
def cert1338 : SearchTree := .node []
theorem tree1338 : Closed state1338 := by
  apply closeTree state1338 [] cert1338
  · simp
  · decide
def state1343 := stateFrom [19, 12, 1, 0] 33851650 544896
def cert1343 : SearchTree := .node [(20, .node [])]
theorem tree1343 : Closed state1343 := by
  apply closeTree state1343 [] cert1343
  · simp
  · decide
def state1349 := stateFrom [20, 12, 1, 0] 34113666 1331520
def cert1349 : SearchTree := .node []
theorem tree1349 : Closed state1349 := by
  apply closeTree state1349 [] cert1349
  · simp
  · decide
def state1355 := stateFrom [21, 12, 1, 0] 34637890 2249248
def cert1355 : SearchTree := .node []
theorem tree1355 : Closed state1355 := by
  apply closeTree state1355 [] cert1355
  · simp
  · decide
def state1362 := stateFrom [22, 12, 1, 0] 35686434 4281360
def cert1362 : SearchTree := .node [(7, .node []), (17, .node [])]
theorem tree1362 : Closed state1362 := by
  apply closeTree state1362 [] cert1362
  · simp
  · decide
def state1369 := stateFrom [24, 12, 1, 0] 41977866 16797700
def cert1369 : SearchTree := .node [(13, .node [])]
theorem tree1369 : Closed state1369 := by
  apply closeTree state1369 [] cert1369
  · simp
  · decide
def state1370 := stateFrom [12, 1, 0] 33589250 20480
def cert1370 : SearchTree := .node [(2, .node [(13, .node []), (17, .node [])]), (3, .node [(14, .node [])]), (4, .node []), (5, .node []), (6, .hole 0), (7, .node []), (8, .hole 1), (10, .hole 2), (14, .hole 3), (16, .hole 4), (17, .hole 5), (18, .hole 6), (19, .hole 7), (20, .hole 8), (21, .hole 9), (22, .hole 10), (24, .hole 11)]
theorem tree1370 : Closed state1370 := by
  apply closeTree state1370 [state1295, state1307, state1313, state1316, state1328, state1332, state1338, state1343, state1349, state1355, state1362, state1369] cert1370
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1295
    · exact tree1307
    · exact tree1313
    · exact tree1316
    · exact tree1328
    · exact tree1332
    · exact tree1338
    · exact tree1343
    · exact tree1349
    · exact tree1355
    · exact tree1362
    · exact tree1369
  · decide
def state1414 := stateFrom [9, 13, 1, 0] 33837314 4334096
def cert1414 : SearchTree := .node []
theorem tree1414 : Closed state1414 := by
  apply closeTree state1414 [] cert1414
  · simp
  · decide
def state1420 := stateFrom [10, 13, 1, 0] 33706498 8463368
def cert1420 : SearchTree := .node []
theorem tree1420 : Closed state1420 := by
  apply closeTree state1420 [] cert1420
  · simp
  · decide
def state1424 := stateFrom [11, 13, 1, 0] 33641474 16820228
def cert1424 : SearchTree := .node []
theorem tree1424 : Closed state1424 := by
  apply closeTree state1424 [] cert1424
  · simp
  · decide
def state1435 := stateFrom [15, 13, 1, 0] 33574914 16820228
def cert1435 : SearchTree := .node [(3, .node []), (16, .node [])]
theorem tree1435 : Closed state1435 := by
  apply closeTree state1435 [] cert1435
  · simp
  · decide
def state1440 := stateFrom [16, 13, 1, 0] 33609730 8463368
def cert1440 : SearchTree := .node []
theorem tree1440 : Closed state1440 := by
  apply closeTree state1440 [] cert1440
  · simp
  · decide
def state1445 := stateFrom [17, 13, 1, 0] 33641474 4334096
def cert1445 : SearchTree := .node []
theorem tree1445 : Closed state1445 := by
  apply closeTree state1445 [] cert1445
  · simp
  · decide
def state1449 := stateFrom [18, 13, 1, 0] 33706498 2367776
def cert1449 : SearchTree := .node []
theorem tree1449 : Closed state1449 := by
  apply closeTree state1449 [] cert1449
  · simp
  · decide
def state1455 := stateFrom [19, 13, 1, 0] 33837314 1581248
def cert1455 : SearchTree := .node []
theorem tree1455 : Closed state1455 := by
  apply closeTree state1455 [] cert1455
  · simp
  · decide
def state1461 := stateFrom [21, 13, 1, 0] 34623554 2367776
def cert1461 : SearchTree := .node []
theorem tree1461 : Closed state1461 := by
  apply closeTree state1461 [] cert1461
  · simp
  · decide
def state1465 := stateFrom [22, 13, 1, 0] 35672098 4334096
def cert1465 : SearchTree := .node []
theorem tree1465 : Closed state1465 := by
  apply closeTree state1465 [] cert1465
  · simp
  · decide
def state1472 := stateFrom [23, 13, 1, 0] 37769234 8463368
def cert1472 : SearchTree := .node []
theorem tree1472 : Closed state1472 := by
  apply closeTree state1472 [] cert1472
  · simp
  · decide
def state1476 := stateFrom [24, 13, 1, 0] 41963530 16820228
def cert1476 : SearchTree := .node []
theorem tree1476 : Closed state1476 := by
  apply closeTree state1476 [] cert1476
  · simp
  · decide
def state1477 := stateFrom [13, 1, 0] 33574914 8192
def cert1477 : SearchTree := .node [(2, .node [(3, .node []), (16, .node [])]), (3, .node []), (4, .node []), (5, .node []), (6, .node []), (8, .node []), (9, .hole 0), (10, .hole 1), (11, .hole 2), (15, .hole 3), (16, .hole 4), (17, .hole 5), (18, .hole 6), (19, .hole 7), (21, .hole 8), (22, .hole 9), (23, .hole 10), (24, .hole 11)]
theorem tree1477 : Closed state1477 := by
  apply closeTree state1477 [state1414, state1420, state1424, state1435, state1440, state1445, state1449, state1455, state1461, state1465, state1472, state1476] cert1477
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1414
    · exact tree1420
    · exact tree1424
    · exact tree1435
    · exact tree1440
    · exact tree1445
    · exact tree1449
    · exact tree1455
    · exact tree1461
    · exact tree1465
    · exact tree1472
    · exact tree1476
  · decide
def state1504 := stateFrom [4, 14, 1, 0] 41951242 4281360
def cert1504 : SearchTree := .node [(17, .node [])]
theorem tree1504 : Closed state1504 := by
  apply closeTree state1504 [] cert1504
  · simp
  · decide
def state1508 := stateFrom [5, 14, 1, 0] 37756946 2249248
def cert1508 : SearchTree := .node [(18, .node [])]
theorem tree1508 : Closed state1508 := by
  apply closeTree state1508 [] cert1508
  · simp
  · decide
def state1515 := stateFrom [6, 14, 1, 0] 35659810 1331520
def cert1515 : SearchTree := .node [(19, .node [])]
theorem tree1515 : Closed state1515 := by
  apply closeTree state1515 [] cert1515
  · simp
  · decide
def state1518 := stateFrom [7, 14, 1, 0] 34611266 544896
def cert1518 : SearchTree := .node [(8, .node [])]
theorem tree1518 : Closed state1518 := by
  apply closeTree state1518 [] cert1518
  · simp
  · decide
def state1524 := stateFrom [8, 14, 1, 0] 34087042 1331520
def cert1524 : SearchTree := .node [(15, .node []), (21, .node [])]
theorem tree1524 : Closed state1524 := by
  apply closeTree state1524 [] cert1524
  · simp
  · decide
def state1530 := stateFrom [9, 14, 1, 0] 33825026 2249248
def cert1530 : SearchTree := .node [(22, .node [])]
theorem tree1530 : Closed state1530 := by
  apply closeTree state1530 [] cert1530
  · simp
  · decide
def state1536 := stateFrom [10, 14, 1, 0] 33694210 4281360
def cert1536 : SearchTree := .node [(23, .node [])]
theorem tree1536 : Closed state1536 := by
  apply closeTree state1536 [] cert1536
  · simp
  · decide
def state1542 := stateFrom [11, 14, 1, 0] 33629186 8443912
def cert1542 : SearchTree := .node [(24, .node [])]
theorem tree1542 : Closed state1542 := by
  apply closeTree state1542 [] cert1542
  · simp
  · decide
def state1549 := stateFrom [16, 14, 1, 0] 33597442 16864260
def cert1549 : SearchTree := .node [(3, .node [])]
theorem tree1549 : Closed state1549 := by
  apply closeTree state1549 [] cert1549
  · simp
  · decide
def state1554 := stateFrom [17, 14, 1, 0] 33629186 8540680
def cert1554 : SearchTree := .node [(4, .node [])]
theorem tree1554 : Closed state1554 := by
  apply closeTree state1554 [] cert1554
  · simp
  · decide
def state1561 := stateFrom [18, 14, 1, 0] 33694210 4477200
def cert1561 : SearchTree := .node [(5, .node []), (23, .node [])]
theorem tree1561 : Closed state1561 := by
  apply closeTree state1561 [] cert1561
  · simp
  · decide
def state1566 := stateFrom [19, 14, 1, 0] 33825026 2642080
def cert1566 : SearchTree := .node [(6, .node [])]
theorem tree1566 : Closed state1566 := by
  apply closeTree state1566 [] cert1566
  · simp
  · decide
def state1571 := stateFrom [20, 14, 1, 0] 34087042 1069120
def cert1571 : SearchTree := .node [(21, .node [])]
theorem tree1571 : Closed state1571 := by
  apply closeTree state1571 [] cert1571
  · simp
  · decide
def state1575 := stateFrom [21, 14, 1, 0] 34611266 2642080
def cert1575 : SearchTree := .node [(8, .node []), (15, .node [])]
theorem tree1575 : Closed state1575 := by
  apply closeTree state1575 [] cert1575
  · simp
  · decide
def state1581 := stateFrom [22, 14, 1, 0] 35659810 4477200
def cert1581 : SearchTree := .node [(9, .node [])]
theorem tree1581 : Closed state1581 := by
  apply closeTree state1581 [] cert1581
  · simp
  · decide
end E34C.Mixed26

namespace E34C.Mixed26
set_option maxRecDepth 10000
def state1587 := stateFrom [23, 14, 1, 0] 37756946 8540680
def cert1587 : SearchTree := .node [(10, .node [])]
theorem tree1587 : Closed state1587 := by
  apply closeTree state1587 [] cert1587
  · simp
  · decide
def state1594 := stateFrom [24, 14, 1, 0] 41951242 16864260
def cert1594 : SearchTree := .node [(11, .node [])]
theorem tree1594 : Closed state1594 := by
  apply closeTree state1594 [] cert1594
  · simp
  · decide
def state1595 := stateFrom [14, 1, 0] 33562626 20480
def cert1595 : SearchTree := .node [(2, .node [(3, .node []), (8, .node []), (15, .node []), (21, .node [])]), (3, .node [(16, .node [])]), (4, .hole 0), (5, .hole 1), (6, .hole 2), (7, .hole 3), (8, .hole 4), (9, .hole 5), (10, .hole 6), (11, .hole 7), (12, .node []), (16, .hole 8), (17, .hole 9), (18, .hole 10), (19, .hole 11), (20, .hole 12), (21, .hole 13), (22, .hole 14), (23, .hole 15), (24, .hole 16)]
theorem tree1595 : Closed state1595 := by
  apply closeTree state1595 [state1504, state1508, state1515, state1518, state1524, state1530, state1536, state1542, state1549, state1554, state1561, state1566, state1571, state1575, state1581, state1587, state1594] cert1595
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1504
    · exact tree1508
    · exact tree1515
    · exact tree1518
    · exact tree1524
    · exact tree1530
    · exact tree1536
    · exact tree1542
    · exact tree1549
    · exact tree1554
    · exact tree1561
    · exact tree1566
    · exact tree1571
    · exact tree1575
    · exact tree1581
    · exact tree1587
    · exact tree1594
  · decide
def state1646 := stateFrom [13, 15, 1, 0] 33574914 16820228
def cert1646 : SearchTree := .node [(3, .node []), (16, .node [])]
theorem tree1646 : Closed state1646 := by
  apply closeTree state1646 [] cert1646
  · simp
  · decide
def state1651 := stateFrom [17, 15, 1, 0] 33641474 16943620
def cert1651 : SearchTree := .node [(3, .node [])]
theorem tree1651 : Closed state1651 := by
  apply closeTree state1651 [] cert1651
  · simp
  · decide
def state1662 := stateFrom [20, 15, 1, 0] 34099330 3180640
def cert1662 : SearchTree := .node []
theorem tree1662 : Closed state1662 := by
  apply closeTree state1662 [] cert1662
  · simp
  · decide
def state1671 := stateFrom [23, 15, 1, 0] 37769234 8685832
def cert1671 : SearchTree := .node []
theorem tree1671 : Closed state1671 := by
  apply closeTree state1671 [] cert1671
  · simp
  · decide
def state1675 := stateFrom [24, 15, 1, 0] 41963530 16943620
def cert1675 : SearchTree := .node []
theorem tree1675 : Closed state1675 := by
  apply closeTree state1675 [] cert1675
  · simp
  · decide
def state1676 := stateFrom [15, 1, 0] 33574914 34816
def cert1676 : SearchTree := .node [(2, .node [(3, .node []), (16, .node [])]), (4, .node [(16, .node [])]), (7, .node []), (11, .node []), (13, .hole 0), (17, .hole 1), (18, .node []), (20, .hole 2), (23, .hole 3), (24, .hole 4)]
theorem tree1676 : Closed state1676 := by
  apply closeTree state1676 [state1646, state1651, state1662, state1671, state1675] cert1676
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree1646
    · exact tree1651
    · exact tree1662
    · exact tree1671
    · exact tree1675
  · decide
def state1710 := stateFrom [3, 16, 1, 0] 50366470 8463368
def cert1710 : SearchTree := .node [(4, .node []), (5, .node []), (14, .node []), (17, .node []), (18, .node [])]
theorem tree1710 : Closed state1710 := by
  apply closeTree state1710 [] cert1710
  · simp
  · decide
def state1727 := stateFrom [8, 16, 1, 0] 34113666 328960
def cert1727 : SearchTree := .node [(9, .node [])]
theorem tree1727 : Closed state1727 := by
  apply closeTree state1727 [] cert1727
  · simp
  · decide
def state1736 := stateFrom [10, 16, 1, 0] 33720834 1115200
def cert1736 : SearchTree := .node []
theorem tree1736 : Closed state1736 := by
  apply closeTree state1736 [] cert1736
  · simp
  · decide
def state1748 := stateFrom [12, 16, 1, 0] 33589250 4281360
def cert1748 : SearchTree := .node [(14, .node []), (17, .node [])]
theorem tree1748 : Closed state1748 := by
  apply closeTree state1748 [] cert1748
  · simp
  · decide
def state1753 := stateFrom [13, 16, 1, 0] 33609730 8463368
def cert1753 : SearchTree := .node []
theorem tree1753 : Closed state1753 := by
  apply closeTree state1753 [] cert1753
  · simp
  · decide
def state1757 := stateFrom [14, 16, 1, 0] 33597442 16864260
def cert1757 : SearchTree := .node [(3, .node [])]
theorem tree1757 : Closed state1757 := by
  apply closeTree state1757 [] cert1757
  · simp
  · decide
def state1763 := stateFrom [18, 16, 1, 0] 33720834 17106180
def cert1763 : SearchTree := .node []
theorem tree1763 : Closed state1763 := by
  apply closeTree state1763 [] cert1763
  · simp
  · decide
def state1769 := stateFrom [19, 16, 1, 0] 33851650 8979592
def cert1769 : SearchTree := .node []
theorem tree1769 : Closed state1769 := by
  apply closeTree state1769 [] cert1769
  · simp
  · decide
def state1775 := stateFrom [20, 16, 1, 0] 34113666 5309520
def cert1775 : SearchTree := .node []
theorem tree1775 : Closed state1775 := by
  apply closeTree state1775 [] cert1775
  · simp
  · decide
def state1780 := stateFrom [21, 16, 1, 0] 34637890 2163744
def cert1780 : SearchTree := .node [(22, .node [])]
theorem tree1780 : Closed state1780 := by
  apply closeTree state1780 [] cert1780
  · simp
  · decide
def state1785 := stateFrom [22, 16, 1, 0] 35686434 5309520
def cert1785 : SearchTree := .node [(17, .node [])]
theorem tree1785 : Closed state1785 := by
  apply closeTree state1785 [] cert1785
  · simp
  · decide
def state1788 := stateFrom [23, 16, 1, 0] 37783570 8979592
def cert1788 : SearchTree := .node []
theorem tree1788 : Closed state1788 := by
  apply closeTree state1788 [] cert1788
  · simp
  · decide
def state1796 := stateFrom [24, 16, 1, 0] 41977866 17106180
def cert1796 : SearchTree := .node []
theorem tree1796 : Closed state1796 := by
  apply closeTree state1796 [] cert1796
  · simp
  · decide
def state1797 := stateFrom [16, 1, 0] 33589250 66560
def cert1797 : SearchTree := .node [(2, .node [(3, .node []), (13, .node []), (17, .node [])]), (3, .hole 0), (4, .node []), (6, .node [(17, .node [])]), (8, .hole 1), (9, .node []), (10, .hole 2), (12, .hole 3), (13, .hole 4), (14, .hole 5), (18, .hole 6), (19, .hole 7), (20, .hole 8), (21, .hole 9), (22, .hole 10), (23, .hole 11), (24, .hole 12)]
theorem tree1797 : Closed state1797 := by
  apply closeTree state1797 [state1710, state1727, state1736, state1748, state1753, state1757, state1763, state1769, state1775, state1780, state1785, state1788, state1796] cert1797
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1710
    · exact tree1727
    · exact tree1736
    · exact tree1748
    · exact tree1753
    · exact tree1757
    · exact tree1763
    · exact tree1769
    · exact tree1775
    · exact tree1780
    · exact tree1785
    · exact tree1788
    · exact tree1796
  · decide
def state1829 := stateFrom [6, 17, 1, 0] 35718178 1215040
def cert1829 : SearchTree := .node [(7, .node [])]
theorem tree1829 : Closed state1829 := by
  apply closeTree state1829 [] cert1829
  · simp
  · decide
def state1834 := stateFrom [8, 17, 1, 0] 34145410 393984
def cert1834 : SearchTree := .node [(18, .node [])]
theorem tree1834 : Closed state1834 := by
  apply closeTree state1834 [] cert1834
  · simp
  · decide
def state1846 := stateFrom [11, 17, 1, 0] 33620994 1215040
def cert1846 : SearchTree := .node [(12, .node [])]
theorem tree1846 : Closed state1846 := by
  apply closeTree state1846 [] cert1846
  · simp
  · decide
def state1855 := stateFrom [13, 17, 1, 0] 33641474 4334096
def cert1855 : SearchTree := .node []
theorem tree1855 : Closed state1855 := by
  apply closeTree state1855 [] cert1855
  · simp
  · decide
def state1860 := stateFrom [14, 17, 1, 0] 33629186 8540680
def cert1860 : SearchTree := .node [(4, .node [])]
theorem tree1860 : Closed state1860 := by
  apply closeTree state1860 [] cert1860
  · simp
  · decide
def state1865 := stateFrom [15, 17, 1, 0] 33641474 16943620
def cert1865 : SearchTree := .node [(3, .node [])]
theorem tree1865 : Closed state1865 := by
  apply closeTree state1865 [] cert1865
  · simp
  · decide
def state1870 := stateFrom [19, 17, 1, 0] 33883394 17433220
def cert1870 : SearchTree := .node []
theorem tree1870 : Closed state1870 := by
  apply closeTree state1870 [] cert1870
  · simp
  · decide
def state1876 := stateFrom [20, 17, 1, 0] 34145410 9568840
def cert1876 : SearchTree := .node []
theorem tree1876 : Closed state1876 := by
  apply closeTree state1876 [] cert1876
  · simp
  · decide
def state1882 := stateFrom [21, 17, 1, 0] 34669634 6423088
def cert1882 : SearchTree := .node []
theorem tree1882 : Closed state1882 := by
  apply closeTree state1882 [] cert1882
  · simp
  · decide
def state1889 := stateFrom [23, 17, 1, 0] 37815314 9568840
def cert1889 : SearchTree := .node []
theorem tree1889 : Closed state1889 := by
  apply closeTree state1889 [] cert1889
  · simp
  · decide
def state1894 := stateFrom [24, 17, 1, 0] 42009610 17433220
def cert1894 : SearchTree := .node []
theorem tree1894 : Closed state1894 := by
  apply closeTree state1894 [] cert1894
  · simp
  · decide
def state1895 := stateFrom [17, 1, 0] 33620994 131584
def cert1895 : SearchTree := .node [(2, .node [(3, .node []), (7, .node []), (12, .node []), (18, .node [])]), (3, .node []), (4, .node []), (6, .hole 0), (8, .hole 1), (11, .hole 2), (12, .node []), (13, .hole 3), (14, .hole 4), (15, .hole 5), (19, .hole 6), (20, .hole 7), (21, .hole 8), (23, .hole 9), (24, .hole 10)]
theorem tree1895 : Closed state1895 := by
  apply closeTree state1895 [state1829, state1834, state1846, state1855, state1860, state1865, state1870, state1876, state1882, state1889, state1894] cert1895
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1829
    · exact tree1834
    · exact tree1846
    · exact tree1855
    · exact tree1860
    · exact tree1865
    · exact tree1870
    · exact tree1876
    · exact tree1882
    · exact tree1889
    · exact tree1894
  · decide
def state1939 := stateFrom [7, 18, 1, 0] 34734658 821632
def cert1939 : SearchTree := .node []
theorem tree1939 : Closed state1939 := by
  apply closeTree state1939 [] cert1939
  · simp
  · decide
def state1943 := stateFrom [8, 18, 1, 0] 34210434 328960
def cert1943 : SearchTree := .node []
theorem tree1943 : Closed state1943 := by
  apply closeTree state1943 [] cert1943
  · simp
  · decide
def state1960 := stateFrom [10, 18, 1, 0] 33686018 328960
def cert1960 : SearchTree := .node [(11, .node []), (14, .node []), (19, .node [])]
theorem tree1960 : Closed state1960 := by
  apply closeTree state1960 [] cert1960
  · simp
  · decide
def state1965 := stateFrom [11, 18, 1, 0] 33752578 821632
def cert1965 : SearchTree := .node []
theorem tree1965 : Closed state1965 := by
  apply closeTree state1965 [] cert1965
  · simp
  · decide
def state1971 := stateFrom [12, 18, 1, 0] 33720834 1331520
def cert1971 : SearchTree := .node []
theorem tree1971 : Closed state1971 := by
  apply closeTree state1971 [] cert1971
  · simp
  · decide
def state1975 := stateFrom [13, 18, 1, 0] 33706498 2367776
def cert1975 : SearchTree := .node []
theorem tree1975 : Closed state1975 := by
  apply closeTree state1975 [] cert1975
  · simp
  · decide
def state1982 := stateFrom [14, 18, 1, 0] 33694210 4477200
def cert1982 : SearchTree := .node [(5, .node []), (23, .node [])]
theorem tree1982 : Closed state1982 := by
  apply closeTree state1982 [] cert1982
  · simp
  · decide
def state1987 := stateFrom [15, 18, 1, 0] 33706498 8685832
def cert1987 : SearchTree := .node []
theorem tree1987 : Closed state1987 := by
  apply closeTree state1987 [] cert1987
  · simp
  · decide
def state1993 := stateFrom [16, 18, 1, 0] 33720834 17106180
def cert1993 : SearchTree := .node []
theorem tree1993 : Closed state1993 := by
  apply closeTree state1993 [] cert1993
  · simp
  · decide
def state1999 := stateFrom [20, 18, 1, 0] 34210434 18088260
def cert1999 : SearchTree := .node []
theorem tree1999 : Closed state1999 := by
  apply closeTree state1999 [] cert1999
  · simp
  · decide
def state2003 := stateFrom [21, 18, 1, 0] 34734658 10748200
def cert2003 : SearchTree := .node []
theorem tree2003 : Closed state2003 := by
  apply closeTree state2003 [] cert2003
  · simp
  · decide
def state2010 := stateFrom [22, 18, 1, 0] 35783202 4456720
def cert2010 : SearchTree := .node [(23, .node [])]
theorem tree2010 : Closed state2010 := by
  apply closeTree state2010 [] cert2010
  · simp
  · decide
def state2015 := stateFrom [23, 18, 1, 0] 37880338 10748200
def cert2015 : SearchTree := .node [(14, .node []), (19, .node [])]
theorem tree2015 : Closed state2015 := by
  apply closeTree state2015 [] cert2015
  · simp
  · decide
def state2021 := stateFrom [24, 18, 1, 0] 42074634 18088260
def cert2021 : SearchTree := .node []
theorem tree2021 : Closed state2021 := by
  apply closeTree state2021 [] cert2021
  · simp
  · decide
def state2022 := stateFrom [18, 1, 0] 33686018 262400
def cert2022 : SearchTree := .node [(2, .node [(11, .node []), (19, .node [])]), (3, .node []), (4, .node []), (5, .node [(14, .node [])]), (6, .node []), (7, .hole 0), (8, .hole 1), (10, .hole 2), (11, .hole 3), (12, .hole 4), (13, .hole 5), (14, .hole 6), (15, .hole 7), (16, .hole 8), (20, .hole 9), (21, .hole 10), (22, .hole 11), (23, .hole 12), (24, .hole 13)]
theorem tree2022 : Closed state2022 := by
  apply closeTree state2022 [state1939, state1943, state1960, state1965, state1971, state1975, state1982, state1987, state1993, state1999, state2003, state2010, state2015, state2021] cert2022
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1939
    · exact tree1943
    · exact tree1960
    · exact tree1965
    · exact tree1971
    · exact tree1975
    · exact tree1982
    · exact tree1987
    · exact tree1993
    · exact tree1999
    · exact tree2003
    · exact tree2010
    · exact tree2015
    · exact tree2021
  · decide
def state2076 := stateFrom [12, 19, 1, 0] 33851650 544896
def cert2076 : SearchTree := .node [(20, .node [])]
theorem tree2076 : Closed state2076 := by
  apply closeTree state2076 [] cert2076
  · simp
  · decide
def state2082 := stateFrom [13, 19, 1, 0] 33837314 1581248
def cert2082 : SearchTree := .node []
theorem tree2082 : Closed state2082 := by
  apply closeTree state2082 [] cert2082
  · simp
  · decide
def state2087 := stateFrom [14, 19, 1, 0] 33825026 2642080
def cert2087 : SearchTree := .node [(6, .node [])]
theorem tree2087 : Closed state2087 := by
  apply closeTree state2087 [] cert2087
  · simp
  · decide
def state2094 := stateFrom [16, 19, 1, 0] 33851650 8979592
def cert2094 : SearchTree := .node []
theorem tree2094 : Closed state2094 := by
  apply closeTree state2094 [] cert2094
  · simp
  · decide
def state2099 := stateFrom [17, 19, 1, 0] 33883394 17433220
def cert2099 : SearchTree := .node []
theorem tree2099 : Closed state2099 := by
  apply closeTree state2099 [] cert2099
  · simp
  · decide
def state2104 := stateFrom [21, 19, 1, 0] 34865474 19398820
def cert2104 : SearchTree := .node []
theorem tree2104 : Closed state2104 := by
  apply closeTree state2104 [] cert2104
  · simp
  · decide
def state2110 := stateFrom [24, 19, 1, 0] 42205450 19398820
def cert2110 : SearchTree := .node []
theorem tree2110 : Closed state2110 := by
  apply closeTree state2110 [] cert2110
  · simp
  · decide
end E34C.Mixed26
