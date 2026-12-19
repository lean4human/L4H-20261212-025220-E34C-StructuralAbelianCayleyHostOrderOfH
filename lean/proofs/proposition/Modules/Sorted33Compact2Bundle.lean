import Sorted33Compact0Bundle

namespace E34C.Sorted33
set_option maxRecDepth 10000
def state1080 := stateFrom [13, 12, 2, 1, 0] 4299163650 2159031300
def cert1080 : SearchTree := .node [(29, .node [(16, .node [(5, .node [])]), (22, .node [(5, .node [])]), (27, .node [(5, .node []), (10, .node [])])])]
theorem tree1080 : Closed state1080 := by
  apply closeTree state1080 [] cert1080
  · simp
  · decide
def state1102 := stateFrom [29, 12, 2, 1, 0] 4433578050 2963280948
def cert1102 : SearchTree := .node []
theorem tree1102 : Closed state1102 := by
  apply closeTree state1102 [] cert1102
  · simp
  · decide
def state1105 := stateFrom [12, 2, 1, 0] 4299163650 2157974532
def cert1105 : SearchTree := .node [(3, .node []), (5, .node []), (7, .node []), (13, .hole 0), (15, .node []), (17, .node []), (19, .node []), (21, .node []), (28, .node []), (29, .hole 1)]
theorem tree1105 : Closed state1105 := by
  apply closeTree state1105 [state1080, state1102] cert1105
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree1080
    · exact tree1102
  · decide
def state1154 := stateFrom [13, 2, 1, 0] 4297068546 2152736772
def cert1154 : SearchTree := .node [(3, .node []), (8, .node []), (10, .node []), (14, .node []), (19, .node []), (25, .node []), (29, .node []), (30, .node [])]
theorem tree1154 : Closed state1154 := by
  apply closeTree state1154 [] cert1154
  · simp
  · decide
def state1189 := stateFrom [8, 14, 2, 1, 0] 4430241858 2250789252
def cert1189 : SearchTree := .node []
theorem tree1189 : Closed state1189 := by
  apply closeTree state1189 [] cert1189
  · simp
  · decide
def state1202 := stateFrom [9, 14, 2, 1, 0] 4631568546 2200457988
def cert1202 : SearchTree := .node [(15, .node [(26, .node [])])]
theorem tree1202 : Closed state1202 := by
  apply closeTree state1202 [] cert1202
  · simp
  · decide
def state1243 := stateFrom [31, 15, 14, 2, 1, 0] 4833091602 3224162316
def cert1243 : SearchTree := .node [(4, .node []), (20, .node [(7, .node [])])]
theorem tree1243 : Closed state1243 := by
  apply closeTree state1243 [] cert1243
  · simp
  · decide
def state1244 := stateFrom [15, 14, 2, 1, 0] 4296024066 2150420484
def cert1244 : SearchTree := .node [(22, .node [(20, .node [(19, .node [])])]), (25, .node [(10, .node []), (32, .node [(9, .node [])])]), (31, .hole 0)]
theorem tree1244 : Closed state1244 := by
  apply closeTree state1244 [state1243] cert1244
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1243
  · decide
def state1247 := stateFrom [17, 14, 2, 1, 0] 5370060810 2150322180
def cert1247 : SearchTree := .node []
theorem tree1247 : Closed state1247 := by
  apply closeTree state1247 [] cert1247
  · simp
  · decide
def state1252 := stateFrom [19, 14, 2, 1, 0] 4564656162 2150420484
def cert1252 : SearchTree := .node []
theorem tree1252 : Closed state1252 := by
  apply closeTree state1252 [] cert1252
  · simp
  · decide
def state1257 := stateFrom [22, 14, 2, 1, 0] 4329578754 2154321924
def cert1257 : SearchTree := .node []
theorem tree1257 : Closed state1257 := by
  apply closeTree state1257 [] cert1257
  · simp
  · decide
def state1260 := stateFrom [25, 14, 2, 1, 0] 4308610050 2200457988
def cert1260 : SearchTree := .node []
theorem tree1260 : Closed state1260 := by
  apply closeTree state1260 [] cert1260
  · simp
  · decide
def state1262 := stateFrom [27, 14, 2, 1, 0] 4329578754 2351452356
def cert1262 : SearchTree := .node []
theorem tree1262 : Closed state1262 := by
  apply closeTree state1262 [] cert1262
  · simp
  · decide
def state1263 := stateFrom [29, 14, 2, 1, 0] 4430536770 2955431988
def cert1263 : SearchTree := .node []
theorem tree1263 : Closed state1263 := by
  apply closeTree state1263 [] cert1263
  · simp
  · decide
def state1265 := stateFrom [31, 14, 2, 1, 0] 4833091602 3223867404
def cert1265 : SearchTree := .node []
theorem tree1265 : Closed state1265 := by
  apply closeTree state1265 [] cert1265
  · simp
  · decide
def state1266 := stateFrom [14, 2, 1, 0] 4296024066 2150125572
def cert1266 : SearchTree := .node [(3, .node [(25, .node [(10, .node [(9, .node [])]), (20, .node []), (32, .node [(9, .node []), (31, .node [])])])]), (8, .hole 0), (9, .hole 1), (15, .hole 2), (17, .hole 3), (19, .hole 4), (22, .hole 5), (25, .hole 6), (27, .hole 7), (29, .hole 8), (31, .hole 9)]
theorem tree1266 : Closed state1266 := by
  apply closeTree state1266 [state1189, state1202, state1244, state1247, state1252, state1257, state1260, state1262, state1263, state1265] cert1266
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1189
    · exact tree1202
    · exact tree1244
    · exact tree1247
    · exact tree1252
    · exact tree1257
    · exact tree1260
    · exact tree1262
    · exact tree1263
    · exact tree1265
  · decide
def state1323 := stateFrom [16, 15, 2, 1, 0] 4295507970 2149031940
def cert1323 : SearchTree := .node [(21, .node [])]
theorem tree1323 : Closed state1323 := by
  apply closeTree state1323 [] cert1323
  · simp
  · decide
def state1331 := stateFrom [25, 15, 2, 1, 0] 4303897602 2199167748
def cert1331 : SearchTree := .node []
theorem tree1331 : Closed state1331 := by
  apply closeTree state1331 [] cert1331
  · simp
  · decide
def state1334 := stateFrom [27, 15, 2, 1, 0] 4331163906 2350162116
def cert1334 : SearchTree := .node []
theorem tree1334 : Closed state1334 := by
  apply closeTree state1334 [] cert1334
  · simp
  · decide
def state1335 := stateFrom [29, 15, 2, 1, 0] 4429725762 2954141748
def cert1335 : SearchTree := .node []
theorem tree1335 : Closed state1335 := by
  apply closeTree state1335 [] cert1335
  · simp
  · decide
def state1336 := stateFrom [31, 15, 2, 1, 0] 4832575506 3222577164
def cert1336 : SearchTree := .node []
theorem tree1336 : Closed state1336 := by
  apply closeTree state1336 [] cert1336
  · simp
  · decide
def state1337 := stateFrom [15, 2, 1, 0] 4295507970 2148835332
def cert1337 : SearchTree := .node [(3, .node []), (6, .node []), (7, .node []), (9, .node [(16, .node [(26, .node [])])]), (11, .node []), (16, .hole 0), (21, .node []), (25, .hole 1), (27, .hole 2), (29, .hole 3), (31, .hole 4)]
theorem tree1337 : Closed state1337 := by
  apply closeTree state1337 [state1323, state1331, state1334, state1335, state1336] cert1337
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree1323
    · exact tree1331
    · exact tree1334
    · exact tree1335
    · exact tree1336
  · decide
def state1408 := stateFrom [20, 16, 2, 1, 0] 4832133138 2149277700
def cert1408 : SearchTree := .node []
theorem tree1408 : Closed state1408 := by
  apply closeTree state1408 [] cert1408
  · simp
  · decide
def state1414 := stateFrom [26, 16, 2, 1, 0] 4320429570 2248884612
def cert1414 : SearchTree := .node []
theorem tree1414 : Closed state1414 := by
  apply closeTree state1414 [] cert1414
  · simp
  · decide
def state1418 := stateFrom [31, 16, 2, 1, 0] 4832133138 3221962764
def cert1418 : SearchTree := .node []
theorem tree1418 : Closed state1418 := by
  apply closeTree state1418 [] cert1418
  · simp
  · decide
def state1419 := stateFrom [16, 2, 1, 0] 4295262210 2148220932
def cert1419 : SearchTree := .node [(3, .node []), (5, .node []), (9, .node []), (13, .node []), (17, .node [(20, .node []), (26, .node [(9, .node [])])]), (20, .hole 0), (26, .hole 1), (31, .hole 2)]
theorem tree1419 : Closed state1419 := by
  apply closeTree state1419 [state1408, state1414, state1418] cert1419
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree1408
    · exact tree1414
    · exact tree1418
  · decide
def state1475 := stateFrom [19, 2, 1, 0] 4295262210 2148220932
def cert1475 : SearchTree := .node [(9, .node []), (11, .node [(20, .node [(8, .node []), (24, .node [])])]), (20, .node []), (22, .node []), (27, .node [])]
theorem tree1475 : Closed state1475 := by
  apply closeTree state1475 [] cert1475
  · simp
  · decide
def state1551 := stateFrom [25, 20, 2, 1, 0] 4572333090 2199167748
def cert1551 : SearchTree := .node [(30, .node [(5, .node [])])]
theorem tree1551 : Closed state1551 := by
  apply closeTree state1551 [] cert1551
  · simp
  · decide
def state1554 := stateFrom [26, 20, 2, 1, 0] 4446503490 2249499012
def cert1554 : SearchTree := .node []
theorem tree1554 : Closed state1554 := by
  apply closeTree state1554 [] cert1554
  · simp
  · decide
def state1555 := stateFrom [28, 20, 2, 1, 0] 4396171650 2551488612
def cert1555 : SearchTree := .node []
theorem tree1555 : Closed state1555 := by
  apply closeTree state1555 [] cert1555
  · simp
  · decide
def state1557 := stateFrom [30, 20, 2, 1, 0] 4572333090 3759448092
def cert1557 : SearchTree := .node []
theorem tree1557 : Closed state1557 := by
  apply closeTree state1557 [] cert1557
  · simp
  · decide
def state1559 := stateFrom [20, 2, 1, 0] 4295507970 2148835332
def cert1559 : SearchTree := .node [(3, .node []), (6, .node []), (8, .node []), (11, .node []), (13, .node []), (16, .node []), (21, .node [(28, .node [])]), (25, .hole 0), (26, .hole 1), (28, .hole 2), (30, .hole 3)]
theorem tree1559 : Closed state1559 := by
  apply closeTree state1559 [state1551, state1554, state1555, state1557] cert1559
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree1551
    · exact tree1554
    · exact tree1555
    · exact tree1557
  · decide
def state1634 := stateFrom [26, 22, 15, 21, 2, 1, 0] 4497350850 3010255668
def cert1634 : SearchTree := .node [(19, .node []), (25, .node [])]
theorem tree1634 : Closed state1634 := by
  apply closeTree state1634 [] cert1634
  · simp
  · decide
def state1649 := stateFrom [32, 22, 15, 21, 2, 1, 0] 4497350850 3236944908
def cert1649 : SearchTree := .node [(5, .node []), (12, .node []), (19, .node []), (25, .node [])]
theorem tree1649 : Closed state1649 := by
  apply closeTree state1649 [] cert1649
  · simp
  · decide
def state1650 := stateFrom [22, 15, 21, 2, 1, 0] 4497350850 2154616836
def cert1650 : SearchTree := .node [(6, .node [(12, .node []), (19, .node [])]), (13, .node [(12, .node []), (19, .node [])]), (26, .hole 0), (32, .hole 1)]
theorem tree1650 : Closed state1650 := by
  apply closeTree state1650 [state1634, state1649] cert1650
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree1634
    · exact tree1649
  · decide
def state1654 := stateFrom [15, 21, 2, 1, 0] 4430241858 2150420484
def cert1654 : SearchTree := .node [(22, .hole 0)]
theorem tree1654 : Closed state1654 := by
  apply closeTree state1654 [state1650] cert1654
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1650
  · decide
def state1659 := stateFrom [17, 21, 2, 1, 0] 4833189906 2150322180
def cert1659 : SearchTree := .node []
theorem tree1659 : Closed state1659 := by
  apply closeTree state1659 [] cert1659
  · simp
  · decide
end E34C.Sorted33

namespace E34C.Sorted33
set_option maxRecDepth 10000
def state1670 := stateFrom [22, 21, 2, 1, 0] 4296024066 2154321924
def cert1670 : SearchTree := .node [(29, .node [])]
theorem tree1670 : Closed state1670 := by
  apply closeTree state1670 [] cert1670
  · simp
  · decide
def state1672 := stateFrom [24, 21, 2, 1, 0] 5373962250 2175292932
def cert1672 : SearchTree := .node []
theorem tree1672 : Closed state1672 := by
  apply closeTree state1672 [] cert1672
  · simp
  · decide
def state1675 := stateFrom [28, 21, 2, 1, 0] 4363133058 2552778852
def cert1675 : SearchTree := .node []
theorem tree1675 : Closed state1675 := by
  apply closeTree state1675 [] cert1675
  · simp
  · decide
def state1676 := stateFrom [29, 21, 2, 1, 0] 4463796546 2955431988
def cert1676 : SearchTree := .node []
theorem tree1676 : Closed state1676 := by
  apply closeTree state1676 [] cert1676
  · simp
  · decide
def state1679 := stateFrom [21, 2, 1, 0] 4296024066 2150125572
def cert1679 : SearchTree := .node [(3, .node []), (5, .node [(22, .node [(16, .node [])])]), (8, .node []), (10, .node []), (12, .node [(22, .node [])]), (15, .hole 0), (17, .hole 1), (22, .hole 2), (24, .hole 3), (28, .hole 4), (29, .hole 5)]
theorem tree1679 : Closed state1679 := by
  apply closeTree state1679 [state1654, state1659, state1670, state1672, state1675, state1676] cert1679
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1654
    · exact tree1659
    · exact tree1670
    · exact tree1672
    · exact tree1675
    · exact tree1676
  · decide
def state1736 := stateFrom [14, 22, 2, 1, 0] 4330623234 2153277444
def cert1736 : SearchTree := .node [(23, .node [(12, .node [(4, .node [])])])]
theorem tree1736 : Closed state1736 := by
  apply closeTree state1736 [] cert1736
  · simp
  · decide
def state1753 := stateFrom [25, 22, 2, 1, 0] 5379200010 2203069188
def cert1753 : SearchTree := .node []
theorem tree1753 : Closed state1753 := by
  apply closeTree state1753 [] cert1753
  · simp
  · decide
def state1756 := stateFrom [29, 22, 2, 1, 0] 4498395330 2958043188
def cert1756 : SearchTree := .node []
theorem tree1756 : Closed state1756 := by
  apply closeTree state1756 [] cert1756
  · simp
  · decide
def state1759 := stateFrom [22, 2, 1, 0] 4297068546 2152736772
def cert1759 : SearchTree := .node [(3, .node []), (5, .node []), (6, .node []), (8, .node []), (10, .node []), (14, .hole 0), (16, .node []), (19, .node []), (23, .node []), (25, .hole 1), (29, .hole 2)]
theorem tree1759 : Closed state1759 := by
  apply closeTree state1759 [state1736, state1753, state1756] cert1759
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree1736
    · exact tree1753
    · exact tree1756
  · decide
def state1810 := stateFrom [7, 23, 2, 1, 0] 4567795746 2359301316
def cert1810 : SearchTree := .node [(24, .node [(5, .node [(21, .node []), (27, .node [])]), (11, .node [(27, .node [])]), (16, .node [(27, .node [])])])]
theorem tree1810 : Closed state1810 := by
  apply closeTree state1810 [] cert1810
  · simp
  · decide
def state1841 := stateFrom [29, 23, 2, 1, 0] 4433381442 2963280948
def cert1841 : SearchTree := .node []
theorem tree1841 : Closed state1841 := by
  apply closeTree state1841 [] cert1841
  · simp
  · decide
def state1844 := stateFrom [23, 2, 1, 0] 4299163650 2157974532
def cert1844 : SearchTree := .node [(3, .node []), (5, .node []), (6, .node []), (7, .hole 0), (10, .node []), (17, .node []), (20, .node []), (24, .node []), (26, .node []), (29, .hole 1)]
theorem tree1844 : Closed state1844 := by
  apply closeTree state1844 [state1810, state1841] cert1844
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree1810
    · exact tree1841
  · decide
def state1892 := stateFrom [24, 2, 1, 0] 4303356930 2168457732
def cert1892 : SearchTree := .node [(3, .node []), (7, .node []), (8, .node []), (14, .node []), (19, .node []), (21, .node []), (25, .node []), (30, .node [])]
theorem tree1892 : Closed state1892 := by
  apply closeTree state1892 [] cert1892
  · simp
  · decide
def state1924 := stateFrom [6, 25, 2, 1, 0] 4849156626 2592081252
def cert1924 : SearchTree := .node []
theorem tree1924 : Closed state1924 := by
  apply closeTree state1924 [] cert1924
  · simp
  · decide
def state1933 := stateFrom [8, 25, 2, 1, 0] 4446159426 2256536964
def cert1933 : SearchTree := .node []
theorem tree1933 : Closed state1933 := by
  apply closeTree state1933 [] cert1933
  · simp
  · decide
def state1972 := stateFrom [11, 25, 2, 1, 0] 4312285698 2193624324
def cert1972 : SearchTree := .node [(16, .node [(5, .node []), (14, .node []), (19, .node [])]), (30, .node [(5, .node []), (14, .node []), (19, .node [])])]
theorem tree1972 : Closed state1972 := by
  apply closeTree state1972 [] cert1972
  · simp
  · decide
def state1994 := stateFrom [14, 25, 2, 1, 0] 4318042626 2191025412
def cert1994 : SearchTree := .node [(26, .node [(21, .node []), (32, .node [(20, .node [])])])]
theorem tree1994 : Closed state1994 := by
  apply closeTree state1994 [] cert1994
  · simp
  · decide
def state2015 := stateFrom [16, 25, 2, 1, 0] 4312285698 2189919492
def cert2015 : SearchTree := .node [(30, .node [(5, .node []), (14, .node []), (19, .node [])])]
theorem tree2015 : Closed state2015 := by
  apply closeTree state2015 [] cert2015
  · simp
  · decide
def state2019 := stateFrom [19, 25, 2, 1, 0] 4446159426 2190263556
def cert2019 : SearchTree := .node []
theorem tree2019 : Closed state2019 := by
  apply closeTree state2019 [] cert2019
  · simp
  · decide
def state2022 := stateFrom [20, 25, 2, 1, 0] 4580475426 2191025412
def cert2022 : SearchTree := .node []
theorem tree2022 : Closed state2022 := by
  apply closeTree state2022 [] cert2022
  · simp
  · decide
def state2026 := stateFrom [26, 25, 2, 1, 0] 4311745026 2256536964
def cert2026 : SearchTree := .node []
theorem tree2026 : Closed state2026 := by
  apply closeTree state2026 [] cert2026
  · simp
  · decide
def state2027 := stateFrom [28, 25, 2, 1, 0] 5452595850 2592081252
def cert2027 : SearchTree := .node []
theorem tree2027 : Closed state2027 := by
  apply closeTree state2027 [] cert2027
  · simp
  · decide
def state2028 := stateFrom [30, 25, 2, 1, 0] 4580180514 3800040732
def cert2028 : SearchTree := .node []
theorem tree2028 : Closed state2028 := by
  apply closeTree state2028 [] cert2028
  · simp
  · decide
def state2030 := stateFrom [25, 2, 1, 0] 4311745026 2189427972
def cert2030 : SearchTree := .node [(3, .node [(14, .node [(9, .node []), (21, .node [(20, .node [])]), (32, .node [(20, .node []), (31, .node [])])])]), (6, .hole 0), (8, .hole 1), (11, .hole 2), (14, .hole 3), (16, .hole 4), (19, .hole 5), (20, .hole 6), (26, .hole 7), (28, .hole 8), (30, .hole 9)]
theorem tree2030 : Closed state2030 := by
  apply closeTree state2030 [state1924, state1933, state1972, state1994, state2015, state2019, state2022, state2026, state2027, state2028] cert2030
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1924
    · exact tree1933
    · exact tree1972
    · exact tree1994
    · exact tree2015
    · exact tree2019
    · exact tree2022
    · exact tree2026
    · exact tree2027
    · exact tree2028
  · decide
def state2089 := stateFrom [16, 27, 10, 26, 2, 1, 0] 4328718594 2379009732
def cert2089 : SearchTree := .node [(15, .node [(24, .node [(7, .node [(23, .node [])]), (23, .node [])])]), (24, .node [])]
theorem tree2089 : Closed state2089 := by
  apply closeTree state2089 [] cert2089
  · simp
  · decide
def state2110 := stateFrom [24, 32, 27, 10, 26, 2, 1, 0] 4328718594 3720892140
def cert2110 : SearchTree := .node [(31, .node [(23, .node [])])]
theorem tree2110 : Closed state2110 := by
  apply closeTree state2110 [] cert2110
  · simp
  · decide
def state2111 := stateFrom [31, 32, 27, 10, 26, 2, 1, 0] 4328718594 4259323644
def cert2111 : SearchTree := .node []
theorem tree2111 : Closed state2111 := by
  apply closeTree state2111 [] cert2111
  · simp
  · decide
def state2112 := stateFrom [32, 27, 10, 26, 2, 1, 0] 4328718594 3720351468
def cert2112 : SearchTree := .node [(7, .node [(31, .node [(6, .node [(23, .node [])]), (23, .node [])])]), (15, .node [(24, .node [(23, .node [])])]), (24, .hole 0), (31, .hole 1)]
theorem tree2112 : Closed state2112 := by
  apply closeTree state2112 [state2110, state2111] cert2112
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree2110
    · exact tree2111
  · decide
def state2113 := stateFrom [27, 10, 26, 2, 1, 0] 4328718594 2373977796
def cert2113 : SearchTree := .node [(8, .node [(7, .node []), (24, .node [])]), (15, .node [(7, .node []), (31, .node [])]), (16, .hole 0), (32, .hole 1)]
theorem tree2113 : Closed state2113 := by
  apply closeTree state2113 [state2089, state2112] cert2113
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree2089
    · exact tree2112
  · decide
def state2116 := stateFrom [10, 26, 2, 1, 0] 4328718594 2239760004
def cert2116 : SearchTree := .node [(27, .hole 0)]
theorem tree2116 : Closed state2116 := by
  apply closeTree state2116 [state2113] cert2116
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2113
  · decide
def state2145 := stateFrom [31, 26, 2, 1, 0] 5133828402 3305112204
def cert2145 : SearchTree := .node []
theorem tree2145 : Closed state2145 := by
  apply closeTree state2145 [] cert2145
  · simp
  · decide
end E34C.Sorted33
