import Sorted32Compact0Bundle

namespace E34C.Sorted32
set_option maxRecDepth 10000
def state1139 := stateFrom [27, 17, 2, 1, 0] 2185299074 1275232356
def cert1139 : SearchTree := .node []
theorem tree1139 : Closed state1139 := by
  apply closeTree state1139 [] cert1139
  · simp
  · decide
def state1140 := stateFrom [28, 17, 2, 1, 0] 2216757314 1476558900
def cert1140 : SearchTree := .node []
theorem tree1140 : Closed state1140 := by
  apply closeTree state1140 [] cert1140
  · simp
  · decide
def state1141 := stateFrom [29, 17, 2, 1, 0] 2282819618 1879212060
def cert1141 : SearchTree := .node []
theorem tree1141 : Closed state1141 := by
  apply closeTree state1141 [] cert1141
  · simp
  · decide
def state1142 := stateFrom [30, 17, 2, 1, 0] 2416517138 1610776588
def cert1142 : SearchTree := .node []
theorem tree1142 : Closed state1142 := by
  apply closeTree state1142 [] cert1142
  · simp
  · decide
def state1143 := stateFrom [17, 2, 1, 0] 2147549186 1073905668
def cert1143 : SearchTree := .node [(3, .node [(10, .node []), (26, .node [])]), (5, .node []), (6, .node []), (7, .hole 0), (8, .node []), (10, .hole 1), (11, .node []), (12, .hole 2), (13, .node []), (14, .hole 3), (18, .hole 4), (20, .hole 5), (21, .hole 6), (22, .hole 7), (23, .hole 8), (24, .hole 9), (26, .hole 10), (27, .hole 11), (28, .hole 12), (29, .hole 13), (30, .hole 14)]
theorem tree1143 : Closed state1143 := by
  apply closeTree state1143 [state973, state1030, state1047, state1057, state1116, state1121, state1125, state1129, state1132, state1136, state1138, state1139, state1140, state1141, state1142] cert1143
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree973
    · exact tree1030
    · exact tree1047
    · exact tree1057
    · exact tree1116
    · exact tree1121
    · exact tree1125
    · exact tree1129
    · exact tree1132
    · exact tree1136
    · exact tree1138
    · exact tree1139
    · exact tree1140
    · exact tree1141
    · exact tree1142
  · decide
def state1175 := stateFrom [11, 3, 18, 2, 1, 0] 2206368642 1617251340
def cert1175 : SearchTree := .node []
theorem tree1175 : Closed state1175 := by
  apply closeTree state1175 [] cert1175
  · simp
  · decide
def state1209 := stateFrom [26, 3, 18, 2, 1, 0] 2172814082 1711620300
def cert1209 : SearchTree := .node [(8, .node [(7, .node [])]), (15, .node [(7, .node [])]), (23, .node []), (31, .node [(7, .node [])])]
theorem tree1209 : Closed state1209 := by
  apply closeTree state1209 [] cert1209
  · simp
  · decide
def state1217 := stateFrom [27, 3, 18, 2, 1, 0] 2206368642 1812283500
def cert1217 : SearchTree := .node []
theorem tree1217 : Closed state1217 := by
  apply closeTree state1217 [] cert1217
  · simp
  · decide
def state1221 := stateFrom [3, 18, 2, 1, 0] 2147647490 1610956812
def cert1221 : SearchTree := .node [(10, .node [(7, .node []), (15, .node [(23, .node [])]), (24, .node [(23, .node [])]), (31, .node [(23, .node [])])]), (11, .hole 0), (26, .hole 1), (27, .hole 2)]
theorem tree1221 : Closed state1221 := by
  apply closeTree state1221 [state1175, state1209, state1217] cert1221
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree1175
    · exact tree1209
    · exact tree1217
  · decide
def state1279 := stateFrom [19, 18, 2, 1, 0] 2147647490 1074618372
def cert1279 : SearchTree := .node [(27, .node [])]
theorem tree1279 : Closed state1279 := by
  apply closeTree state1279 [] cert1279
  · simp
  · decide
def state1288 := stateFrom [23, 18, 2, 1, 0] 2283964450 1086670340
def cert1288 : SearchTree := .node []
theorem tree1288 : Closed state1288 := by
  apply closeTree state1288 [] cert1288
  · simp
  · decide
def state1291 := stateFrom [26, 18, 2, 1, 0] 2164424962 1174749380
def cert1291 : SearchTree := .node []
theorem tree1291 : Closed state1291 := by
  apply closeTree state1291 [] cert1291
  · simp
  · decide
def state1292 := stateFrom [27, 18, 2, 1, 0] 2189591170 1275412580
def cert1292 : SearchTree := .node []
theorem tree1292 : Closed state1292 := by
  apply closeTree state1292 [] cert1292
  · simp
  · decide
def state1293 := stateFrom [28, 18, 2, 1, 0] 2218951746 1476739124
def cert1293 : SearchTree := .node []
theorem tree1293 : Closed state1293 := by
  apply closeTree state1293 [] cert1293
  · simp
  · decide
def state1295 := stateFrom [30, 18, 2, 1, 0] 2417135634 1610956812
def cert1295 : SearchTree := .node []
theorem tree1295 : Closed state1295 := by
  apply closeTree state1295 [] cert1295
  · simp
  · decide
def state1296 := stateFrom [18, 2, 1, 0] 2147647490 1074085892
def cert1296 : SearchTree := .node [(3, .hole 0), (5, .node []), (7, .node []), (10, .node []), (11, .node [(19, .node [])]), (12, .node []), (14, .node []), (19, .hole 1), (21, .node []), (23, .hole 2), (26, .hole 3), (27, .hole 4), (28, .hole 5), (30, .hole 6)]
theorem tree1296 : Closed state1296 := by
  apply closeTree state1296 [state1221, state1279, state1288, state1291, state1292, state1293, state1295] cert1296
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1221
    · exact tree1279
    · exact tree1288
    · exact tree1291
    · exact tree1292
    · exact tree1293
    · exact tree1295
  · decide
def state1361 := stateFrom [19, 2, 1, 0] 2147762178 1074438148
def cert1361 : SearchTree := .node [(3, .node []), (5, .node []), (11, .node []), (16, .node [(20, .node [])]), (20, .node []), (22, .node []), (27, .node [])]
theorem tree1361 : Closed state1361 := by
  apply closeTree state1361 [] cert1361
  · simp
  · decide
def state1409 := stateFrom [15, 20, 2, 1, 0] 2282233890 1075236868
def cert1409 : SearchTree := .node [(21, .node [(13, .node [(12, .node [])])])]
theorem tree1409 : Closed state1409 := by
  apply closeTree state1409 [] cert1409
  · simp
  · decide
def state1423 := stateFrom [20, 2, 1, 0] 2148016130 1075073028
def cert1423 : SearchTree := .node [(3, .node []), (5, .node [(21, .node [])]), (7, .node []), (11, .node []), (15, .hole 0), (21, .node []), (27, .node [])]
theorem tree1423 : Closed state1423 := by
  apply closeTree state1423 [state1409] cert1423
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1409
  · decide
def state1469 := stateFrom [24, 21, 2, 1, 0] 2689602570 1101540100
def cert1469 : SearchTree := .node []
theorem tree1469 : Closed state1469 := by
  apply closeTree state1469 [] cert1469
  · simp
  · decide
def state1472 := stateFrom [28, 21, 2, 1, 0] 2249199810 1479026740
def cert1472 : SearchTree := .node []
theorem tree1472 : Closed state1472 := by
  apply closeTree state1472 [] cert1472
  · simp
  · decide
def state1475 := stateFrom [21, 2, 1, 0] 2148536322 1076373508
def cert1475 : SearchTree := .node [(3, .node []), (5, .node []), (9, .node []), (14, .node []), (18, .node []), (22, .node [(28, .node [(6, .node [])])]), (24, .hole 0), (28, .hole 1)]
theorem tree1475 : Closed state1475 := by
  apply closeTree state1475 [state1469, state1472] cert1475
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree1469
    · exact tree1472
  · decide
def state1525 := stateFrom [25, 22, 2, 1, 0] 2694842890 1129321860
def cert1525 : SearchTree := .node []
theorem tree1525 : Closed state1525 := by
  apply closeTree state1525 [] cert1525
  · simp
  · decide
def state1527 := stateFrom [28, 22, 2, 1, 0] 2216691778 1481643060
def cert1527 : SearchTree := .node []
theorem tree1527 : Closed state1527 := by
  apply closeTree state1527 [] cert1527
  · simp
  · decide
def state1530 := stateFrom [22, 2, 1, 0] 2149582850 1078989828
def cert1530 : SearchTree := .node [(3, .node []), (6, .node []), (7, .node [(23, .node [])]), (13, .node []), (18, .node []), (19, .node []), (23, .node []), (25, .hole 0), (28, .hole 1)]
theorem tree1530 : Closed state1530 := by
  apply closeTree state1530 [state1525, state1527] cert1530
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree1525
    · exact tree1527
  · decide
def state1566 := stateFrom [23, 2, 1, 0] 2151678978 1084230148
def cert1566 : SearchTree := .node [(3, .node []), (7, .node []), (18, .node []), (24, .node []), (29, .node [])]
theorem tree1566 : Closed state1566 := by
  apply closeTree state1566 [] cert1566
  · simp
  · decide
def state1618 := stateFrom [25, 24, 2, 1, 0] 2155872770 1128269188
def cert1618 : SearchTree := .node []
theorem tree1618 : Closed state1618 := by
  apply closeTree state1618 [] cert1618
  · simp
  · decide
def state1620 := stateFrom [29, 24, 2, 1, 0] 2290090530 1900021020
def cert1620 : SearchTree := .node []
theorem tree1620 : Closed state1620 := by
  apply closeTree state1620 [] cert1620
  · simp
  · decide
def state1622 := stateFrom [24, 2, 1, 0] 2155872770 1094714628
def cert1622 : SearchTree := .node [(3, .node []), (6, .node []), (8, .node []), (11, .node []), (13, .node []), (15, .node []), (18, .node []), (20, .node []), (25, .hole 0), (29, .hole 1)]
theorem tree1622 : Closed state1622 := by
  apply closeTree state1622 [state1618, state1620] cert1622
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree1618
    · exact tree1620
  · decide
def state1659 := stateFrom [15, 26, 10, 25, 2, 1, 0] 2164490498 1324117732
def cert1659 : SearchTree := .node [(7, .node [(14, .node []), (30, .node [])]), (14, .node [(23, .node [])]), (23, .node [(30, .node [])]), (30, .node [])]
theorem tree1659 : Closed state1659 := by
  apply closeTree state1659 [] cert1659
  · simp
  · decide
def state1679 := stateFrom [31, 26, 10, 25, 2, 1, 0] 2164490498 1860177644
def cert1679 : SearchTree := .node [(7, .node [(14, .node []), (30, .node [])]), (14, .node [(23, .node [])]), (23, .node [(30, .node [])]), (30, .node [])]
theorem tree1679 : Closed state1679 := by
  apply closeTree state1679 [] cert1679
  · simp
  · decide
def state1680 := stateFrom [26, 10, 25, 2, 1, 0] 2164490498 1186989764
def cert1680 : SearchTree := .node [(15, .hole 0), (31, .hole 1)]
theorem tree1680 : Closed state1680 := by
  apply closeTree state1680 [state1659, state1679] cert1680
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree1659
    · exact tree1679
  · decide
def state1683 := stateFrom [10, 25, 2, 1, 0] 2164424962 1119880836
def cert1683 : SearchTree := .node [(26, .hole 0)]
theorem tree1683 : Closed state1683 := by
  apply closeTree state1683 [state1680] cert1683
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1680
  · decide
end E34C.Sorted32

namespace E34C.Sorted32
set_option maxRecDepth 10000
def state1712 := stateFrom [28, 25, 2, 1, 0] 2768240970 1518338740
def cert1712 : SearchTree := .node []
theorem tree1712 : Closed state1712 := by
  apply closeTree state1712 [] cert1712
  · simp
  · decide
def state1713 := stateFrom [30, 25, 2, 1, 0] 2566914354 1652556428
def cert1713 : SearchTree := .node []
theorem tree1713 : Closed state1713 := by
  apply closeTree state1713 [] cert1713
  · simp
  · decide
def state1714 := stateFrom [25, 2, 1, 0] 2164261122 1115685508
def cert1714 : SearchTree := .node [(3, .node []), (5, .node []), (10, .hole 0), (12, .node []), (14, .node []), (19, .node []), (26, .node [(30, .node [(4, .node [])])]), (28, .hole 1), (30, .hole 2)]
theorem tree1714 : Closed state1714 := by
  apply closeTree state1714 [state1683, state1712, state1713] cert1714
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree1683
    · exact tree1712
    · exact tree1713
  · decide
def state1764 := stateFrom [27, 26, 2, 1, 0] 2181038210 1291845988
def cert1764 : SearchTree := .node []
theorem tree1764 : Closed state1764 := by
  apply closeTree state1764 [] cert1764
  · simp
  · decide
def state1765 := stateFrom [30, 26, 2, 1, 0] 2449473682 1694499148
def cert1765 : SearchTree := .node []
theorem tree1765 : Closed state1765 := by
  apply closeTree state1765 [] cert1765
  · simp
  · decide
def state1766 := stateFrom [26, 2, 1, 0] 2181038210 1157628228
def cert1766 : SearchTree := .node [(3, .node [(19, .node [])]), (9, .node []), (11, .node [(27, .node [])]), (14, .node []), (19, .node []), (21, .node []), (27, .hole 0), (30, .hole 1)]
theorem tree1766 : Closed state1766 := by
  apply closeTree state1766 [state1764, state1765] cert1766
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree1764
    · exact tree1765
  · decide
def state1811 := stateFrom [13, 21, 8, 27, 2, 1, 0] 2215125058 1261722020
def cert1811 : SearchTree := .node [(12, .node [])]
theorem tree1811 : Closed state1811 := by
  apply closeTree state1811 [] cert1811
  · simp
  · decide
def state1818 := stateFrom [18, 21, 8, 27, 2, 1, 0] 2215403586 1811128236
def cert1818 : SearchTree := .node []
theorem tree1818 : Closed state1818 := by
  apply closeTree state1818 [] cert1818
  · simp
  · decide
def state1827 := stateFrom [19, 21, 8, 27, 2, 1, 0] 2215125058 1261885860
def cert1827 : SearchTree := .node [(18, .node [(25, .node [(12, .node [])])]), (25, .node [])]
theorem tree1827 : Closed state1827 := by
  apply closeTree state1827 [] cert1827
  · simp
  · decide
def state1847 := stateFrom [25, 31, 21, 8, 27, 2, 1, 0] 2215125058 2079498172
def cert1847 : SearchTree := .node []
theorem tree1847 : Closed state1847 := by
  apply closeTree state1847 [] cert1847
  · simp
  · decide
def state1849 := stateFrom [31, 21, 8, 27, 2, 1, 0] 2215125058 2079334332
def cert1849 : SearchTree := .node [(5, .node [(12, .node []), (25, .node [(24, .node [])])]), (12, .node []), (18, .node [(25, .node [(24, .node [])])]), (25, .hole 0)]
theorem tree1849 : Closed state1849 := by
  apply closeTree state1849 [state1847] cert1849
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1847
  · decide
def state1850 := stateFrom [21, 8, 27, 2, 1, 0] 2215125058 1261443492
def cert1850 : SearchTree := .node [(6, .node [(5, .node [(12, .node [(18, .node [])]), (25, .node [(24, .node [])])]), (12, .node []), (25, .node [])]), (13, .hole 0), (18, .hole 1), (19, .hole 2), (31, .hole 3)]
theorem tree1850 : Closed state1850 := by
  apply closeTree state1850 [state1811, state1818, state1827, state1849] cert1850
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree1811
    · exact tree1818
    · exact tree1827
    · exact tree1849
  · decide
def state1874 := stateFrom [8, 27, 2, 1, 0] 2215125058 1258291620
def cert1874 : SearchTree := .node [(21, .hole 0), (28, .node [(6, .node [(25, .node [])]), (12, .node [(25, .node [])]), (19, .node [(25, .node [])])])]
theorem tree1874 : Closed state1874 := by
  apply closeTree state1874 [state1850] cert1874
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1850
  · decide
def state1905 := stateFrom [15, 27, 2, 1, 0] 2216177730 1241956516
def cert1905 : SearchTree := .node [(28, .node [(6, .node [(25, .node [])]), (12, .node [(25, .node [])]), (19, .node [(25, .node [])])])]
theorem tree1905 : Closed state1905 := by
  apply closeTree state1905 [] cert1905
  · simp
  · decide
def state1916 := stateFrom [27, 2, 1, 0] 2214592578 1241514148
def cert1916 : SearchTree := .node [(3, .node []), (5, .node []), (8, .hole 0), (10, .node []), (15, .hole 1), (18, .node []), (21, .node []), (28, .node [])]
theorem tree1916 : Closed state1916 := by
  apply closeTree state1916 [state1874, state1905] cert1916
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree1874
    · exact tree1905
  · decide
def state1965 := stateFrom [21, 23, 7, 28, 2, 1, 0] 2283866146 1457288916
def cert1965 : SearchTree := .node [(10, .node []), (26, .node [])]
theorem tree1965 : Closed state1965 := by
  apply closeTree state1965 [] cert1965
  · simp
  · decide
def state1967 := stateFrom [23, 7, 28, 2, 1, 0] 2283866146 1455425236
def cert1967 : SearchTree := .node [(5, .node [(10, .node []), (26, .node [])]), (11, .node [(10, .node [])]), (16, .node []), (21, .hole 0)]
theorem tree1967 : Closed state1967 := by
  apply closeTree state1967 [state1965] cert1967
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1965
  · decide
def state1978 := stateFrom [7, 28, 2, 1, 0] 2283800610 1442840788
def cert1978 : SearchTree := .node [(18, .node [(16, .node [])]), (23, .hole 0), (29, .node [])]
theorem tree1978 : Closed state1978 := by
  apply closeTree state1978 [state1967] cert1978
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1967
  · decide
def state2005 := stateFrom [28, 2, 1, 0] 2281701410 1409286228
def cert2005 : SearchTree := .node [(3, .node []), (7, .hole 0), (12, .node []), (15, .node []), (18, .node []), (21, .node []), (23, .node []), (29, .node [])]
theorem tree2005 : Closed state2005 := by
  apply closeTree state2005 [state1978] cert2005
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1978
  · decide
def state2051 := stateFrom [29, 2, 1, 0] 2415919122 1744830508
def cert2051 : SearchTree := .node [(3, .node []), (6, .node []), (16, .node []), (20, .node []), (25, .node []), (30, .node [])]
theorem tree2051 : Closed state2051 := by
  apply closeTree state2051 [] cert2051
  · simp
  · decide
def state2105 := stateFrom [30, 2, 1, 0] 2684354570 1342177300
def cert2105 : SearchTree := .node [(5, .node []), (7, .node []), (14, .node []), (16, .node []), (18, .node []), (19, .node []), (25, .node []), (27, .node [])]
theorem tree2105 : Closed state2105 := by
  apply closeTree state2105 [] cert2105
  · simp
  · decide
def state2106 := stateFrom [2, 1, 0] 2147483650 1073741828
def cert2106 : SearchTree := .node [(4, .hole 0), (5, .node [(6, .node [(30, .node [])]), (9, .node []), (18, .node []), (20, .node []), (30, .node [])]), (6, .hole 1), (7, .hole 2), (8, .hole 3), (9, .hole 4), (10, .hole 5), (11, .hole 6), (12, .hole 7), (13, .hole 8), (14, .hole 9), (15, .hole 10), (16, .hole 11), (17, .hole 12), (18, .hole 13), (19, .hole 14), (20, .hole 15), (21, .hole 16), (22, .hole 17), (23, .hole 18), (24, .hole 19), (25, .hole 20), (26, .hole 21), (27, .hole 22), (28, .hole 23), (29, .hole 24), (30, .hole 25)]
theorem tree2106 : Closed state2106 := by
  apply closeTree state2106 [state96, state201, state268, state355, state446, state507, state563, state646, state720, state808, state851, state898, state1143, state1296, state1361, state1423, state1475, state1530, state1566, state1622, state1714, state1766, state1916, state2005, state2051, state2105] cert2106
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree96
    · exact tree201
    · exact tree268
    · exact tree355
    · exact tree446
    · exact tree507
    · exact tree563
    · exact tree646
    · exact tree720
    · exact tree808
    · exact tree851
    · exact tree898
    · exact tree1143
    · exact tree1296
    · exact tree1361
    · exact tree1423
    · exact tree1475
    · exact tree1530
    · exact tree1566
    · exact tree1622
    · exact tree1714
    · exact tree1766
    · exact tree1916
    · exact tree2005
    · exact tree2051
    · exact tree2105
  · decide
def state2157 := stateFrom [8, 6, 3, 1, 0] 3355443238 654311880
def cert2157 : SearchTree := .node []
theorem tree2157 : Closed state2157 := by
  apply closeTree state2157 [] cert2157
  · simp
  · decide
def state2164 := stateFrom [10, 6, 3, 1, 0] 3657433270 616564296
def cert2164 : SearchTree := .node []
theorem tree2164 : Closed state2164 := by
  apply closeTree state2164 [] cert2164
  · simp
  · decide
def state2169 := stateFrom [11, 6, 3, 1, 0] 3372220710 610274376
def cert2169 : SearchTree := .node []
theorem tree2169 : Closed state2169 := by
  apply closeTree state2169 [] cert2169
  · simp
  · decide
end E34C.Sorted32
