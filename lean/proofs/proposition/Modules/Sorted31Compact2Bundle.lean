import Sorted31Compact0Bundle

namespace E34C.Sorted31
set_option maxRecDepth 10000
def state1233 := stateFrom [2, 1, 0] 1073741826 536870916
def cert1233 : SearchTree := .node [(4, .hole 0), (5, .node [(6, .node []), (9, .node []), (19, .node []), (29, .node [])]), (6, .hole 1), (7, .hole 2), (8, .hole 3), (9, .hole 4), (10, .hole 5), (11, .hole 6), (12, .hole 7), (13, .hole 8), (14, .hole 9), (15, .hole 10), (18, .hole 11), (19, .hole 12), (20, .hole 13), (21, .hole 14), (22, .hole 15), (23, .hole 16), (24, .hole 17), (25, .hole 18), (26, .hole 19), (27, .hole 20), (28, .hole 21), (29, .hole 22)]
theorem tree1233 : Closed state1233 := by
  apply closeTree state1233 [state75, state152, state194, state238, state318, state359, state401, state437, state477, state532, state572, state599, state639, state759, state800, state860, state907, state969, state1030, state1086, state1146, state1188, state1232] cert1233
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree75
    · exact tree152
    · exact tree194
    · exact tree238
    · exact tree318
    · exact tree359
    · exact tree401
    · exact tree437
    · exact tree477
    · exact tree532
    · exact tree572
    · exact tree599
    · exact tree639
    · exact tree759
    · exact tree800
    · exact tree860
    · exact tree907
    · exact tree969
    · exact tree1030
    · exact tree1086
    · exact tree1146
    · exact tree1188
    · exact tree1232
  · decide
def state1329 := stateFrom [7, 3, 1, 0] 1644167238 419430552
def cert1329 : SearchTree := .node [(5, .node []), (8, .node [(9, .node [])]), (9, .node [])]
theorem tree1329 : Closed state1329 := by
  apply closeTree state1329 [] cert1329
  · simp
  · decide
def state1355 := stateFrom [8, 3, 1, 0] 1627390086 343933224
def cert1355 : SearchTree := .node [(9, .node []), (10, .node [])]
theorem tree1355 : Closed state1355 := by
  apply closeTree state1355 [] cert1355
  · simp
  · decide
def state1386 := stateFrom [9, 3, 1, 0] 1619001606 306184776
def cert1386 : SearchTree := .node [(4, .node []), (7, .node []), (10, .node []), (11, .node [])]
theorem tree1386 : Closed state1386 := by
  apply closeTree state1386 [] cert1386
  · simp
  · decide
def state1411 := stateFrom [10, 3, 1, 0] 1614807558 287310984
def cert1411 : SearchTree := .node [(11, .node []), (12, .node [])]
theorem tree1411 : Closed state1411 := by
  apply closeTree state1411 [] cert1411
  · simp
  · decide
def state1449 := stateFrom [11, 3, 1, 0] 1612710918 277874952
def cert1449 : SearchTree := .node [(5, .node []), (7, .node []), (12, .node [(13, .node [])]), (13, .node [])]
theorem tree1449 : Closed state1449 := by
  apply closeTree state1449 [] cert1449
  · simp
  · decide
def state1484 := stateFrom [13, 12, 3, 1, 0] 1613761542 273429000
def cert1484 : SearchTree := .node [(14, .node [(20, .node [(9, .node []), (19, .node [])])]), (23, .node [(20, .node [(9, .node []), (19, .node [])])])]
theorem tree1484 : Closed state1484 := by
  apply closeTree state1484 [] cert1484
  · simp
  · decide
def state1496 := stateFrom [12, 3, 1, 0] 1611663366 273158664
def cert1496 : SearchTree := .node [(4, .node []), (13, .hole 0), (14, .node []), (23, .node [])]
theorem tree1496 : Closed state1496 := by
  apply closeTree state1496 [state1484] cert1496
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1484
  · decide
def state1516 := stateFrom [13, 3, 1, 0] 1611141126 270803976
def cert1516 : SearchTree := .node [(4, .node []), (14, .node []), (15, .node [])]
theorem tree1516 : Closed state1516 := by
  apply closeTree state1516 [] cert1516
  · simp
  · decide
def state1541 := stateFrom [14, 3, 1, 0] 1610883078 269633544
def cert1541 : SearchTree := .node [(12, .node []), (15, .node []), (16, .node [])]
theorem tree1541 : Closed state1541 := by
  apply closeTree state1541 [] cert1541
  · simp
  · decide
def state1568 := stateFrom [15, 3, 1, 0] 1610760198 269062152
def cert1568 : SearchTree := .node [(4, .node []), (16, .node [])]
theorem tree1568 : Closed state1568 := by
  apply closeTree state1568 [] cert1568
  · simp
  · decide
def state1620 := stateFrom [14, 29, 19, 18, 17, 3, 1, 0] 1610711046 473857080
def cert1620 : SearchTree := .node [(27, .node [(12, .node [])]), (28, .node [(12, .node [])])]
theorem tree1620 : Closed state1620 := by
  apply closeTree state1620 [] cert1620
  · simp
  · decide
def state1625 := stateFrom [29, 19, 18, 17, 3, 1, 0] 1610711046 339639336
def cert1625 : SearchTree := .node [(13, .node [(27, .node [(11, .node [(12, .node [])]), (12, .node [])])]), (14, .hole 0), (27, .node []), (28, .node [])]
theorem tree1625 : Closed state1625 := by
  apply closeTree state1625 [state1620] cert1625
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1620
  · decide
def state1626 := stateFrom [19, 18, 17, 3, 1, 0] 1610711046 269381640
def cert1626 : SearchTree := .node [(29, .hole 0)]
theorem tree1626 : Closed state1626 := by
  apply closeTree state1626 [state1625] cert1626
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1625
  · decide
def state1632 := stateFrom [18, 17, 3, 1, 0] 1610711046 268853256
def cert1632 : SearchTree := .node [(19, .hole 0)]
theorem tree1632 : Closed state1632 := by
  apply closeTree state1632 [state1626] cert1632
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1626
  · decide
def state1645 := stateFrom [17, 3, 1, 0] 1610711046 268582920
def cert1645 : SearchTree := .node [(4, .node []), (5, .node []), (10, .node []), (18, .hole 0), (19, .node [])]
theorem tree1645 : Closed state1645 := by
  apply closeTree state1645 [state1632] cert1645
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1632
  · decide
def state1672 := stateFrom [18, 3, 1, 0] 1610760198 268804104
def cert1672 : SearchTree := .node [(4, .node []), (20, .node [])]
theorem tree1672 : Closed state1672 := by
  apply closeTree state1672 [] cert1672
  · simp
  · decide
def state1701 := stateFrom [19, 3, 1, 0] 1610883078 269062152
def cert1701 : SearchTree := .node [(5, .node []), (20, .node [(21, .node [])]), (21, .node [])]
theorem tree1701 : Closed state1701 := by
  apply closeTree state1701 [] cert1701
  · simp
  · decide
def state1739 := stateFrom [20, 3, 1, 0] 1611141126 269633544
def cert1739 : SearchTree := .node [(4, .node [(5, .node [])]), (5, .node []), (18, .node []), (21, .node []), (22, .node [])]
theorem tree1739 : Closed state1739 := by
  apply closeTree state1739 [] cert1739
  · simp
  · decide
def state1769 := stateFrom [21, 3, 1, 0] 1611663366 270803976
def cert1769 : SearchTree := .node [(4, .node []), (19, .node []), (22, .node [(23, .node [])]), (23, .node [])]
theorem tree1769 : Closed state1769 := by
  apply closeTree state1769 [] cert1769
  · simp
  · decide
def state1795 := stateFrom [22, 3, 1, 0] 1612710918 273158664
def cert1795 : SearchTree := .node [(23, .node [(24, .node [(10, .node [(9, .node [])])])]), (24, .node [])]
theorem tree1795 : Closed state1795 := by
  apply closeTree state1795 [] cert1795
  · simp
  · decide
def state1818 := stateFrom [23, 3, 1, 0] 1614807558 277874952
def cert1818 : SearchTree := .node [(13, .node []), (21, .node []), (24, .node [(25, .node [])]), (25, .node [])]
theorem tree1818 : Closed state1818 := by
  apply closeTree state1818 [] cert1818
  · simp
  · decide
def state1832 := stateFrom [24, 3, 1, 0] 1619001606 287310984
def cert1832 : SearchTree := .node [(25, .node []), (26, .node [])]
theorem tree1832 : Closed state1832 := by
  apply closeTree state1832 [] cert1832
  · simp
  · decide
def state1846 := stateFrom [25, 3, 1, 0] 1627390086 306184776
def cert1846 : SearchTree := .node [(26, .node []), (27, .node [])]
theorem tree1846 : Closed state1846 := by
  apply closeTree state1846 [] cert1846
  · simp
  · decide
def state1871 := stateFrom [26, 3, 1, 0] 1644167238 343933224
def cert1871 : SearchTree := .node [(27, .node [(28, .node [(6, .node [])])]), (28, .node [])]
theorem tree1871 : Closed state1871 := by
  apply closeTree state1871 [] cert1871
  · simp
  · decide
def state1900 := stateFrom [27, 3, 1, 0] 1677721638 419430552
def cert1900 : SearchTree := .node [(4, .node []), (8, .node []), (28, .node [])]
theorem tree1900 : Closed state1900 := by
  apply closeTree state1900 [] cert1900
  · simp
  · decide
def state1925 := stateFrom [28, 3, 1, 0] 1744830486 301989960
def cert1925 : SearchTree := .node [(7, .node []), (24, .node []), (26, .node [])]
theorem tree1925 : Closed state1925 := by
  apply closeTree state1925 [] cert1925
  · simp
  · decide
end E34C.Sorted31

namespace E34C.Sorted31
set_option maxRecDepth 10000
def state1926 := stateFrom [3, 1, 0] 1610612742 268435464
def cert1926 : SearchTree := .node [(6, .node [(4, .node []), (7, .node [(8, .node [(26, .node [(24, .node []), (25, .node [])])])]), (8, .node [])]), (7, .hole 0), (8, .hole 1), (9, .hole 2), (10, .hole 3), (11, .hole 4), (12, .hole 5), (13, .hole 6), (14, .hole 7), (15, .hole 8), (17, .hole 9), (18, .hole 10), (19, .hole 11), (20, .hole 12), (21, .hole 13), (22, .hole 14), (23, .hole 15), (24, .hole 16), (25, .hole 17), (26, .hole 18), (27, .hole 19), (28, .hole 20)]
theorem tree1926 : Closed state1926 := by
  apply closeTree state1926 [state1329, state1355, state1386, state1411, state1449, state1496, state1516, state1541, state1568, state1645, state1672, state1701, state1739, state1769, state1795, state1818, state1832, state1846, state1871, state1900, state1925] cert1926
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1329
    · exact tree1355
    · exact tree1386
    · exact tree1411
    · exact tree1449
    · exact tree1496
    · exact tree1516
    · exact tree1541
    · exact tree1568
    · exact tree1645
    · exact tree1672
    · exact tree1701
    · exact tree1739
    · exact tree1769
    · exact tree1795
    · exact tree1818
    · exact tree1832
    · exact tree1846
    · exact tree1871
    · exact tree1900
    · exact tree1925
  · decide
def state2036 := stateFrom [9, 4, 1, 0] 1350566154 205521456
def cert2036 : SearchTree := .node [(6, .node [(7, .node [(28, .node [(25, .node []), (26, .node [])])])]), (7, .node []), (12, .node [])]
theorem tree2036 : Closed state2036 := by
  apply closeTree state2036 [] cert2036
  · simp
  · decide
def state2055 := stateFrom [10, 4, 1, 0] 1346372106 169870416
def cert2055 : SearchTree := .node [(7, .node []), (13, .node [])]
theorem tree2055 : Closed state2055 := by
  apply closeTree state2055 [] cert2055
  · simp
  · decide
def state2082 := stateFrom [11, 4, 1, 0] 1344275466 152045712
def cert2082 : SearchTree := .node [(5, .node []), (14, .node []), (25, .node [])]
theorem tree2082 : Closed state2082 := by
  apply closeTree state2082 [] cert2082
  · simp
  · decide
def state2096 := stateFrom [12, 4, 1, 0] 1343227914 143134992
def cert2096 : SearchTree := .node [(15, .node [])]
theorem tree2096 : Closed state2096 := by
  apply closeTree state2096 [] cert2096
  · simp
  · decide
def state2112 := stateFrom [13, 4, 1, 0] 1342705674 138682896
def cert2112 : SearchTree := .node [(16, .node [])]
theorem tree2112 : Closed state2112 := by
  apply closeTree state2112 [] cert2112
  · simp
  · decide
def state2127 := stateFrom [14, 4, 1, 0] 1342447626 136463376
def cert2127 : SearchTree := .node [(17, .node [])]
theorem tree2127 : Closed state2127 := by
  apply closeTree state2127 [] cert2127
  · simp
  · decide
def state2140 := stateFrom [15, 4, 1, 0] 1342324746 135366672
def cert2140 : SearchTree := .node []
theorem tree2140 : Closed state2140 := by
  apply closeTree state2140 [] cert2140
  · simp
  · decide
def state2163 := stateFrom [17, 4, 1, 0] 1342275594 134635536
def cert2163 : SearchTree := .node [(19, .node [(20, .node [])]), (20, .node [])]
theorem tree2163 : Closed state2163 := by
  apply closeTree state2163 [] cert2163
  · simp
  · decide
def state2188 := stateFrom [19, 4, 1, 0] 1342447626 134844432
def cert2188 : SearchTree := .node [(5, .node []), (6, .node []), (17, .node []), (22, .node [])]
theorem tree2188 : Closed state2188 := by
  apply closeTree state2188 [] cert2188
  · simp
  · decide
def state2204 := stateFrom [20, 4, 1, 0] 1342705674 135366672
def cert2204 : SearchTree := .node [(17, .node []), (23, .node [])]
theorem tree2204 : Closed state2204 := by
  apply closeTree state2204 [] cert2204
  · simp
  · decide
def state2217 := stateFrom [21, 4, 1, 0] 1343227914 136463376
def cert2217 : SearchTree := .node [(24, .node [])]
theorem tree2217 : Closed state2217 := by
  apply closeTree state2217 [] cert2217
  · simp
  · decide
def state2230 := stateFrom [22, 4, 1, 0] 1344275466 138682896
def cert2230 : SearchTree := .node [(25, .node [])]
theorem tree2230 : Closed state2230 := by
  apply closeTree state2230 [] cert2230
  · simp
  · decide
def state2242 := stateFrom [23, 4, 1, 0] 1346372106 143134992
def cert2242 : SearchTree := .node [(26, .node [])]
theorem tree2242 : Closed state2242 := by
  apply closeTree state2242 [] cert2242
  · simp
  · decide
def state2255 := stateFrom [24, 4, 1, 0] 1350566154 152045712
def cert2255 : SearchTree := .node [(27, .node [])]
theorem tree2255 : Closed state2255 := by
  apply closeTree state2255 [] cert2255
  · simp
  · decide
def state2274 := stateFrom [25, 4, 1, 0] 1358954634 169870416
def cert2274 : SearchTree := .node [(11, .node [])]
theorem tree2274 : Closed state2274 := by
  apply closeTree state2274 [] cert2274
  · simp
  · decide
def state2287 := stateFrom [26, 4, 1, 0] 1375731786 205521456
def cert2287 : SearchTree := .node []
theorem tree2287 : Closed state2287 := by
  apply closeTree state2287 [] cert2287
  · simp
  · decide
def state2301 := stateFrom [27, 4, 1, 0] 1409286186 142606608
def cert2301 : SearchTree := .node []
theorem tree2301 : Closed state2301 := by
  apply closeTree state2301 [] cert2301
  · simp
  · decide
def state2338 := stateFrom [29, 4, 1, 0] 1342177290 704643156
def cert2338 : SearchTree := .node [(5, .node []), (7, .node []), (13, .node []), (26, .node [])]
theorem tree2338 : Closed state2338 := by
  apply closeTree state2338 [] cert2338
  · simp
  · decide
def state2339 := stateFrom [4, 1, 0] 1342177290 134217744
def cert2339 : SearchTree := .node [(6, .node [(7, .node []), (9, .node [])]), (8, .node [(5, .node [(6, .node [])]), (6, .node []), (11, .node [])]), (9, .hole 0), (10, .hole 1), (11, .hole 2), (12, .hole 3), (13, .hole 4), (14, .hole 5), (15, .hole 6), (17, .hole 7), (19, .hole 8), (20, .hole 9), (21, .hole 10), (22, .hole 11), (23, .hole 12), (24, .hole 13), (25, .hole 14), (26, .hole 15), (27, .hole 16), (29, .hole 17)]
theorem tree2339 : Closed state2339 := by
  apply closeTree state2339 [state2036, state2055, state2082, state2096, state2112, state2127, state2140, state2163, state2188, state2204, state2217, state2230, state2242, state2255, state2274, state2287, state2301, state2338] cert2339
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2036
    · exact tree2055
    · exact tree2082
    · exact tree2096
    · exact tree2112
    · exact tree2127
    · exact tree2140
    · exact tree2163
    · exact tree2188
    · exact tree2204
    · exact tree2217
    · exact tree2230
    · exact tree2242
    · exact tree2255
    · exact tree2274
    · exact tree2287
    · exact tree2301
    · exact tree2338
  · decide
def state2423 := stateFrom [10, 5, 1, 0] 1212154386 69207072
def cert2423 : SearchTree := .node [(6, .node [(14, .node [])]), (14, .node []), (19, .node [])]
theorem tree2423 : Closed state2423 := by
  apply closeTree state2423 [] cert2423
  · simp
  · decide
def state2453 := stateFrom [11, 5, 1, 0] 1210057746 101714016
def cert2453 : SearchTree := .node [(7, .node []), (8, .node []), (9, .node []), (15, .node [])]
theorem tree2453 : Closed state2453 := by
  apply closeTree state2453 [] cert2453
  · simp
  · decide
def state2472 := stateFrom [12, 5, 1, 0] 1209010194 84414624
def cert2472 : SearchTree := .node [(9, .node []), (13, .node []), (16, .node [])]
theorem tree2472 : Closed state2472 := by
  apply closeTree state2472 [] cert2472
  · simp
  · decide
def state2494 := stateFrom [13, 5, 1, 0] 1208487954 75768096
def cert2494 : SearchTree := .node [(6, .node []), (9, .node []), (17, .node []), (24, .node []), (25, .node [])]
theorem tree2494 : Closed state2494 := by
  apply closeTree state2494 [] cert2494
  · simp
  · decide
def state2514 := stateFrom [14, 5, 1, 0] 1208229906 71451168
def cert2514 : SearchTree := .node [(6, .node [])]
theorem tree2514 : Closed state2514 := by
  apply closeTree state2514 [] cert2514
  · simp
  · decide
def state2527 := stateFrom [15, 5, 1, 0] 1208107026 69305376
def cert2527 : SearchTree := .node [(19, .node [])]
theorem tree2527 : Closed state2527 := by
  apply closeTree state2527 [] cert2527
  · simp
  · decide
def state2540 := stateFrom [17, 5, 1, 0] 1208057874 67784736
def cert2540 : SearchTree := .node [(21, .node [])]
theorem tree2540 : Closed state2540 := by
  apply closeTree state2540 [] cert2540
  · simp
  · decide
def state2563 := stateFrom [18, 5, 1, 0] 1208107026 67379232
def cert2563 : SearchTree := .node [(19, .node []), (20, .node []), (22, .node [])]
theorem tree2563 : Closed state2563 := by
  apply closeTree state2563 [] cert2563
  · simp
  · decide
def state2588 := stateFrom [19, 5, 1, 0] 1208229906 67784736
def cert2588 : SearchTree := .node [(6, .node []), (20, .node []), (23, .node [])]
theorem tree2588 : Closed state2588 := by
  apply closeTree state2588 [] cert2588
  · simp
  · decide
def state2599 := stateFrom [20, 5, 1, 0] 1208487954 68257824
def cert2599 : SearchTree := .node [(24, .node [])]
theorem tree2599 : Closed state2599 := by
  apply closeTree state2599 [] cert2599
  · simp
  · decide
def state2612 := stateFrom [21, 5, 1, 0] 1209010194 69305376
def cert2612 : SearchTree := .node [(25, .node [])]
theorem tree2612 : Closed state2612 := by
  apply closeTree state2612 [] cert2612
  · simp
  · decide
def state2625 := stateFrom [22, 5, 1, 0] 1210057746 71451168
def cert2625 : SearchTree := .node [(26, .node [])]
theorem tree2625 : Closed state2625 := by
  apply closeTree state2625 [] cert2625
  · simp
  · decide
def state2659 := stateFrom [23, 5, 1, 0] 1212154386 75768096
def cert2659 : SearchTree := .node [(6, .node []), (14, .node []), (19, .node [])]
theorem tree2659 : Closed state2659 := by
  apply closeTree state2659 [] cert2659
  · simp
  · decide
def state2680 := stateFrom [24, 5, 1, 0] 1216348434 84414624
def cert2680 : SearchTree := .node [(13, .node []), (16, .node []), (20, .node [])]
theorem tree2680 : Closed state2680 := by
  apply closeTree state2680 [] cert2680
  · simp
  · decide
def state2691 := stateFrom [25, 5, 1, 0] 1224736914 101714016
def cert2691 : SearchTree := .node [(29, .node [])]
theorem tree2691 : Closed state2691 := by
  apply closeTree state2691 [] cert2691
  · simp
  · decide
def state2703 := stateFrom [26, 5, 1, 0] 1241514066 69207072
def cert2703 : SearchTree := .node []
theorem tree2703 : Closed state2703 := by
  apply closeTree state2703 [] cert2703
  · simp
  · decide
def state2747 := stateFrom [29, 28, 5, 1, 0] 1224736914 880804140
def cert2747 : SearchTree := .node []
theorem tree2747 : Closed state2747 := by
  apply closeTree state2747 [] cert2747
  · simp
  · decide
end E34C.Sorted31
