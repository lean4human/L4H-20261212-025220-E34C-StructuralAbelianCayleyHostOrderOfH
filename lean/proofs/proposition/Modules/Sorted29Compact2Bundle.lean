import Sorted29Compact0Bundle

namespace E34C.Sorted29
set_option maxRecDepth 10000
def state1435 := stateFrom [4, 1, 0] 335544330 33554448
def cert1435 : SearchTree := .node [(6, .node [(7, .node []), (9, .node [])]), (8, .node [(5, .node [(6, .node [])]), (6, .node []), (11, .node [])]), (9, .hole 0), (10, .hole 1), (11, .hole 2), (12, .hole 3), (13, .hole 4), (14, .hole 5), (16, .hole 6), (18, .hole 7), (19, .hole 8), (20, .hole 9), (21, .hole 10), (22, .hole 11), (23, .hole 12), (24, .hole 13), (25, .hole 14), (27, .hole 15)]
theorem tree1435 : Closed state1435 := by
  apply closeTree state1435 [state1239, state1256, state1267, state1277, state1288, state1298, state1314, state1326, state1335, state1346, state1357, state1371, state1383, state1393, state1406, state1434] cert1435
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1239
    · exact tree1256
    · exact tree1267
    · exact tree1277
    · exact tree1288
    · exact tree1298
    · exact tree1314
    · exact tree1326
    · exact tree1335
    · exact tree1346
    · exact tree1357
    · exact tree1371
    · exact tree1383
    · exact tree1393
    · exact tree1406
    · exact tree1434
  · decide
def state1496 := stateFrom [10, 5, 1, 0] 303038994 17302560
def cert1496 : SearchTree := .node [(6, .node []), (14, .node [])]
theorem tree1496 : Closed state1496 := by
  apply closeTree state1496 [] cert1496
  · simp
  · decide
def state1517 := stateFrom [12, 5, 1, 0] 302254098 21106848
def cert1517 : SearchTree := .node [(23, .node [])]
theorem tree1517 : Closed state1517 := by
  apply closeTree state1517 [] cert1517
  · simp
  · decide
def state1543 := stateFrom [13, 5, 1, 0] 302125074 18948384
def cert1543 : SearchTree := .node [(9, .node []), (14, .node []), (22, .node [])]
theorem tree1543 : Closed state1543 := by
  apply closeTree state1543 [] cert1543
  · simp
  · decide
def state1554 := stateFrom [14, 5, 1, 0] 302063634 17875488
def cert1554 : SearchTree := .node [(18, .node [])]
theorem tree1554 : Closed state1554 := by
  apply closeTree state1554 [] cert1554
  · simp
  · decide
def state1565 := stateFrom [16, 5, 1, 0] 302039058 17115168
def cert1565 : SearchTree := .node [(20, .node [])]
theorem tree1565 : Closed state1565 := by
  apply closeTree state1565 [] cert1565
  · simp
  · decide
def state1583 := stateFrom [17, 5, 1, 0] 302063634 16912416
def cert1583 : SearchTree := .node [(18, .node []), (21, .node [])]
theorem tree1583 : Closed state1583 := by
  apply closeTree state1583 [] cert1583
  · simp
  · decide
def state1598 := stateFrom [18, 5, 1, 0] 302125074 17115168
def cert1598 : SearchTree := .node [(6, .node []), (22, .node [])]
theorem tree1598 : Closed state1598 := by
  apply closeTree state1598 [] cert1598
  · simp
  · decide
def state1608 := stateFrom [19, 5, 1, 0] 302254098 17351712
def cert1608 : SearchTree := .node []
theorem tree1608 : Closed state1608 := by
  apply closeTree state1608 [] cert1608
  · simp
  · decide
def state1621 := stateFrom [20, 5, 1, 0] 302515218 17875488
def cert1621 : SearchTree := .node []
theorem tree1621 : Closed state1621 := by
  apply closeTree state1621 [] cert1621
  · simp
  · decide
def state1634 := stateFrom [21, 5, 1, 0] 303038994 18948384
def cert1634 : SearchTree := .node [(22, .node [])]
theorem tree1634 : Closed state1634 := by
  apply closeTree state1634 [] cert1634
  · simp
  · decide
def state1655 := stateFrom [22, 5, 1, 0] 304087314 21106848
def cert1655 : SearchTree := .node [(13, .node []), (14, .node []), (18, .node [])]
theorem tree1655 : Closed state1655 := by
  apply closeTree state1655 [] cert1655
  · simp
  · decide
def state1666 := stateFrom [23, 5, 1, 0] 306184338 25430112
def cert1666 : SearchTree := .node [(27, .node [])]
theorem tree1666 : Closed state1666 := by
  apply closeTree state1666 [] cert1666
  · simp
  · decide
def state1676 := stateFrom [24, 5, 1, 0] 310378578 17302560
def cert1676 : SearchTree := .node []
theorem tree1676 : Closed state1676 := by
  apply closeTree state1676 [] cert1676
  · simp
  · decide
def state1704 := stateFrom [26, 5, 1, 0] 301989906 85983528
def cert1704 : SearchTree := .node [(6, .node []), (9, .node []), (22, .node []), (27, .node [])]
theorem tree1704 : Closed state1704 := by
  apply closeTree state1704 [] cert1704
  · simp
  · decide
def state1717 := stateFrom [27, 5, 1, 0] 369098778 155189412
def cert1717 : SearchTree := .node []
theorem tree1717 : Closed state1717 := by
  apply closeTree state1717 [] cert1717
  · simp
  · decide
def state1718 := stateFrom [5, 1, 0] 301989906 16777248
def cert1718 : SearchTree := .node [(7, .node [(8, .node []), (11, .node [])]), (8, .node [(6, .node []), (9, .node []), (12, .node [])]), (10, .hole 0), (11, .node []), (12, .hole 1), (13, .hole 2), (14, .hole 3), (16, .hole 4), (17, .hole 5), (18, .hole 6), (19, .hole 7), (20, .hole 8), (21, .hole 9), (22, .hole 10), (23, .hole 11), (24, .hole 12), (26, .hole 13), (27, .hole 14)]
theorem tree1718 : Closed state1718 := by
  apply closeTree state1718 [state1496, state1517, state1543, state1554, state1565, state1583, state1598, state1608, state1621, state1634, state1655, state1666, state1676, state1704, state1717] cert1718
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1496
    · exact tree1517
    · exact tree1543
    · exact tree1554
    · exact tree1565
    · exact tree1583
    · exact tree1598
    · exact tree1608
    · exact tree1621
    · exact tree1634
    · exact tree1655
    · exact tree1666
    · exact tree1676
    · exact tree1704
    · exact tree1717
  · decide
def state1800 := stateFrom [12, 6, 1, 0] 285476898 8523840
def cert1800 : SearchTree := .node [(7, .node []), (13, .node []), (17, .node [])]
theorem tree1800 : Closed state1800 := by
  apply closeTree state1800 [] cert1800
  · simp
  · decide
def state1820 := stateFrom [14, 6, 1, 0] 285286434 10535232
def cert1820 : SearchTree := .node []
theorem tree1820 : Closed state1820 := by
  apply closeTree state1820 [] cert1820
  · simp
  · decide
def state1833 := stateFrom [16, 6, 1, 0] 285261858 8987712
def cert1833 : SearchTree := .node [(11, .node []), (20, .node []), (21, .node [])]
theorem tree1833 : Closed state1833 := by
  apply closeTree state1833 [] cert1833
  · simp
  · decide
def state1845 := stateFrom [17, 6, 1, 0] 285286434 8788032
def cert1845 : SearchTree := .node []
theorem tree1845 : Closed state1845 := by
  apply closeTree state1845 [] cert1845
  · simp
  · decide
def state1861 := stateFrom [19, 6, 1, 0] 285476898 8987712
def cert1861 : SearchTree := .node [(7, .node [])]
theorem tree1861 : Closed state1861 := by
  apply closeTree state1861 [] cert1861
  · simp
  · decide
def state1874 := stateFrom [20, 6, 1, 0] 285738018 9486912
def cert1874 : SearchTree := .node [(16, .node [])]
theorem tree1874 : Closed state1874 := by
  apply closeTree state1874 [] cert1874
  · simp
  · decide
def state1885 := stateFrom [21, 6, 1, 0] 286261794 10535232
def cert1885 : SearchTree := .node [(16, .node []), (26, .node [])]
theorem tree1885 : Closed state1885 := by
  apply closeTree state1885 [] cert1885
  · simp
  · decide
def state1896 := stateFrom [22, 6, 1, 0] 287310114 12656832
def cert1896 : SearchTree := .node [(14, .node []), (27, .node [])]
theorem tree1896 : Closed state1896 := by
  apply closeTree state1896 [] cert1896
  · simp
  · decide
def state1908 := stateFrom [23, 6, 1, 0] 289407138 8523840
def cert1908 : SearchTree := .node []
theorem tree1908 : Closed state1908 := by
  apply closeTree state1908 [] cert1908
  · simp
  · decide
def state1934 := stateFrom [25, 6, 1, 0] 285212706 42468432
def cert1934 : SearchTree := .node [(7, .node []), (11, .node [(26, .node [])]), (20, .node []), (26, .node [])]
theorem tree1934 : Closed state1934 := by
  apply closeTree state1934 [] cert1934
  · simp
  · decide
def state1947 := stateFrom [26, 6, 1, 0] 318767154 76546632
def cert1947 : SearchTree := .node [(11, .node [])]
theorem tree1947 : Closed state1947 := by
  apply closeTree state1947 [] cert1947
  · simp
  · decide
def state1959 := stateFrom [27, 6, 1, 0] 352321578 144703812
def cert1959 : SearchTree := .node []
theorem tree1959 : Closed state1959 := by
  apply closeTree state1959 [] cert1959
  · simp
  · decide
def state1960 := stateFrom [6, 1, 0] 285212706 8388672
def cert1960 : SearchTree := .node [(8, .node [(13, .node [])]), (9, .node [(4, .node [])]), (10, .node [(11, .node []), (15, .node [])]), (12, .hole 0), (13, .node []), (14, .hole 1), (16, .hole 2), (17, .hole 3), (19, .hole 4), (20, .hole 5), (21, .hole 6), (22, .hole 7), (23, .hole 8), (25, .hole 9), (26, .hole 10), (27, .hole 11)]
theorem tree1960 : Closed state1960 := by
  apply closeTree state1960 [state1800, state1820, state1833, state1845, state1861, state1874, state1885, state1896, state1908, state1934, state1947, state1959] cert1960
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1800
    · exact tree1820
    · exact tree1833
    · exact tree1845
    · exact tree1861
    · exact tree1874
    · exact tree1885
    · exact tree1896
    · exact tree1908
    · exact tree1934
    · exact tree1947
    · exact tree1959
  · decide
def state2038 := stateFrom [14, 7, 1, 0] 276897858 4243584
def cert2038 : SearchTree := .node [(8, .node []), (15, .node []), (20, .node [])]
theorem tree2038 : Closed state2038 := by
  apply closeTree state2038 [] cert2038
  · simp
  · decide
def state2059 := stateFrom [17, 7, 1, 0] 276897858 4854912
def cert2059 : SearchTree := .node []
theorem tree2059 : Closed state2059 := by
  apply closeTree state2059 [] cert2059
  · simp
  · decide
def state2076 := stateFrom [18, 7, 1, 0] 276959298 4458624
def cert2076 : SearchTree := .node [(19, .node [])]
theorem tree2076 : Closed state2076 := by
  apply closeTree state2076 [] cert2076
  · simp
  · decide
def state2102 := stateFrom [19, 7, 1, 0] 277088322 4854912
def cert2102 : SearchTree := .node [(8, .node [(13, .node [(23, .node [(17, .node [])])])]), (13, .node []), (25, .node [])]
theorem tree2102 : Closed state2102 := by
  apply closeTree state2102 [] cert2102
  · simp
  · decide
def state2113 := stateFrom [20, 7, 1, 0] 277349442 5317248
def cert2113 : SearchTree := .node []
theorem tree2113 : Closed state2113 := by
  apply closeTree state2113 [] cert2113
  · simp
  · decide
def state2123 := stateFrom [21, 7, 1, 0] 277873218 6340992
def cert2123 : SearchTree := .node []
theorem tree2123 : Closed state2123 := by
  apply closeTree state2123 [] cert2123
  · simp
  · decide
def state2135 := stateFrom [22, 7, 1, 0] 278921538 4243584
def cert2135 : SearchTree := .node []
theorem tree2135 : Closed state2135 := by
  apply closeTree state2135 [] cert2135
  · simp
  · decide
def state2160 := stateFrom [24, 7, 1, 0] 276824130 21106848
def cert2160 : SearchTree := .node [(8, .node []), (13, .node []), (25, .node [])]
theorem tree2160 : Closed state2160 := by
  apply closeTree state2160 [] cert2160
  · simp
  · decide
def state2178 := stateFrom [25, 7, 1, 0] 293601378 38013072
def cert2178 : SearchTree := .node [(8, .node []), (19, .node [])]
theorem tree2178 : Closed state2178 := by
  apply closeTree state2178 [] cert2178
  · simp
  · decide
def state2196 := stateFrom [26, 7, 1, 0] 310378578 71828616
def cert2196 : SearchTree := .node [(3, .node [])]
theorem tree2196 : Closed state2196 := by
  apply closeTree state2196 [] cert2196
  · simp
  · decide
def state2207 := stateFrom [27, 7, 1, 0] 343933002 139461252
def cert2207 : SearchTree := .node []
theorem tree2207 : Closed state2207 := by
  apply closeTree state2207 [] cert2207
  · simp
  · decide
end E34C.Sorted29

namespace E34C.Sorted29
set_option maxRecDepth 10000
def state2208 := stateFrom [7, 1, 0] 276824130 4194432
def cert2208 : SearchTree := .node [(9, .node [(15, .node [])]), (10, .node []), (11, .node []), (12, .node [(13, .node [])]), (14, .hole 0), (16, .node [(22, .node [])]), (17, .hole 1), (18, .hole 2), (19, .hole 3), (20, .hole 4), (21, .hole 5), (22, .hole 6), (24, .hole 7), (25, .hole 8), (26, .hole 9), (27, .hole 10)]
theorem tree2208 : Closed state2208 := by
  apply closeTree state2208 [state2038, state2059, state2076, state2102, state2113, state2123, state2135, state2160, state2178, state2196, state2207] cert2208
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2038
    · exact tree2059
    · exact tree2076
    · exact tree2102
    · exact tree2113
    · exact tree2123
    · exact tree2135
    · exact tree2160
    · exact tree2178
    · exact tree2196
    · exact tree2207
  · decide
def state2271 := stateFrom [14, 8, 1, 0] 272703618 10535232
def cert2271 : SearchTree := .node [(15, .node []), (21, .node [])]
theorem tree2271 : Closed state2271 := by
  apply closeTree state2271 [] cert2271
  · simp
  · decide
def state2295 := stateFrom [16, 8, 1, 0] 272679042 2171136
def cert2295 : SearchTree := .node [(9, .node []), (17, .node [])]
theorem tree2295 : Closed state2295 := by
  apply closeTree state2295 [] cert2295
  · simp
  · decide
def state2316 := stateFrom [18, 8, 1, 0] 272765058 2886912
def cert2316 : SearchTree := .node []
theorem tree2316 : Closed state2316 := by
  apply closeTree state2316 [] cert2316
  · simp
  · decide
def state2328 := stateFrom [20, 8, 1, 0] 273155202 3281664
def cert2328 : SearchTree := .node []
theorem tree2328 : Closed state2328 := by
  apply closeTree state2328 [] cert2328
  · simp
  · decide
def state2338 := stateFrom [21, 8, 1, 0] 273678978 2171136
def cert2338 : SearchTree := .node []
theorem tree2338 : Closed state2338 := by
  apply closeTree state2338 [] cert2338
  · simp
  · decide
def state2352 := stateFrom [23, 8, 1, 0] 272629890 10535232
def cert2352 : SearchTree := .node [(24, .node [])]
theorem tree2352 : Closed state2352 := by
  apply closeTree state2352 [] cert2352
  · simp
  · decide
def state2366 := stateFrom [24, 8, 1, 0] 281018562 18948384
def cert2366 : SearchTree := .node [(9, .node [])]
theorem tree2366 : Closed state2366 := by
  apply closeTree state2366 [] cert2366
  · simp
  · decide
def state2375 := stateFrom [25, 8, 1, 0] 289407138 35787024
def cert2375 : SearchTree := .node []
theorem tree2375 : Closed state2375 := by
  apply closeTree state2375 [] cert2375
  · simp
  · decide
def state2389 := stateFrom [26, 8, 1, 0] 306184338 69470472
def cert2389 : SearchTree := .node [(12, .node [])]
theorem tree2389 : Closed state2389 := by
  apply closeTree state2389 [] cert2389
  · simp
  · decide
def state2402 := stateFrom [27, 8, 1, 0] 339738762 136840452
def cert2402 : SearchTree := .node [(5, .node [])]
theorem tree2402 : Closed state2402 := by
  apply closeTree state2402 [] cert2402
  · simp
  · decide
def state2403 := stateFrom [8, 1, 0] 272629890 2097408
def cert2403 : SearchTree := .node [(10, .node [(17, .node [])]), (11, .node []), (12, .node []), (13, .node [(25, .node [])]), (14, .hole 0), (16, .hole 1), (17, .node [(24, .node [])]), (18, .hole 2), (20, .hole 3), (21, .hole 4), (23, .hole 5), (24, .hole 6), (25, .hole 7), (26, .hole 8), (27, .hole 9)]
theorem tree2403 : Closed state2403 := by
  apply closeTree state2403 [state2271, state2295, state2316, state2328, state2338, state2352, state2366, state2375, state2389, state2402] cert2403
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2271
    · exact tree2295
    · exact tree2316
    · exact tree2328
    · exact tree2338
    · exact tree2352
    · exact tree2366
    · exact tree2375
    · exact tree2389
    · exact tree2402
  · decide
def state2467 := stateFrom [16, 9, 1, 0] 270582018 5317248
def cert2467 : SearchTree := .node [(17, .node []), (24, .node [])]
theorem tree2467 : Closed state2467 := by
  apply closeTree state2467 [] cert2467
  · simp
  · decide
def state2486 := stateFrom [18, 9, 1, 0] 270668034 1313280
def cert2486 : SearchTree := .node [(10, .node []), (26, .node [])]
theorem tree2486 : Closed state2486 := by
  apply closeTree state2486 [] cert2486
  · simp
  · decide
def state2504 := stateFrom [19, 9, 1, 0] 270797058 1574400
def cert2504 : SearchTree := .node [(20, .node []), (27, .node [])]
theorem tree2504 : Closed state2504 := by
  apply closeTree state2504 [] cert2504
  · simp
  · decide
def state2539 := stateFrom [22, 9, 1, 0] 270532866 5317248
def cert2539 : SearchTree := .node [(10, .node []), (14, .node []), (17, .node []), (23, .node [])]
theorem tree2539 : Closed state2539 := by
  apply closeTree state2539 [] cert2539
  · simp
  · decide
def state2551 := stateFrom [23, 9, 1, 0] 274727298 9486912
def cert2551 : SearchTree := .node [(16, .node [])]
theorem tree2551 : Closed state2551 := by
  apply closeTree state2551 [] cert2551
  · simp
  · decide
def state2570 := stateFrom [24, 9, 1, 0] 278921538 17875488
def cert2570 : SearchTree := .node [(16, .node [(17, .node [])]), (17, .node [])]
theorem tree2570 : Closed state2570 := by
  apply closeTree state2570 [] cert2570
  · simp
  · decide
def state2589 := stateFrom [25, 9, 1, 0] 287310114 34677264
def cert2589 : SearchTree := .node [(4, .node []), (17, .node [])]
theorem tree2589 : Closed state2589 := by
  apply closeTree state2589 [] cert2589
  · simp
  · decide
def state2608 := stateFrom [27, 9, 1, 0] 337641738 135531012
def cert2608 : SearchTree := .node []
theorem tree2608 : Closed state2608 := by
  apply closeTree state2608 [] cert2608
  · simp
  · decide
def state2609 := stateFrom [9, 1, 0] 270532866 1049088
def cert2609 : SearchTree := .node [(11, .node []), (12, .node [(20, .node [])]), (13, .node []), (14, .node [(26, .node [])]), (16, .hole 0), (18, .hole 1), (19, .hole 2), (20, .node []), (22, .hole 3), (23, .hole 4), (24, .hole 5), (25, .hole 6), (26, .node []), (27, .hole 7)]
theorem tree2609 : Closed state2609 := by
  apply closeTree state2609 [state2467, state2486, state2504, state2539, state2551, state2570, state2589, state2608] cert2609
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2467
    · exact tree2486
    · exact tree2504
    · exact tree2539
    · exact tree2551
    · exact tree2570
    · exact tree2589
    · exact tree2608
  · decide
def state2686 := stateFrom [18, 10, 1, 0] 269619714 2886912
def cert2686 : SearchTree := .node [(19, .node []), (27, .node [])]
theorem tree2686 : Closed state2686 := by
  apply closeTree state2686 [] cert2686
  · simp
  · decide
def state2714 := stateFrom [21, 10, 1, 0] 269484546 2886912
def cert2714 : SearchTree := .node [(12, .node []), (19, .node []), (22, .node [])]
theorem tree2714 : Closed state2714 := by
  apply closeTree state2714 [] cert2714
  · simp
  · decide
def state2726 := stateFrom [22, 10, 1, 0] 271581954 4854912
def cert2726 : SearchTree := .node []
theorem tree2726 : Closed state2726 := by
  apply closeTree state2726 [] cert2726
  · simp
  · decide
def state2737 := stateFrom [23, 10, 1, 0] 273678978 8987712
def cert2737 : SearchTree := .node []
theorem tree2737 : Closed state2737 := by
  apply closeTree state2737 [] cert2737
  · simp
  · decide
def state2748 := stateFrom [24, 10, 1, 0] 277873218 17351712
def cert2748 : SearchTree := .node []
theorem tree2748 : Closed state2748 := by
  apply closeTree state2748 [] cert2748
  · simp
  · decide
def state2761 := stateFrom [25, 10, 1, 0] 286261794 34128912
def cert2761 : SearchTree := .node []
theorem tree2761 : Closed state2761 := by
  apply closeTree state2761 [] cert2761
  · simp
  · decide
def state2781 := stateFrom [26, 10, 1, 0] 303038994 67707912
def cert2781 : SearchTree := .node [(6, .node []), (18, .node [])]
theorem tree2781 : Closed state2781 := by
  apply closeTree state2781 [] cert2781
  · simp
  · decide
def state2793 := stateFrom [27, 10, 1, 0] 336593418 134878212
def cert2793 : SearchTree := .node [(7, .node [])]
theorem tree2793 : Closed state2793 := by
  apply closeTree state2793 [] cert2793
  · simp
  · decide
def state2794 := stateFrom [10, 1, 0] 269484546 525312
def cert2794 : SearchTree := .node [(12, .node []), (13, .node [(22, .node [])]), (14, .node []), (16, .node [(11, .node []), (25, .node [])]), (17, .node []), (18, .hole 0), (21, .hole 1), (22, .hole 2), (23, .hole 3), (24, .hole 4), (25, .hole 5), (26, .hole 6), (27, .hole 7)]
theorem tree2794 : Closed state2794 := by
  apply closeTree state2794 [state2686, state2714, state2726, state2737, state2748, state2761, state2781, state2793] cert2794
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2686
    · exact tree2714
    · exact tree2726
    · exact tree2737
    · exact tree2748
    · exact tree2761
    · exact tree2781
    · exact tree2793
  · decide
def state2838 := stateFrom [17, 11, 1, 0] 269034498 8788032
def cert2838 : SearchTree := .node [(27, .node [])]
theorem tree2838 : Closed state2838 := by
  apply closeTree state2838 [] cert2838
  · simp
  · decide
def state2898 := stateFrom [20, 11, 1, 0] 268960770 1313280
def cert2898 : SearchTree := .node [(12, .node []), (15, .node [(16, .node [])]), (16, .node [(21, .node [])]), (21, .node [])]
theorem tree2898 : Closed state2898 := by
  apply closeTree state2898 [] cert2898
  · simp
  · decide
def state2929 := stateFrom [22, 11, 1, 0] 271058178 4458624
def cert2929 : SearchTree := .node [(3, .node [(12, .node [(28, .node [(18, .node [])])])]), (12, .node [])]
theorem tree2929 : Closed state2929 := by
  apply closeTree state2929 [] cert2929
  · simp
  · decide
def state2942 := stateFrom [23, 11, 1, 0] 273155202 8788032
def cert2942 : SearchTree := .node []
theorem tree2942 : Closed state2942 := by
  apply closeTree state2942 [] cert2942
  · simp
  · decide
def state2954 := stateFrom [24, 11, 1, 0] 277349442 17115168
def cert2954 : SearchTree := .node []
theorem tree2954 : Closed state2954 := by
  apply closeTree state2954 [] cert2954
  · simp
  · decide
def state2966 := stateFrom [25, 11, 1, 0] 285738018 33867792
def cert2966 : SearchTree := .node [(16, .node [])]
theorem tree2966 : Closed state2966 := by
  apply closeTree state2966 [] cert2966
  · simp
  · decide
def state2976 := stateFrom [26, 11, 1, 0] 302515218 67422216
def cert2976 : SearchTree := .node []
theorem tree2976 : Closed state2976 := by
  apply closeTree state2976 [] cert2976
  · simp
  · decide
def state2986 := stateFrom [27, 11, 1, 0] 336069642 134555652
def cert2986 : SearchTree := .node []
theorem tree2986 : Closed state2986 := by
  apply closeTree state2986 [] cert2986
  · simp
  · decide
def state2987 := stateFrom [11, 1, 0] 268960770 264192
def cert2987 : SearchTree := .node [(13, .node [(23, .node [])]), (14, .node [(27, .node [])]), (16, .node [(25, .node []), (26, .node [])]), (17, .hole 0), (18, .node []), (20, .hole 1), (22, .hole 2), (23, .hole 3), (24, .hole 4), (25, .hole 5), (26, .hole 6), (27, .hole 7)]
theorem tree2987 : Closed state2987 := by
  apply closeTree state2987 [state2838, state2898, state2929, state2942, state2954, state2966, state2976, state2986] cert2987
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2838
    · exact tree2898
    · exact tree2929
    · exact tree2942
    · exact tree2954
    · exact tree2966
    · exact tree2976
    · exact tree2986
  · decide
end E34C.Sorted29
