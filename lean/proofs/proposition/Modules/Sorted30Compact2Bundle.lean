import Sorted30Compact0Bundle

namespace E34C.Sorted30
set_option maxRecDepth 10000
def state1383 := stateFrom [13, 3, 1, 0] 805572614 135406600
def cert1383 : SearchTree := .node [(11, .node []), (14, .node []), (15, .node []), (21, .node [])]
theorem tree1383 : Closed state1383 := by
  apply closeTree state1383 [] cert1383
  · simp
  · decide
def state1412 := stateFrom [14, 3, 1, 0] 805445638 134825992
def cert1412 : SearchTree := .node [(15, .node [(16, .node [])]), (16, .node [])]
theorem tree1412 : Closed state1412 := by
  apply closeTree state1412 [] cert1412
  · simp
  · decide
def state1442 := stateFrom [15, 3, 1, 0] 805388294 134516744
def cert1442 : SearchTree := .node [(4, .node []), (5, .node []), (13, .node []), (19, .node [])]
theorem tree1442 : Closed state1442 := by
  apply closeTree state1442 [] cert1442
  · simp
  · decide
def state1482 := stateFrom [16, 3, 1, 0] 805339142 134438920
def cert1482 : SearchTree := .node [(4, .node []), (5, .node []), (14, .node []), (18, .node [])]
theorem tree1482 : Closed state1482 := by
  apply closeTree state1482 [] cert1482
  · simp
  · decide
def state1540 := stateFrom [5, 18, 3, 1, 0] 805445638 235180088
def cert1540 : SearchTree := .node [(19, .node [(13, .node []), (28, .node [])])]
theorem tree1540 : Closed state1540 := by
  apply closeTree state1540 [] cert1540
  · simp
  · decide
def state1570 := stateFrom [19, 18, 3, 1, 0] 805527558 135043080
def cert1570 : SearchTree := .node [(20, .node [(13, .node []), (28, .node [])])]
theorem tree1570 : Closed state1570 := by
  apply closeTree state1570 [] cert1570
  · simp
  · decide
def state1573 := stateFrom [20, 18, 3, 1, 0] 805445638 136092680
def cert1573 : SearchTree := .node []
theorem tree1573 : Closed state1573 := by
  apply closeTree state1573 [] cert1573
  · simp
  · decide
def state1579 := stateFrom [18, 3, 1, 0] 805445638 134516744
def cert1579 : SearchTree := .node [(4, .node [(5, .node [(13, .node []), (28, .node [])]), (20, .node [(13, .node []), (28, .node [])])]), (5, .hole 0), (16, .node []), (19, .hole 1), (20, .hole 2)]
theorem tree1579 : Closed state1579 := by
  apply closeTree state1579 [state1540, state1570, state1573] cert1579
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree1540
    · exact tree1570
    · exact tree1573
  · decide
def state1602 := stateFrom [19, 3, 1, 0] 805572614 134825992
def cert1602 : SearchTree := .node [(4, .node []), (20, .node []), (21, .node [])]
theorem tree1602 : Closed state1602 := by
  apply closeTree state1602 [] cert1602
  · simp
  · decide
def state1631 := stateFrom [20, 3, 1, 0] 805832710 135406600
def cert1631 : SearchTree := .node [(4, .node []), (5, .node []), (18, .node []), (21, .node []), (22, .node [])]
theorem tree1631 : Closed state1631 := by
  apply closeTree state1631 [] cert1631
  · simp
  · decide
def state1654 := stateFrom [21, 3, 1, 0] 806355974 136581640
def cert1654 : SearchTree := .node [(13, .node []), (22, .node [(23, .node [])]), (23, .node [])]
theorem tree1654 : Closed state1654 := by
  apply closeTree state1654 [] cert1654
  · simp
  · decide
def state1694 := stateFrom [24, 22, 3, 1, 0] 807404038 164104648
def cert1694 : SearchTree := .node []
theorem tree1694 : Closed state1694 := by
  apply closeTree state1694 [] cert1694
  · simp
  · decide
def state1696 := stateFrom [22, 3, 1, 0] 807404038 138938632
def cert1696 : SearchTree := .node [(12, .node [(13, .node [(9, .node [(19, .node [])])])]), (13, .node [(23, .node [])]), (23, .node [(24, .node [])]), (24, .hole 0)]
theorem tree1696 : Closed state1696 := by
  apply closeTree state1696 [state1694] cert1696
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1694
  · decide
def state1713 := stateFrom [23, 3, 1, 0] 809500934 143656072
def cert1713 : SearchTree := .node [(11, .node []), (21, .node []), (24, .node []), (25, .node [])]
theorem tree1713 : Closed state1713 := by
  apply closeTree state1713 [] cert1713
  · simp
  · decide
def state1727 := stateFrom [24, 3, 1, 0] 813695110 153092680
def cert1727 : SearchTree := .node [(25, .node []), (26, .node [])]
theorem tree1727 : Closed state1727 := by
  apply closeTree state1727 [] cert1727
  · simp
  · decide
def state1743 := stateFrom [25, 3, 1, 0] 822083654 171966760
def cert1743 : SearchTree := .node [(26, .node []), (27, .node [])]
theorem tree1743 : Closed state1743 := by
  apply closeTree state1743 [] cert1743
  · simp
  · decide
def state1765 := stateFrom [26, 3, 1, 0] 838860838 209715352
def cert1765 : SearchTree := .node [(4, .node []), (27, .node [])]
theorem tree1765 : Closed state1765 := by
  apply closeTree state1765 [] cert1765
  · simp
  · decide
def state1788 := stateFrom [27, 3, 1, 0] 872415254 150995016
def cert1788 : SearchTree := .node [(7, .node []), (23, .node []), (25, .node [])]
theorem tree1788 : Closed state1788 := by
  apply closeTree state1788 [] cert1788
  · simp
  · decide
def state1789 := stateFrom [3, 1, 0] 805306374 134217736
def cert1789 : SearchTree := .node [(6, .node [(4, .node []), (7, .node [(8, .node [(25, .node [(24, .node [])])])]), (8, .node [])]), (7, .hole 0), (8, .hole 1), (9, .hole 2), (10, .hole 3), (11, .hole 4), (12, .hole 5), (13, .hole 6), (14, .hole 7), (15, .hole 8), (16, .hole 9), (18, .hole 10), (19, .hole 11), (20, .hole 12), (21, .hole 13), (22, .hole 14), (23, .hole 15), (24, .hole 16), (25, .hole 17), (26, .hole 18), (27, .hole 19)]
theorem tree1789 : Closed state1789 := by
  apply closeTree state1789 [state1218, state1241, state1269, state1293, state1320, state1361, state1383, state1412, state1442, state1482, state1579, state1602, state1631, state1654, state1696, state1713, state1727, state1743, state1765, state1788] cert1789
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1218
    · exact tree1241
    · exact tree1269
    · exact tree1293
    · exact tree1320
    · exact tree1361
    · exact tree1383
    · exact tree1412
    · exact tree1442
    · exact tree1482
    · exact tree1579
    · exact tree1602
    · exact tree1631
    · exact tree1654
    · exact tree1696
    · exact tree1713
    · exact tree1727
    · exact tree1743
    · exact tree1765
    · exact tree1788
  · decide
def state1878 := stateFrom [9, 4, 1, 0] 675283210 102761008
def cert1878 : SearchTree := .node [(6, .node [(7, .node [])]), (7, .node [])]
theorem tree1878 : Closed state1878 := by
  apply closeTree state1878 [] cert1878
  · simp
  · decide
def state1899 := stateFrom [10, 4, 1, 0] 673186314 84935760
def cert1899 : SearchTree := .node [(7, .node []), (13, .node []), (19, .node []), (25, .node [])]
theorem tree1899 : Closed state1899 := by
  apply closeTree state1899 [] cert1899
  · simp
  · decide
def state1917 := stateFrom [11, 4, 1, 0] 672138250 76023952
def cert1917 : SearchTree := .node [(5, .node []), (14, .node [])]
theorem tree1917 : Closed state1917 := by
  apply closeTree state1917 [] cert1917
  · simp
  · decide
def state1930 := stateFrom [12, 4, 1, 0] 671614986 71569680
def cert1930 : SearchTree := .node [(15, .node []), (23, .node [])]
theorem tree1930 : Closed state1930 := by
  apply closeTree state1930 [] cert1930
  · simp
  · decide
def state1942 := stateFrom [13, 4, 1, 0] 671354890 69345808
def cert1942 : SearchTree := .node [(16, .node [])]
theorem tree1942 : Closed state1942 := by
  apply closeTree state1942 [] cert1942
  · simp
  · decide
def state1959 := stateFrom [14, 4, 1, 0] 671227914 68240400
def cert1959 : SearchTree := .node [(11, .node []), (21, .node [])]
theorem tree1959 : Closed state1959 := by
  apply closeTree state1959 [] cert1959
  · simp
  · decide
def state1975 := stateFrom [15, 4, 1, 0] 671170570 67667984
def cert1975 : SearchTree := .node [(18, .node [])]
theorem tree1975 : Closed state1975 := by
  apply closeTree state1975 [] cert1975
  · simp
  · decide
def state2007 := stateFrom [16, 4, 1, 0] 671121418 67457040
def cert2007 : SearchTree := .node [(5, .node []), (7, .node []), (10, .node []), (13, .node []), (19, .node []), (25, .node [])]
theorem tree2007 : Closed state2007 := by
  apply closeTree state2007 [] cert2007
  · simp
  · decide
def state2041 := stateFrom [17, 4, 1, 0] 671170570 67248144
def cert2041 : SearchTree := .node [(18, .node [(19, .node []), (20, .node [])]), (19, .node [(20, .node [])]), (20, .node [])]
theorem tree2041 : Closed state2041 := by
  apply closeTree state2041 [] cert2041
  · simp
  · decide
def state2062 := stateFrom [18, 4, 1, 0] 671227914 67457040
def cert2062 : SearchTree := .node [(5, .node []), (19, .node []), (21, .node [])]
theorem tree2062 : Closed state2062 := by
  apply closeTree state2062 [] cert2062
  · simp
  · decide
end E34C.Sorted30

namespace E34C.Sorted30
set_option maxRecDepth 10000
def state2085 := stateFrom [19, 4, 1, 0] 671354890 67667984
def cert2085 : SearchTree := .node [(7, .node []), (16, .node []), (22, .node [])]
theorem tree2085 : Closed state2085 := by
  apply closeTree state2085 [] cert2085
  · simp
  · decide
def state2095 := stateFrom [20, 4, 1, 0] 671614986 68240400
def cert2095 : SearchTree := .node [(23, .node [])]
theorem tree2095 : Closed state2095 := by
  apply closeTree state2095 [] cert2095
  · simp
  · decide
def state2108 := stateFrom [21, 4, 1, 0] 672138250 69345808
def cert2108 : SearchTree := .node [(24, .node [])]
theorem tree2108 : Closed state2108 := by
  apply closeTree state2108 [] cert2108
  · simp
  · decide
def state2129 := stateFrom [22, 4, 1, 0] 673186314 71569680
def cert2129 : SearchTree := .node [(7, .node []), (13, .node []), (19, .node []), (25, .node [])]
theorem tree2129 : Closed state2129 := by
  apply closeTree state2129 [] cert2129
  · simp
  · decide
def state2142 := stateFrom [23, 4, 1, 0] 675283210 76023952
def cert2142 : SearchTree := .node [(26, .node [])]
theorem tree2142 : Closed state2142 := by
  apply closeTree state2142 [] cert2142
  · simp
  · decide
def state2160 := stateFrom [24, 4, 1, 0] 679477386 84935760
def cert2160 : SearchTree := .node [(11, .node []), (21, .node [])]
theorem tree2160 : Closed state2160 := by
  apply closeTree state2160 [] cert2160
  · simp
  · decide
def state2179 := stateFrom [25, 4, 1, 0] 687865930 102761008
def cert2179 : SearchTree := .node [(10, .node []), (19, .node [])]
theorem tree2179 : Closed state2179 := by
  apply closeTree state2179 [] cert2179
  · simp
  · decide
def state2192 := stateFrom [26, 4, 1, 0] 704643114 71303440
def cert2192 : SearchTree := .node []
theorem tree2192 : Closed state2192 := by
  apply closeTree state2192 [] cert2192
  · simp
  · decide
def state2228 := stateFrom [28, 4, 1, 0] 671088650 352321620
def cert2228 : SearchTree := .node [(5, .node []), (7, .node []), (13, .node []), (16, .node []), (19, .node []), (25, .node [])]
theorem tree2228 : Closed state2228 := by
  apply closeTree state2228 [] cert2228
  · simp
  · decide
def state2229 := stateFrom [4, 1, 0] 671088650 67108880
def cert2229 : SearchTree := .node [(6, .node [(7, .node []), (9, .node [])]), (8, .node [(5, .node [(6, .node [])]), (6, .node []), (11, .node [])]), (9, .hole 0), (10, .hole 1), (11, .hole 2), (12, .hole 3), (13, .hole 4), (14, .hole 5), (15, .hole 6), (16, .hole 7), (17, .hole 8), (18, .hole 9), (19, .hole 10), (20, .hole 11), (21, .hole 12), (22, .hole 13), (23, .hole 14), (24, .hole 15), (25, .hole 16), (26, .hole 17), (28, .hole 18)]
theorem tree2229 : Closed state2229 := by
  apply closeTree state2229 [state1878, state1899, state1917, state1930, state1942, state1959, state1975, state2007, state2041, state2062, state2085, state2095, state2108, state2129, state2142, state2160, state2179, state2192, state2228] cert2229
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1878
    · exact tree1899
    · exact tree1917
    · exact tree1930
    · exact tree1942
    · exact tree1959
    · exact tree1975
    · exact tree2007
    · exact tree2041
    · exact tree2062
    · exact tree2085
    · exact tree2095
    · exact tree2108
    · exact tree2129
    · exact tree2142
    · exact tree2160
    · exact tree2179
    · exact tree2192
    · exact tree2228
  · decide
def state2300 := stateFrom [10, 5, 1, 0] 606077458 34604064
def cert2300 : SearchTree := .node [(6, .node []), (14, .node [])]
theorem tree2300 : Closed state2300 := by
  apply closeTree state2300 [] cert2300
  · simp
  · decide
def state2313 := stateFrom [11, 5, 1, 0] 605029394 50858080
def cert2313 : SearchTree := .node [(15, .node [])]
theorem tree2313 : Closed state2313 := by
  apply closeTree state2313 [] cert2313
  · simp
  · decide
def state2324 := stateFrom [12, 5, 1, 0] 604506130 42209440
def cert2324 : SearchTree := .node [(16, .node [])]
theorem tree2324 : Closed state2324 := by
  apply closeTree state2324 [] cert2324
  · simp
  · decide
def state2354 := stateFrom [13, 5, 1, 0] 604246034 37888288
def cert2354 : SearchTree := .node [(9, .node []), (14, .node []), (17, .node [])]
theorem tree2354 : Closed state2354 := by
  apply closeTree state2354 [] cert2354
  · simp
  · decide
def state2367 := stateFrom [14, 5, 1, 0] 604119058 35734048
def cert2367 : SearchTree := .node [(6, .node [])]
theorem tree2367 : Closed state2367 := by
  apply closeTree state2367 [] cert2367
  · simp
  · decide
def state2388 := stateFrom [15, 5, 1, 0] 604061714 34636832
def cert2388 : SearchTree := .node [(11, .node []), (19, .node []), (21, .node [])]
theorem tree2388 : Closed state2388 := by
  apply closeTree state2388 [] cert2388
  · simp
  · decide
def state2411 := stateFrom [16, 5, 1, 0] 604012562 34162720
def cert2411 : SearchTree := .node [(6, .node []), (9, .node []), (17, .node []), (20, .node [])]
theorem tree2411 : Closed state2411 := by
  apply closeTree state2411 [] cert2411
  · simp
  · decide
def state2433 := stateFrom [19, 5, 1, 0] 604246034 34162720
def cert2433 : SearchTree := .node [(23, .node [])]
theorem tree2433 : Closed state2433 := by
  apply closeTree state2433 [] cert2433
  · simp
  · decide
def state2455 := stateFrom [20, 5, 1, 0] 604506130 34636832
def cert2455 : SearchTree := .node [(9, .node []), (16, .node []), (24, .node [])]
theorem tree2455 : Closed state2455 := by
  apply closeTree state2455 [] cert2455
  · simp
  · decide
def state2475 := stateFrom [21, 5, 1, 0] 605029394 35734048
def cert2475 : SearchTree := .node [(6, .node []), (25, .node [])]
theorem tree2475 : Closed state2475 := by
  apply closeTree state2475 [] cert2475
  · simp
  · decide
def state2490 := stateFrom [22, 5, 1, 0] 606077458 37888288
def cert2490 : SearchTree := .node [(23, .node [])]
theorem tree2490 : Closed state2490 := by
  apply closeTree state2490 [] cert2490
  · simp
  · decide
def state2505 := stateFrom [23, 5, 1, 0] 608174354 42209440
def cert2505 : SearchTree := .node [(14, .node [])]
theorem tree2505 : Closed state2505 := by
  apply closeTree state2505 [] cert2505
  · simp
  · decide
def state2516 := stateFrom [24, 5, 1, 0] 612368530 50858080
def cert2516 : SearchTree := .node [(28, .node [])]
theorem tree2516 : Closed state2516 := by
  apply closeTree state2516 [] cert2516
  · simp
  · decide
def state2533 := stateFrom [25, 5, 1, 0] 620757074 34604064
def cert2533 : SearchTree := .node [(11, .node []), (21, .node [])]
theorem tree2533 : Closed state2533 := by
  apply closeTree state2533 [] cert2533
  · simp
  · decide
def state2572 := stateFrom [28, 27, 5, 1, 0] 612368530 440402220
def cert2572 : SearchTree := .node []
theorem tree2572 : Closed state2572 := by
  apply closeTree state2572 [] cert2572
  · simp
  · decide
def state2573 := stateFrom [27, 5, 1, 0] 603979794 171966760
def cert2573 : SearchTree := .node [(6, .node []), (7, .node []), (9, .node []), (12, .node []), (16, .node []), (20, .node []), (23, .node []), (25, .node []), (28, .hole 0)]
theorem tree2573 : Closed state2573 := by
  apply closeTree state2573 [state2572] cert2573
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2572
  · decide
def state2594 := stateFrom [28, 5, 1, 0] 738197530 310378660
def cert2594 : SearchTree := .node [(6, .node []), (25, .node [])]
theorem tree2594 : Closed state2594 := by
  apply closeTree state2594 [] cert2594
  · simp
  · decide
def state2595 := stateFrom [5, 1, 0] 603979794 33554464
def cert2595 : SearchTree := .node [(7, .node [(8, .node []), (11, .node [])]), (8, .node [(6, .node []), (9, .node []), (12, .node [])]), (10, .hole 0), (11, .hole 1), (12, .hole 2), (13, .hole 3), (14, .hole 4), (15, .hole 5), (16, .hole 6), (17, .node []), (19, .hole 7), (20, .hole 8), (21, .hole 9), (22, .hole 10), (23, .hole 11), (24, .hole 12), (25, .hole 13), (27, .hole 14), (28, .hole 15)]
theorem tree2595 : Closed state2595 := by
  apply closeTree state2595 [state2300, state2313, state2324, state2354, state2367, state2388, state2411, state2433, state2455, state2475, state2490, state2505, state2516, state2533, state2573, state2594] cert2595
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2300
    · exact tree2313
    · exact tree2324
    · exact tree2354
    · exact tree2367
    · exact tree2388
    · exact tree2411
    · exact tree2433
    · exact tree2455
    · exact tree2475
    · exact tree2490
    · exact tree2505
    · exact tree2516
    · exact tree2533
    · exact tree2573
    · exact tree2594
  · decide
def state2654 := stateFrom [10, 6, 1, 0] 572523042 84935760
def cert2654 : SearchTree := .node [(11, .node []), (15, .node [])]
theorem tree2654 : Closed state2654 := by
  apply closeTree state2654 [] cert2654
  · simp
  · decide
def state2686 := stateFrom [12, 6, 1, 0] 570951714 17043520
def cert2686 : SearchTree := .node [(7, .node []), (13, .node []), (17, .node [])]
theorem tree2686 : Closed state2686 := by
  apply closeTree state2686 [] cert2686
  · simp
  · decide
def state2717 := stateFrom [14, 6, 1, 0] 570564642 21053760
def cert2717 : SearchTree := .node [(10, .node []), (19, .node [])]
theorem tree2717 : Closed state2717 := by
  apply closeTree state2717 [] cert2717
  · simp
  · decide
def state2736 := stateFrom [15, 6, 1, 0] 570507298 18907712
def cert2736 : SearchTree := .node [(10, .node []), (11, .node []), (20, .node [])]
theorem tree2736 : Closed state2736 := by
  apply closeTree state2736 [] cert2736
  · simp
  · decide
def state2761 := stateFrom [16, 6, 1, 0] 570458146 17908800
def cert2761 : SearchTree := .node [(7, .node []), (11, .node []), (17, .node []), (21, .node [])]
theorem tree2761 : Closed state2761 := by
  apply closeTree state2761 [] cert2761
  · simp
  · decide
def state2770 := stateFrom [17, 6, 1, 0] 570507298 17442880
def cert2770 : SearchTree := .node []
theorem tree2770 : Closed state2770 := by
  apply closeTree state2770 [] cert2770
  · simp
  · decide
def state2800 := stateFrom [18, 6, 1, 0] 570564642 17043520
def cert2800 : SearchTree := .node [(7, .node []), (19, .node []), (23, .node [])]
theorem tree2800 : Closed state2800 := by
  apply closeTree state2800 [] cert2800
  · simp
  · decide
def state2823 := stateFrom [19, 6, 1, 0] 570691618 17442880
def cert2823 : SearchTree := .node [(7, .node []), (24, .node [])]
theorem tree2823 : Closed state2823 := by
  apply closeTree state2823 [] cert2823
  · simp
  · decide
end E34C.Sorted30
