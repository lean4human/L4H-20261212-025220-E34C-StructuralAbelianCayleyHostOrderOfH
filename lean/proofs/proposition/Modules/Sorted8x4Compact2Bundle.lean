import Sorted8x4Compact0Bundle

namespace E34C.Sorted8x4
set_option maxRecDepth 10000
def state1434 := stateFrom [27, 25, 9, 1, 0] 17039630 234950144
def cert1434 : SearchTree := .node []
theorem tree1434 : Closed state1434 := by
  apply closeTree state1434 [] cert1434
  · simp
  · decide
def state1435 := stateFrom [25, 9, 1, 0] 16777482 167840256
def cert1435 : SearchTree := .node [(10, .node [(11, .node []), (27, .node [])]), (11, .node [(26, .node [])]), (17, .node [(19, .node [])]), (19, .node []), (26, .hole 0), (27, .hole 1)]
theorem tree1435 : Closed state1435 := by
  apply closeTree state1435 [state1433, state1434] cert1435
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree1433
    · exact tree1434
  · decide
def state1441 := stateFrom [26, 9, 1, 0] 50333962 201983488
def cert1441 : SearchTree := .node [(10, .node []), (27, .node [])]
theorem tree1441 : Closed state1441 := by
  apply closeTree state1441 [] cert1441
  · simp
  · decide
def state1498 := stateFrom [27, 9, 1, 0] 83887370 134480384
def cert1498 : SearchTree := .node [(16, .node [(17, .node []), (19, .node [])]), (17, .node [(19, .node [])]), (19, .node [])]
theorem tree1498 : Closed state1498 := by
  apply closeTree state1498 [] cert1498
  · simp
  · decide
def state1499 := stateFrom [9, 1, 0] 16777482 134218240
def cert1499 : SearchTree := .node [(11, .node [(17, .node []), (19, .node [])]), (12, .hole 0), (13, .node [(29, .node [])]), (16, .node []), (18, .hole 1), (19, .hole 2), (25, .hole 3), (26, .hole 4), (27, .hole 5)]
theorem tree1499 : Closed state1499 := by
  apply closeTree state1499 [state1259, state1294, state1355, state1435, state1441, state1498] cert1499
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1259
    · exact tree1294
    · exact tree1355
    · exact tree1435
    · exact tree1441
    · exact tree1498
  · decide
def state1520 := stateFrom [1, 0] 10 0
def cert1520 : SearchTree := .node [(2, .hole 0), (4, .hole 1), (8, .hole 2), (9, .hole 3), (16, .node [(18, .node [(4, .node [])])]), (17, .node [(19, .node [(4, .node [])])]), (18, .node []), (19, .node [])]
theorem tree1520 : Closed state1520 := by
  apply closeTree state1520 [state198, state1017, state1222, state1499] cert1520
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree198
    · exact tree1017
    · exact tree1222
    · exact tree1499
  · decide
def state1595 := stateFrom [9, 4, 2, 0] 1107298372 2550137392
def cert1595 : SearchTree := .node [(7, .node []), (10, .node []), (15, .node []), (16, .node []), (22, .node []), (29, .node [])]
theorem tree1595 : Closed state1595 := by
  apply closeTree state1595 [] cert1595
  · simp
  · decide
def state1632 := stateFrom [12, 4, 2, 0] 1077952580 286265616
def cert1632 : SearchTree := .node [(10, .node [(26, .node [(16, .node []), (22, .node []), (30, .node [])])]), (18, .node []), (26, .node [])]
theorem tree1632 : Closed state1632 := by
  apply closeTree state1632 [] cert1632
  · simp
  · decide
def state1660 := stateFrom [13, 4, 2, 0] 1075871812 411050512
def cert1660 : SearchTree := .node [(10, .node []), (11, .node []), (19, .node []), (24, .node []), (25, .node [])]
theorem tree1660 : Closed state1660 := by
  apply closeTree state1660 [] cert1660
  · simp
  · decide
def state1695 := stateFrom [16, 4, 2, 0] 1074004036 269553680
def cert1695 : SearchTree := .node [(1, .node []), (13, .node []), (14, .node [(22, .node [])]), (22, .node [])]
theorem tree1695 : Closed state1695 := by
  apply closeTree state1695 [] cert1695
  · simp
  · decide
def state1739 := stateFrom [18, 4, 2, 0] 1073807428 272908304
def cert1739 : SearchTree := .node [(1, .node []), (12, .node [(20, .node [(8, .node []), (24, .node []), (30, .node [])])]), (20, .node [])]
theorem tree1739 : Closed state1739 := by
  apply closeTree state1739 [] cert1739
  · simp
  · decide
def state1761 := stateFrom [20, 4, 2, 0] 1077952580 269553680
def cert1761 : SearchTree := .node [(5, .node []), (10, .node []), (13, .node []), (18, .node []), (26, .node [])]
theorem tree1761 : Closed state1761 := by
  apply closeTree state1761 [] cert1761
  · simp
  · decide
def state1783 := stateFrom [22, 4, 2, 0] 1074794564 272908304
def cert1783 : SearchTree := .node [(5, .node []), (10, .node []), (13, .node []), (16, .node []), (24, .node [])]
theorem tree1783 : Closed state1783 := by
  apply closeTree state1783 [] cert1783
  · simp
  · decide
def state1789 := stateFrom [24, 4, 2, 0] 1140851780 286265616
def cert1789 : SearchTree := .node [(18, .node []), (22, .node [])]
theorem tree1789 : Closed state1789 := by
  apply closeTree state1789 [] cert1789
  · simp
  · decide
def state1794 := stateFrom [26, 4, 2, 0] 1090519364 339756048
def cert1794 : SearchTree := .node [(20, .node [])]
theorem tree1794 : Closed state1794 := by
  apply closeTree state1794 [] cert1794
  · simp
  · decide
def state1873 := stateFrom [13, 28, 4, 2, 0] 1208615492 295739664
def cert1873 : SearchTree := .node []
theorem tree1873 : Closed state1873 := by
  apply closeTree state1873 [] cert1873
  · simp
  · decide
def state1874 := stateFrom [14, 28, 4, 2, 0] 1141113924 290476304
def cert1874 : SearchTree := .node []
theorem tree1874 : Closed state1874 := by
  apply closeTree state1874 [] cert1874
  · simp
  · decide
def state1884 := stateFrom [16, 28, 4, 2, 0] 1074794564 285540624
def cert1884 : SearchTree := .node [(18, .node [])]
theorem tree1884 : Closed state1884 := by
  apply closeTree state1884 [] cert1884
  · simp
  · decide
def state1885 := stateFrom [18, 28, 4, 2, 0] 1077952580 285540624
def cert1885 : SearchTree := .node []
theorem tree1885 : Closed state1885 := by
  apply closeTree state1885 [] cert1885
  · simp
  · decide
def state1886 := stateFrom [22, 28, 4, 2, 0] 1141113924 290476304
def cert1886 : SearchTree := .node []
theorem tree1886 : Closed state1886 := by
  apply closeTree state1886 [] cert1886
  · simp
  · decide
def state1887 := stateFrom [26, 28, 4, 2, 0] 1077952580 352322832
def cert1887 : SearchTree := .node []
theorem tree1887 : Closed state1887 := by
  apply closeTree state1887 [] cert1887
  · simp
  · decide
def state1888 := stateFrom [28, 4, 2, 0] 1073741892 285212944
def cert1888 : SearchTree := .node [(1, .node [(3, .node [])]), (5, .node []), (10, .node [(26, .node [(14, .node []), (16, .node []), (22, .node [])])]), (13, .hole 0), (14, .hole 1), (16, .hole 2), (18, .hole 3), (22, .hole 4), (26, .hole 5)]
theorem tree1888 : Closed state1888 := by
  apply closeTree state1888 [state1873, state1874, state1884, state1885, state1886, state1887] cert1888
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1873
    · exact tree1874
    · exact tree1884
    · exact tree1885
    · exact tree1886
    · exact tree1887
  · decide
def state1889 := stateFrom [4, 2, 0] 1073741892 268435472
def cert1889 : SearchTree := .node [(5, .node [(11, .node [])]), (8, .node [(9, .node []), (14, .node []), (18, .node [])]), (9, .hole 0), (12, .hole 1), (13, .hole 2), (14, .node [(16, .node [])]), (16, .hole 3), (18, .hole 4), (20, .hole 5), (22, .hole 6), (24, .hole 7), (26, .hole 8), (28, .hole 9)]
theorem tree1889 : Closed state1889 := by
  apply closeTree state1889 [state1595, state1632, state1660, state1695, state1739, state1761, state1783, state1789, state1794, state1888] cert1889
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1595
    · exact tree1632
    · exact tree1660
    · exact tree1695
    · exact tree1739
    · exact tree1761
    · exact tree1783
    · exact tree1789
    · exact tree1794
    · exact tree1888
  · decide
def state1946 := stateFrom [16, 8, 2, 0] 67372036 16843008
def cert1946 : SearchTree := .node [(1, .node [(3, .node [])]), (12, .node [(14, .node [])]), (13, .node [(15, .node [])])]
theorem tree1946 : Closed state1946 := by
  apply closeTree state1946 [] cert1946
  · simp
  · decide
end E34C.Sorted8x4

namespace E34C.Sorted8x4
set_option maxRecDepth 10000
def state1995 := stateFrom [24, 8, 2, 0] 67109892 16843008
def cert1995 : SearchTree := .node [(1, .node [(3, .node []), (18, .node []), (19, .node [])]), (9, .node [(11, .node []), (27, .node [])]), (18, .node [])]
theorem tree1995 : Closed state1995 := by
  apply closeTree state1995 [] cert1995
  · simp
  · decide
def state1996 := stateFrom [8, 2, 0] 67109892 16777472
def cert1996 : SearchTree := .node [(9, .node [(19, .node [])]), (12, .node [(18, .node []), (30, .node [])]), (13, .node [(29, .node [])]), (16, .hole 0), (24, .hole 1)]
theorem tree1996 : Closed state1996 := by
  apply closeTree state1996 [state1946, state1995] cert1996
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree1946
    · exact tree1995
  · decide
def state2117 := stateFrom [16, 27, 9, 2, 0] 33556484 134545920
def cert2117 : SearchTree := .node []
theorem tree2117 : Closed state2117 := by
  apply closeTree state2117 [] cert2117
  · simp
  · decide
def state2118 := stateFrom [27, 9, 2, 0] 33556484 134480384
def cert2118 : SearchTree := .node [(1, .node [(3, .node []), (16, .node []), (17, .node [])]), (4, .node []), (8, .node [(10, .node []), (24, .node [])]), (16, .hole 0)]
theorem tree2118 : Closed state2118 := by
  apply closeTree state2118 [state2117] cert2118
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2117
  · decide
def state2119 := stateFrom [9, 2, 0] 33556484 134218240
def cert2119 : SearchTree := .node [(18, .node [(1, .node [(3, .node [])]), (4, .node [])]), (27, .hole 0)]
theorem tree2119 : Closed state2119 := by
  apply closeTree state2119 [state2118] cert2119
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2118
  · decide
def state2122 := stateFrom [2, 0] 4 0
def cert2122 : SearchTree := .node [(4, .hole 0), (8, .hole 1), (9, .hole 2), (16, .node []), (18, .node [])]
theorem tree2122 : Closed state2122 := by
  apply closeTree state2122 [state1889, state1996, state2119] cert2122
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree1889
    · exact tree1996
    · exact tree2119
  · decide
def state2241 := stateFrom [3, 1, 4, 0] 2952790192 14
def cert2241 : SearchTree := .node [(6, .node [(30, .node [])]), (10, .node []), (16, .node []), (17, .node []), (18, .node []), (19, .node []), (30, .node [])]
theorem tree2241 : Closed state2241 := by
  apply closeTree state2241 [] cert2241
  · simp
  · decide
def state2296 := stateFrom [6, 1, 4, 0] 805306516 3221225578
def cert2296 : SearchTree := .node [(3, .node []), (9, .node []), (10, .node []), (30, .node [])]
theorem tree2296 : Closed state2296 := by
  apply closeTree state2296 [] cert2296
  · simp
  · decide
def state2353 := stateFrom [24, 8, 1, 4, 0] 939590288 51386634
def cert2353 : SearchTree := .node []
theorem tree2353 : Closed state2353 := by
  apply closeTree state2353 [] cert2353
  · simp
  · decide
def state2355 := stateFrom [30, 8, 1, 4, 0] 809517200 1191185738
def cert2355 : SearchTree := .node []
theorem tree2355 : Closed state2355 := by
  apply closeTree state2355 [] cert2355
  · simp
  · decide
def state2357 := stateFrom [8, 1, 4, 0] 805306512 50333962
def cert2357 : SearchTree := .node [(3, .node []), (5, .node [(23, .node [])]), (10, .node []), (12, .node [(30, .node [])]), (15, .node []), (23, .node []), (24, .hole 0), (30, .hole 1)]
theorem tree2357 : Closed state2357 := by
  apply closeTree state2357 [state2353, state2355] cert2357
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree2353
    · exact tree2355
  · decide
def state2405 := stateFrom [10, 1, 4, 0] 1879048400 201328138
def cert2405 : SearchTree := .node [(3, .node []), (14, .node [])]
theorem tree2405 : Closed state2405 := by
  apply closeTree state2405 [] cert2405
  · simp
  · decide
def state2483 := stateFrom [14, 11, 1, 4, 0] 813703312 104877066
def cert2483 : SearchTree := .node [(30, .node [(13, .node [(9, .node [])]), (16, .node [(12, .node [])]), (23, .node [(19, .node [])])])]
theorem tree2483 : Closed state2483 := by
  apply closeTree state2483 [] cert2483
  · simp
  · decide
def state2506 := stateFrom [22, 11, 1, 4, 0] 807436432 105139210
def cert2506 : SearchTree := .node []
theorem tree2506 : Closed state2506 := by
  apply closeTree state2506 [] cert2506
  · simp
  · decide
def state2511 := stateFrom [25, 11, 1, 4, 0] 822346128 102796298
def cert2511 : SearchTree := .node []
theorem tree2511 : Closed state2511 := by
  apply closeTree state2511 [] cert2511
  · simp
  · decide
def state2512 := stateFrom [30, 11, 1, 4, 0] 813703312 1174408266
def cert2512 : SearchTree := .node []
theorem tree2512 : Closed state2512 := by
  apply closeTree state2512 [] cert2512
  · simp
  · decide
def state2514 := stateFrom [11, 1, 4, 0] 805306512 100666378
def cert2514 : SearchTree := .node [(3, .node []), (5, .node []), (6, .node []), (9, .node []), (12, .node []), (14, .hole 0), (15, .node []), (19, .node []), (20, .node []), (22, .hole 1), (25, .hole 2), (30, .hole 3)]
theorem tree2514 : Closed state2514 := by
  apply closeTree state2514 [state2483, state2506, state2511, state2512] cert2514
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree2483
    · exact tree2506
    · exact tree2511
    · exact tree2512
  · decide
def state2557 := stateFrom [12, 1, 4, 0] 822083984 3182602
def cert2557 : SearchTree := .node [(5, .node [(9, .node [])]), (9, .node []), (16, .node []), (19, .node []), (20, .node []), (30, .node [])]
theorem tree2557 : Closed state2557 := by
  apply closeTree state2557 [] cert2557
  · simp
  · decide
def state2585 := stateFrom [13, 1, 4, 0] 939524752 9449482
def cert2585 : SearchTree := .node [(5, .node []), (10, .node []), (17, .node [])]
theorem tree2585 : Closed state2585 := by
  apply closeTree state2585 [] cert2585
  · simp
  · decide
def state2605 := stateFrom [14, 1, 4, 0] 872416400 12607498
def cert2605 : SearchTree := .node [(5, .node []), (17, .node [])]
theorem tree2605 : Closed state2605 := by
  apply closeTree state2605 [] cert2605
  · simp
  · decide
def state2639 := stateFrom [15, 1, 4, 0] 838862992 6340618
def cert2639 : SearchTree := .node [(5, .node []), (18, .node []), (19, .node []), (30, .node [])]
theorem tree2639 : Closed state2639 := by
  apply closeTree state2639 [] cert2639
  · simp
  · decide
def state2705 := stateFrom [17, 1, 4, 0] 813703312 720906
def cert2705 : SearchTree := .node [(5, .node []), (9, .node []), (14, .node []), (20, .node []), (21, .node []), (25, .node []), (30, .node [])]
theorem tree2705 : Closed state2705 := by
  apply closeTree state2705 [] cert2705
  · simp
  · decide
def state2723 := stateFrom [18, 1, 4, 0] 809517200 917514
def cert2723 : SearchTree := .node [(15, .node [])]
theorem tree2723 : Closed state2723 := by
  apply closeTree state2723 [] cert2723
  · simp
  · decide
def state2792 := stateFrom [21, 26, 22, 19, 1, 4, 0] 840992912 3294516330
def cert2792 : SearchTree := .node [(10, .node []), (14, .node [(24, .node [])]), (17, .node []), (24, .node [])]
theorem tree2792 : Closed state2792 := by
  apply closeTree state2792 [] cert2792
  · simp
  · decide
def state2799 := stateFrom [28, 26, 22, 19, 1, 4, 0] 840992912 3318637930
def cert2799 : SearchTree := .node [(3, .node []), (17, .node []), (24, .node [])]
theorem tree2799 : Closed state2799 := by
  apply closeTree state2799 [] cert2799
  · simp
  · decide
end E34C.Sorted8x4
