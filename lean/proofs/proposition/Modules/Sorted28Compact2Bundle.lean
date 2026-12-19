import Sorted28Compact0Bundle

namespace E34C.Sorted28
set_option maxRecDepth 10000
def state1596 := stateFrom [13, 6, 1, 0] 142676002 6332608
def cert1596 : SearchTree := .node [(18, .node [])]
theorem tree1596 : Closed state1596 := by
  apply closeTree state1596 [] cert1596
  · simp
  · decide
def state1625 := stateFrom [15, 6, 1, 0] 142622754 4760128
def cert1625 : SearchTree := .node [(10, .node [(11, .node [(23, .node [])])]), (11, .node []), (20, .node [])]
theorem tree1625 : Closed state1625 := by
  apply closeTree state1625 [] cert1625
  · simp
  · decide
def state1633 := stateFrom [16, 6, 1, 0] 142647330 4527168
def cert1633 : SearchTree := .node []
theorem tree1633 : Closed state1633 := by
  apply closeTree state1633 [] cert1633
  · simp
  · decide
def state1654 := stateFrom [17, 6, 1, 0] 142676002 4327488
def cert1654 : SearchTree := .node [(18, .node []), (22, .node [])]
theorem tree1654 : Closed state1654 := by
  apply closeTree state1654 [] cert1654
  · simp
  · decide
def state1671 := stateFrom [18, 6, 1, 0] 142739490 4527168
def cert1671 : SearchTree := .node [(7, .node [])]
theorem tree1671 : Closed state1671 := by
  apply closeTree state1671 [] cert1671
  · simp
  · decide
def state1680 := stateFrom [19, 6, 1, 0] 142869538 4760128
def cert1680 : SearchTree := .node [(20, .node [])]
theorem tree1680 : Closed state1680 := by
  apply closeTree state1680 [] cert1680
  · simp
  · decide
def state1698 := stateFrom [20, 6, 1, 0] 143131170 5259584
def cert1698 : SearchTree := .node [(11, .node []), (15, .node []), (25, .node [])]
theorem tree1698 : Closed state1698 := by
  apply closeTree state1698 [] cert1698
  · simp
  · decide
def state1706 := stateFrom [21, 6, 1, 0] 143655202 6332608
def cert1706 : SearchTree := .node []
theorem tree1706 : Closed state1706 := by
  apply closeTree state1706 [] cert1706
  · simp
  · decide
def state1715 := stateFrom [22, 6, 1, 0] 144703650 4264000
def cert1715 : SearchTree := .node []
theorem tree1715 : Closed state1715 := by
  apply closeTree state1715 [] cert1715
  · simp
  · decide
def state1733 := stateFrom [24, 6, 1, 0] 142606370 21234768
def cert1733 : SearchTree := .node [(7, .node []), (15, .node []), (25, .node [])]
theorem tree1733 : Closed state1733 := by
  apply closeTree state1733 [] cert1733
  · simp
  · decide
def state1746 := stateFrom [25, 6, 1, 0] 159383602 38273608
def cert1746 : SearchTree := .node [(11, .node []), (20, .node [])]
theorem tree1746 : Closed state1746 := by
  apply closeTree state1746 [] cert1746
  · simp
  · decide
def state1756 := stateFrom [26, 6, 1, 0] 176160810 72352068
def cert1756 : SearchTree := .node []
theorem tree1756 : Closed state1756 := by
  apply closeTree state1756 [] cert1756
  · simp
  · decide
def state1757 := stateFrom [6, 1, 0] 142606370 4194368
def cert1757 : SearchTree := .node [(8, .node []), (9, .node []), (10, .node [(11, .node []), (15, .node [])]), (12, .node [(7, .node [])]), (13, .hole 0), (14, .node []), (15, .hole 1), (16, .hole 2), (17, .hole 3), (18, .hole 4), (19, .hole 5), (20, .hole 6), (21, .hole 7), (22, .hole 8), (24, .hole 9), (25, .hole 10), (26, .hole 11)]
theorem tree1757 : Closed state1757 := by
  apply closeTree state1757 [state1596, state1625, state1633, state1654, state1671, state1680, state1698, state1706, state1715, state1733, state1746, state1756] cert1757
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1596
    · exact tree1625
    · exact tree1633
    · exact tree1654
    · exact tree1671
    · exact tree1680
    · exact tree1698
    · exact tree1706
    · exact tree1715
    · exact tree1733
    · exact tree1746
    · exact tree1756
  · decide
def state1825 := stateFrom [14, 7, 1, 0] 138453058 2113664
def cert1825 : SearchTree := .node [(8, .node []), (20, .node [])]
theorem tree1825 : Closed state1825 := by
  apply closeTree state1825 [] cert1825
  · simp
  · decide
def state1852 := stateFrom [16, 7, 1, 0] 138453058 2691712
def cert1852 : SearchTree := .node []
theorem tree1852 : Closed state1852 := by
  apply closeTree state1852 [] cert1852
  · simp
  · decide
def state1862 := stateFrom [17, 7, 1, 0] 138481730 2493568
def cert1862 : SearchTree := .node []
theorem tree1862 : Closed state1862 := by
  apply closeTree state1862 [] cert1862
  · simp
  · decide
def state1872 := stateFrom [19, 7, 1, 0] 138675266 2691712
def cert1872 : SearchTree := .node []
theorem tree1872 : Closed state1872 := by
  apply closeTree state1872 [] cert1872
  · simp
  · decide
def state1881 := stateFrom [20, 7, 1, 0] 138936898 3187072
def cert1881 : SearchTree := .node []
theorem tree1881 : Closed state1881 := by
  apply closeTree state1881 [] cert1881
  · simp
  · decide
def state1902 := stateFrom [21, 7, 1, 0] 139460930 2113664
def cert1902 : SearchTree := .node [(13, .node []), (15, .node [])]
theorem tree1902 : Closed state1902 := by
  apply closeTree state1902 [] cert1902
  · simp
  · decide
def state1927 := stateFrom [23, 7, 1, 0] 138412098 10555552
def cert1927 : SearchTree := .node [(8, .node []), (15, .node []), (17, .node []), (24, .node [])]
theorem tree1927 : Closed state1927 := by
  apply closeTree state1927 [] cert1927
  · simp
  · decide
def state1936 := stateFrom [24, 7, 1, 0] 146800738 19007632
def cert1936 : SearchTree := .node []
theorem tree1936 : Closed state1936 := by
  apply closeTree state1936 [] cert1936
  · simp
  · decide
def state1947 := stateFrom [25, 7, 1, 0] 155189330 35914888
def cert1947 : SearchTree := .node []
theorem tree1947 : Closed state1947 := by
  apply closeTree state1947 [] cert1947
  · simp
  · decide
def state1955 := stateFrom [26, 7, 1, 0] 171966538 69730948
def cert1955 : SearchTree := .node []
theorem tree1955 : Closed state1955 := by
  apply closeTree state1955 [] cert1955
  · simp
  · decide
def state1956 := stateFrom [7, 1, 0] 138412098 2097280
def cert1956 : SearchTree := .node [(9, .node [(15, .node [])]), (10, .node []), (11, .node []), (12, .node [(13, .node [])]), (14, .hole 0), (15, .node [(21, .node [])]), (16, .hole 1), (17, .hole 2), (19, .hole 3), (20, .hole 4), (21, .hole 5), (23, .hole 6), (24, .hole 7), (25, .hole 8), (26, .hole 9)]
theorem tree1956 : Closed state1956 := by
  apply closeTree state1956 [state1825, state1852, state1862, state1872, state1881, state1902, state1927, state1936, state1947, state1955] cert1956
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1825
    · exact tree1852
    · exact tree1862
    · exact tree1872
    · exact tree1881
    · exact tree1902
    · exact tree1927
    · exact tree1936
    · exact tree1947
    · exact tree1955
  · decide
def state2035 := stateFrom [16, 8, 1, 0] 136355970 1118464
def cert2035 : SearchTree := .node [(9, .node [(23, .node [])]), (23, .node [])]
theorem tree2035 : Closed state2035 := by
  apply closeTree state2035 [] cert2035
  · simp
  · decide
def state2057 := stateFrom [18, 8, 1, 0] 136448130 1312000
def cert2057 : SearchTree := .node [(19, .node []), (25, .node [])]
theorem tree2057 : Closed state2057 := by
  apply closeTree state2057 [] cert2057
  · simp
  · decide
def state2074 := stateFrom [19, 8, 1, 0] 136578178 1706752
def cert2074 : SearchTree := .node [(9, .node []), (26, .node [])]
theorem tree2074 : Closed state2074 := by
  apply closeTree state2074 [] cert2074
  · simp
  · decide
def state2112 := stateFrom [22, 8, 1, 0] 136315010 5259584
def cert2112 : SearchTree := .node [(9, .node []), (15, .node []), (23, .node [])]
theorem tree2112 : Closed state2112 := by
  apply closeTree state2112 [] cert2112
  · simp
  · decide
def state2122 := stateFrom [23, 8, 1, 0] 140509378 9478432
def cert2122 : SearchTree := .node [(9, .node [])]
theorem tree2122 : Closed state2122 := by
  apply closeTree state2122 [] cert2122
  · simp
  · decide
def state2143 := stateFrom [25, 8, 1, 0] 153092242 34736392
def cert2143 : SearchTree := .node []
theorem tree2143 : Closed state2143 := by
  apply closeTree state2143 [] cert2143
  · simp
  · decide
def state2158 := stateFrom [26, 8, 1, 0] 169869450 68420868
def cert2158 : SearchTree := .node [(5, .node [])]
theorem tree2158 : Closed state2158 := by
  apply closeTree state2158 [] cert2158
  · simp
  · decide
def state2159 := stateFrom [8, 1, 0] 136315010 1048832
def cert2159 : SearchTree := .node [(10, .node []), (11, .node []), (12, .node []), (13, .node []), (14, .node []), (16, .hole 0), (17, .node []), (18, .hole 1), (19, .hole 2), (20, .node []), (22, .hole 3), (23, .hole 4), (24, .node []), (25, .hole 5), (26, .hole 6)]
theorem tree2159 : Closed state2159 := by
  apply closeTree state2159 [state2035, state2057, state2074, state2112, state2122, state2143, state2158] cert2159
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2035
    · exact tree2057
    · exact tree2074
    · exact tree2112
    · exact tree2122
    · exact tree2143
    · exact tree2158
  · decide
def state2225 := stateFrom [15, 9, 1, 0] 135282946 4760128
def cert2225 : SearchTree := .node [(16, .node [(23, .node [])]), (23, .node [])]
theorem tree2225 : Closed state2225 := by
  apply closeTree state2225 [] cert2225
  · simp
  · decide
def state2256 := stateFrom [18, 9, 1, 0] 135399682 787968
def cert2256 : SearchTree := .node [(10, .node []), (26, .node [])]
theorem tree2256 : Closed state2256 := by
  apply closeTree state2256 [] cert2256
  · simp
  · decide
def state2294 := stateFrom [21, 9, 1, 0] 135266562 2691712
def cert2294 : SearchTree := .node [(10, .node []), (13, .node [(17, .node [(4, .node []), (24, .node [])])]), (15, .node []), (17, .node []), (22, .node [])]
theorem tree2294 : Closed state2294 := by
  apply closeTree state2294 [] cert2294
  · simp
  · decide
def state2303 := stateFrom [22, 9, 1, 0] 137363842 4760128
def cert2303 : SearchTree := .node [(23, .node [])]
theorem tree2303 : Closed state2303 := by
  apply closeTree state2303 [] cert2303
  · simp
  · decide
def state2329 := stateFrom [23, 9, 1, 0] 139460930 8929824
def cert2329 : SearchTree := .node [(3, .node []), (15, .node [(16, .node [])]), (16, .node [])]
theorem tree2329 : Closed state2329 := by
  apply closeTree state2329 [] cert2329
  · simp
  · decide
def state2338 := stateFrom [24, 9, 1, 0] 143655202 17342992
def cert2338 : SearchTree := .node []
theorem tree2338 : Closed state2338 := by
  apply closeTree state2338 [] cert2338
  · simp
  · decide
def state2348 := stateFrom [25, 9, 1, 0] 152043794 34148872
def cert2348 : SearchTree := .node [(17, .node [])]
theorem tree2348 : Closed state2348 := by
  apply closeTree state2348 [] cert2348
  · simp
  · decide
def state2356 := stateFrom [26, 9, 1, 0] 168821002 67766788
def cert2356 : SearchTree := .node []
theorem tree2356 : Closed state2356 := by
  apply closeTree state2356 [] cert2356
  · simp
  · decide
end E34C.Sorted28

namespace E34C.Sorted28
set_option maxRecDepth 10000
def state2357 := stateFrom [9, 1, 0] 135266562 524800
def cert2357 : SearchTree := .node [(11, .node []), (12, .node []), (13, .node [(25, .node [])]), (14, .node [(22, .node [])]), (15, .hole 0), (16, .node [(17, .node [])]), (18, .hole 1), (21, .hole 2), (22, .hole 3), (23, .hole 4), (24, .hole 5), (25, .hole 6), (26, .hole 7)]
theorem tree2357 : Closed state2357 := by
  apply closeTree state2357 [state2225, state2256, state2294, state2303, state2329, state2338, state2348, state2356] cert2357
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2225
    · exact tree2256
    · exact tree2294
    · exact tree2303
    · exact tree2329
    · exact tree2338
    · exact tree2348
    · exact tree2356
  · decide
def state2415 := stateFrom [16, 10, 1, 0] 134783490 4527168
def cert2415 : SearchTree := .node []
theorem tree2415 : Closed state2415 := by
  apply closeTree state2415 [] cert2415
  · simp
  · decide
def state2425 := stateFrom [17, 10, 1, 0] 134812162 2493568
def cert2425 : SearchTree := .node []
theorem tree2425 : Closed state2425 := by
  apply closeTree state2425 [] cert2425
  · simp
  · decide
def state2438 := stateFrom [18, 10, 1, 0] 134875650 1312000
def cert2438 : SearchTree := .node []
theorem tree2438 : Closed state2438 := by
  apply closeTree state2438 [] cert2438
  · simp
  · decide
def state2475 := stateFrom [20, 10, 1, 0] 134742530 1312000
def cert2475 : SearchTree := .node [(6, .node []), (11, .node []), (15, .node []), (21, .node [])]
theorem tree2475 : Closed state2475 := by
  apply closeTree state2475 [] cert2475
  · simp
  · decide
def state2487 := stateFrom [21, 10, 1, 0] 135791362 2493568
def cert2487 : SearchTree := .node []
theorem tree2487 : Closed state2487 := by
  apply closeTree state2487 [] cert2487
  · simp
  · decide
def state2496 := stateFrom [22, 10, 1, 0] 136839810 4527168
def cert2496 : SearchTree := .node []
theorem tree2496 : Closed state2496 := by
  apply closeTree state2496 [] cert2496
  · simp
  · decide
def state2505 := stateFrom [23, 10, 1, 0] 138936898 8692768
def cert2505 : SearchTree := .node []
theorem tree2505 : Closed state2505 := by
  apply closeTree state2505 [] cert2505
  · simp
  · decide
def state2524 := stateFrom [24, 10, 1, 0] 143131170 17056784
def cert2524 : SearchTree := .node [(11, .node []), (15, .node []), (25, .node [])]
theorem tree2524 : Closed state2524 := by
  apply closeTree state2524 [] cert2524
  · simp
  · decide
def state2539 := stateFrom [25, 10, 1, 0] 151519762 33858568
def cert2539 : SearchTree := .node [(6, .node [])]
theorem tree2539 : Closed state2539 := by
  apply closeTree state2539 [] cert2539
  · simp
  · decide
def state2548 := stateFrom [26, 10, 1, 0] 168296970 67441668
def cert2548 : SearchTree := .node []
theorem tree2548 : Closed state2548 := by
  apply closeTree state2548 [] cert2548
  · simp
  · decide
def state2549 := stateFrom [10, 1, 0] 134742530 263168
def cert2549 : SearchTree := .node [(12, .node [(21, .node [])]), (13, .node []), (14, .node []), (15, .node [(6, .node []), (11, .node []), (24, .node [])]), (16, .hole 0), (17, .hole 1), (18, .hole 2), (20, .hole 3), (21, .hole 4), (22, .hole 5), (23, .hole 6), (24, .hole 7), (25, .hole 8), (26, .hole 9)]
theorem tree2549 : Closed state2549 := by
  apply closeTree state2549 [state2415, state2425, state2438, state2475, state2487, state2496, state2505, state2524, state2539, state2548] cert2549
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2415
    · exact tree2425
    · exact tree2438
    · exact tree2475
    · exact tree2487
    · exact tree2496
    · exact tree2505
    · exact tree2524
    · exact tree2539
    · exact tree2548
  · decide
def state2627 := stateFrom [19, 11, 1, 0] 134480898 1706752
def cert2627 : SearchTree := .node [(9, .node []), (12, .node []), (21, .node [])]
theorem tree2627 : Closed state2627 := by
  apply closeTree state2627 [] cert2627
  · simp
  · decide
def state2647 := stateFrom [22, 11, 1, 0] 136578178 4327488
def cert2647 : SearchTree := .node [(4, .node []), (12, .node [])]
theorem tree2647 : Closed state2647 := by
  apply closeTree state2647 [] cert2647
  · simp
  · decide
def state2672 := stateFrom [24, 11, 1, 0] 142869538 16951312
def cert2672 : SearchTree := .node []
theorem tree2672 : Closed state2672 := by
  apply closeTree state2672 [] cert2672
  · simp
  · decide
def state2687 := stateFrom [25, 11, 1, 0] 151258130 33703944
def cert2687 : SearchTree := .node [(15, .node [])]
theorem tree2687 : Closed state2687 := by
  apply closeTree state2687 [] cert2687
  · simp
  · decide
def state2697 := stateFrom [26, 11, 1, 0] 168035338 67282948
def cert2697 : SearchTree := .node []
theorem tree2697 : Closed state2697 := by
  apply closeTree state2697 [] cert2697
  · simp
  · decide
def state2698 := stateFrom [11, 1, 0] 134480898 133120
def cert2698 : SearchTree := .node [(13, .node []), (14, .node []), (15, .node [(25, .node [])]), (16, .node []), (17, .node []), (19, .hole 0), (22, .hole 1), (23, .node [(17, .node [])]), (24, .hole 2), (25, .hole 3), (26, .hole 4)]
theorem tree2698 : Closed state2698 := by
  apply closeTree state2698 [state2627, state2647, state2672, state2687, state2697] cert2698
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree2627
    · exact tree2647
    · exact tree2672
    · exact tree2687
    · exact tree2697
  · decide
def state2754 := stateFrom [18, 12, 1, 0] 134350850 4527168
def cert2754 : SearchTree := .node [(7, .node []), (13, .node []), (19, .node [])]
theorem tree2754 : Closed state2754 := by
  apply closeTree state2754 [] cert2754
  · simp
  · decide
def state2790 := stateFrom [20, 12, 1, 0] 134875650 1118464
def cert2790 : SearchTree := .node [(3, .node [(21, .node [])]), (21, .node [])]
theorem tree2790 : Closed state2790 := by
  apply closeTree state2790 [] cert2790
  · simp
  · decide
def state2803 := stateFrom [21, 12, 1, 0] 135399682 2691712
def cert2803 : SearchTree := .node [(13, .node [])]
theorem tree2803 : Closed state2803 := by
  apply closeTree state2803 [] cert2803
  · simp
  · decide
def state2813 := stateFrom [22, 12, 1, 0] 136448130 4527168
def cert2813 : SearchTree := .node [(23, .node [])]
theorem tree2813 : Closed state2813 := by
  apply closeTree state2813 [] cert2813
  · simp
  · decide
def state2836 := stateFrom [24, 12, 1, 0] 142739490 16846864
def cert2836 : SearchTree := .node [(7, .node []), (13, .node [])]
theorem tree2836 : Closed state2836 := by
  apply closeTree state2836 [] cert2836
  · simp
  · decide
def state2864 := stateFrom [26, 12, 1, 0] 167905290 67194884
def cert2864 : SearchTree := .node [(9, .node []), (15, .node []), (23, .node [])]
theorem tree2864 : Closed state2864 := by
  apply closeTree state2864 [] cert2864
  · simp
  · decide
def state2865 := stateFrom [12, 1, 0] 134350850 69632
def cert2865 : SearchTree := .node [(14, .node [(25, .node [])]), (15, .node [(13, .node []), (26, .node [])]), (16, .node []), (18, .hole 0), (19, .node []), (20, .hole 1), (21, .hole 2), (22, .hole 3), (24, .hole 4), (25, .node []), (26, .hole 5)]
theorem tree2865 : Closed state2865 := by
  apply closeTree state2865 [state2754, state2790, state2803, state2813, state2836, state2864] cert2865
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2754
    · exact tree2790
    · exact tree2803
    · exact tree2813
    · exact tree2836
    · exact tree2864
  · decide
def state2922 := stateFrom [17, 13, 1, 0] 134287362 16951312
def cert2922 : SearchTree := .node [(5, .node [(25, .node [(8, .node []), (20, .node [])])]), (14, .node []), (15, .node []), (18, .node []), (25, .node [])]
theorem tree2922 : Closed state2922 := by
  apply closeTree state2922 [] cert2922
  · simp
  · decide
def state2975 := stateFrom [23, 13, 1, 0] 138481730 8692768
def cert2975 : SearchTree := .node [(24, .node [])]
theorem tree2975 : Closed state2975 := by
  apply closeTree state2975 [] cert2975
  · simp
  · decide
def state2988 := stateFrom [24, 13, 1, 0] 142676002 16951312
def cert2988 : SearchTree := .node [(18, .node []), (25, .node [])]
theorem tree2988 : Closed state2988 := by
  apply closeTree state2988 [] cert2988
  · simp
  · decide
def state3007 := stateFrom [26, 13, 1, 0] 167841802 67149828
def cert3007 : SearchTree := .node [(10, .node []), (14, .node [])]
theorem tree3007 : Closed state3007 := by
  apply closeTree state3007 [] cert3007
  · simp
  · decide
def state3008 := stateFrom [13, 1, 0] 134287362 40960
def cert3008 : SearchTree := .node [(15, .node [(3, .node [])]), (17, .hole 0), (18, .node [(24, .node [])]), (19, .node []), (20, .node []), (22, .node []), (23, .hole 1), (24, .hole 2), (26, .hole 3)]
theorem tree3008 : Closed state3008 := by
  apply closeTree state3008 [state2922, state2975, state2988, state3007] cert3008
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree2922
    · exact tree2975
    · exact tree2988
    · exact tree3007
  · decide
def state3092 := stateFrom [21, 14, 1, 0] 135307522 2113664
def cert3092 : SearchTree := .node [(6, .node []), (22, .node [])]
theorem tree3092 : Closed state3092 := by
  apply closeTree state3092 [] cert3092
  · simp
  · decide
def state3105 := stateFrom [22, 14, 1, 0] 136355970 5259584
def cert3105 : SearchTree := .node []
theorem tree3105 : Closed state3105 := by
  apply closeTree state3105 [] cert3105
  · simp
  · decide
def state3119 := stateFrom [23, 14, 1, 0] 138453058 8929824
def cert3119 : SearchTree := .node [(8, .node [])]
theorem tree3119 : Closed state3119 := by
  apply closeTree state3119 [] cert3119
  · simp
  · decide
def state3130 := stateFrom [24, 14, 1, 0] 142647330 17056784
def cert3130 : SearchTree := .node [(19, .node [])]
theorem tree3130 : Closed state3130 := by
  apply closeTree state3130 [] cert3130
  · simp
  · decide
def state3140 := stateFrom [25, 14, 1, 0] 151035922 33703944
def cert3140 : SearchTree := .node []
theorem tree3140 : Closed state3140 := by
  apply closeTree state3140 [] cert3140
  · simp
  · decide
def state3155 := stateFrom [26, 14, 1, 0] 167813130 67194884
def cert3155 : SearchTree := .node [(11, .node [])]
theorem tree3155 : Closed state3155 := by
  apply closeTree state3155 [] cert3155
  · simp
  · decide
end E34C.Sorted28
