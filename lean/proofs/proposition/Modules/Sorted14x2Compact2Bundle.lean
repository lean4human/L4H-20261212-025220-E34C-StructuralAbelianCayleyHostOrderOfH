import Sorted14x2Compact0Bundle

namespace E34C.Sorted14x2
set_option maxRecDepth 10000
def state1698 := stateFrom [24, 3, 2, 0] 71303238 159383704
def cert1698 : SearchTree := .node [(25, .node [])]
theorem tree1698 : Closed state1698 := by
  apply closeTree state1698 [] cert1698
  · simp
  · decide
def state1713 := stateFrom [25, 3, 2, 0] 75497606 171966568
def cert1713 : SearchTree := .node [(24, .node []), (27, .node [])]
theorem tree1713 : Closed state1713 := by
  apply closeTree state1713 [] cert1713
  · simp
  · decide
def state1738 := stateFrom [27, 3, 2, 0] 100663334 150994968
def cert1738 : SearchTree := .node [(6, .node [])]
theorem tree1738 : Closed state1738 := by
  apply closeTree state1738 [] cert1738
  · simp
  · decide
def state1739 := stateFrom [3, 2, 0] 67108870 134217736
def cert1739 : SearchTree := .node [(4, .node [(5, .node [(18, .node []), (19, .node [])]), (6, .node []), (9, .node []), (18, .node []), (19, .node [])]), (6, .hole 0), (7, .hole 1), (8, .hole 2), (9, .hole 3), (10, .hole 4), (11, .hole 5), (12, .hole 6), (13, .hole 7), (14, .hole 8), (15, .hole 9), (16, .hole 10), (17, .hole 11), (18, .hole 12), (19, .hole 13), (20, .hole 14), (21, .hole 15), (22, .hole 16), (23, .hole 17), (24, .hole 18), (25, .hole 19), (27, .hole 20)]
theorem tree1739 : Closed state1739 := by
  apply closeTree state1739 [state1288, state1311, state1328, state1355, state1383, state1411, state1425, state1452, state1469, state1490, state1520, state1561, state1585, state1617, state1636, state1654, state1665, state1686, state1698, state1713, state1738] cert1739
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1288
    · exact tree1311
    · exact tree1328
    · exact tree1355
    · exact tree1383
    · exact tree1411
    · exact tree1425
    · exact tree1452
    · exact tree1469
    · exact tree1490
    · exact tree1520
    · exact tree1561
    · exact tree1585
    · exact tree1617
    · exact tree1636
    · exact tree1654
    · exact tree1665
    · exact tree1686
    · exact tree1698
    · exact tree1713
    · exact tree1738
  · decide
def state1820 := stateFrom [7, 4, 2, 0] 100663332 159383704
def cert1820 : SearchTree := .node [(1, .node []), (6, .node []), (9, .node []), (10, .node [])]
theorem tree1820 : Closed state1820 := by
  apply closeTree state1820 [] cert1820
  · simp
  · decide
def state1836 := stateFrom [8, 4, 2, 0] 71303236 17826064
def cert1836 : SearchTree := .node [(7, .node []), (10, .node []), (14, .node []), (20, .node [])]
theorem tree1836 : Closed state1836 := by
  apply closeTree state1836 [] cert1836
  · simp
  · decide
def state1859 := stateFrom [9, 4, 2, 0] 75497604 52429360
def cert1859 : SearchTree := .node [(6, .node []), (11, .node []), (27, .node [])]
theorem tree1859 : Closed state1859 := by
  apply closeTree state1859 [] cert1859
  · simp
  · decide
def state1869 := stateFrom [10, 4, 2, 0] 68157700 21234768
def cert1869 : SearchTree := .node [(12, .node []), (18, .node []), (24, .node [])]
theorem tree1869 : Closed state1869 := by
  apply closeTree state1869 [] cert1869
  · simp
  · decide
def state1898 := stateFrom [11, 4, 2, 0] 69206532 25692304
def cert1898 : SearchTree := .node [(6, .node []), (13, .node [(25, .node [(21, .node [(7, .node [])])])]), (18, .node []), (25, .node [])]
theorem tree1898 : Closed state1898 := by
  apply closeTree state1898 [] cert1898
  · simp
  · decide
def state1909 := stateFrom [12, 4, 2, 0] 67372036 17895696
def cert1909 : SearchTree := .node [(9, .node []), (14, .node []), (22, .node [])]
theorem tree1909 : Closed state1909 := by
  apply closeTree state1909 [] cert1909
  · simp
  · decide
def state1928 := stateFrom [13, 4, 2, 0] 67635204 19014160
def cert1928 : SearchTree := .node [(6, .node []), (15, .node []), (22, .node []), (23, .node [])]
theorem tree1928 : Closed state1928 := by
  apply closeTree state1928 [] cert1928
  · simp
  · decide
def state1975 := stateFrom [16, 4, 2, 0] 67125252 16846864
def cert1975 : SearchTree := .node [(5, .node [(18, .node [])]), (6, .node [(24, .node [])]), (10, .node []), (11, .node []), (18, .node []), (24, .node [])]
theorem tree1975 : Closed state1975 := by
  apply closeTree state1975 [] cert1975
  · simp
  · decide
def state1991 := stateFrom [18, 4, 2, 0] 67178500 17056784
def cert1991 : SearchTree := .node [(5, .node []), (6, .node []), (13, .node []), (20, .node [])]
theorem tree1991 : Closed state1991 := by
  apply closeTree state1991 [] cert1991
  · simp
  · decide
def state2006 := stateFrom [20, 4, 2, 0] 67372036 17895696
def cert2006 : SearchTree := .node [(6, .node []), (13, .node []), (14, .node []), (22, .node [])]
theorem tree2006 : Closed state2006 := by
  apply closeTree state2006 [] cert2006
  · simp
  · decide
def state2017 := stateFrom [22, 4, 2, 0] 68157700 21234768
def cert2017 : SearchTree := .node [(6, .node []), (24, .node [])]
theorem tree2017 : Closed state2017 := by
  apply closeTree state2017 [] cert2017
  · simp
  · decide
def state2033 := stateFrom [24, 4, 2, 0] 71303236 17826064
def cert2033 : SearchTree := .node [(1, .node []), (10, .node []), (14, .node []), (18, .node [])]
theorem tree2033 : Closed state2033 := by
  apply closeTree state2033 [] cert2033
  · simp
  · decide
def state2034 := stateFrom [4, 2, 0] 67108868 16777232
def cert2034 : SearchTree := .node [(5, .node [(6, .node []), (7, .node []), (18, .node []), (19, .node [])]), (7, .hole 0), (8, .hole 1), (9, .hole 2), (10, .hole 3), (11, .hole 4), (12, .hole 5), (13, .hole 6), (14, .node [(6, .node []), (20, .node [])]), (16, .hole 7), (18, .hole 8), (20, .hole 9), (22, .hole 10), (24, .hole 11)]
theorem tree2034 : Closed state2034 := by
  apply closeTree state2034 [state1820, state1836, state1859, state1869, state1898, state1909, state1928, state1975, state1991, state2006, state2017, state2033] cert2034
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1820
    · exact tree1836
    · exact tree1859
    · exact tree1869
    · exact tree1898
    · exact tree1909
    · exact tree1928
    · exact tree1975
    · exact tree1991
    · exact tree2006
    · exact tree2017
    · exact tree2033
  · decide
def state2107 := stateFrom [12, 5, 2, 0] 201589772 35721760
def cert2107 : SearchTree := .node []
theorem tree2107 : Closed state2107 := by
  apply closeTree state2107 [] cert2107
  · simp
  · decide
def state2119 := stateFrom [13, 5, 2, 0] 201852940 34742560
def cert2119 : SearchTree := .node []
theorem tree2119 : Closed state2119 := by
  apply closeTree state2119 [] cert2119
  · simp
  · decide
def state2131 := stateFrom [14, 5, 2, 0] 201396236 34097184
def cert2131 : SearchTree := .node [(17, .node [])]
theorem tree2131 : Closed state2131 := by
  apply closeTree state2131 [] cert2131
  · simp
  · decide
def state2145 := stateFrom [15, 5, 2, 0] 201465868 33850400
def cert2145 : SearchTree := .node [(16, .node [])]
theorem tree2145 : Closed state2145 := by
  apply closeTree state2145 [] cert2145
  · simp
  · decide
def state2162 := stateFrom [16, 5, 2, 0] 201342988 33763360
def cert2162 : SearchTree := .node [(18, .node [(19, .node [])]), (19, .node [])]
theorem tree2162 : Closed state2162 := by
  apply closeTree state2162 [] cert2162
  · simp
  · decide
def state2188 := stateFrom [17, 5, 2, 0] 201359372 33763360
def cert2188 : SearchTree := .node [(18, .node [(19, .node [])]), (19, .node [])]
theorem tree2188 : Closed state2188 := by
  apply closeTree state2188 [] cert2188
  · simp
  · decide
def state2214 := stateFrom [18, 5, 2, 0] 201396236 33850400
def cert2214 : SearchTree := .node [(6, .node []), (17, .node [(19, .node [])]), (19, .node [])]
theorem tree2214 : Closed state2214 := by
  apply closeTree state2214 [] cert2214
  · simp
  · decide
def state2241 := stateFrom [19, 5, 2, 0] 201465868 34097184
def cert2241 : SearchTree := .node [(6, .node []), (16, .node [(18, .node [])]), (18, .node [])]
theorem tree2241 : Closed state2241 := by
  apply closeTree state2241 [] cert2241
  · simp
  · decide
def state2250 := stateFrom [20, 5, 2, 0] 201589772 34742560
def cert2250 : SearchTree := .node []
theorem tree2250 : Closed state2250 := by
  apply closeTree state2250 [] cert2250
  · simp
  · decide
def state2261 := stateFrom [21, 5, 2, 0] 201852940 35721760
def cert2261 : SearchTree := .node []
theorem tree2261 : Closed state2261 := by
  apply closeTree state2261 [] cert2261
  · simp
  · decide
def state2272 := stateFrom [22, 5, 2, 0] 202375436 38275168
def cert2272 : SearchTree := .node []
theorem tree2272 : Closed state2272 := by
  apply closeTree state2272 [] cert2272
  · simp
  · decide
def state2283 := stateFrom [23, 5, 2, 0] 203424268 42206368
def cert2283 : SearchTree := .node []
theorem tree2283 : Closed state2283 := by
  apply closeTree state2283 [] cert2283
  · simp
  · decide
def state2294 := stateFrom [24, 5, 2, 0] 205520972 52429360
def cert2294 : SearchTree := .node []
theorem tree2294 : Closed state2294 := by
  apply closeTree state2294 [] cert2294
  · simp
  · decide
def state2307 := stateFrom [25, 5, 2, 0] 209715340 34603296
def cert2307 : SearchTree := .node []
theorem tree2307 : Closed state2307 := by
  apply closeTree state2307 [] cert2307
  · simp
  · decide
def state2308 := stateFrom [5, 2, 0] 201326604 33554464
def cert2308 : SearchTree := .node [(8, .node [(7, .node []), (11, .node [])]), (9, .node [(6, .node []), (10, .node [])]), (10, .node []), (11, .node []), (12, .hole 0), (13, .hole 1), (14, .hole 2), (15, .hole 3), (16, .hole 4), (17, .hole 5), (18, .hole 6), (19, .hole 7), (20, .hole 8), (21, .hole 9), (22, .hole 10), (23, .hole 11), (24, .hole 12), (25, .hole 13)]
theorem tree2308 : Closed state2308 := by
  apply closeTree state2308 [state2107, state2119, state2131, state2145, state2162, state2188, state2214, state2241, state2250, state2261, state2272, state2283, state2294, state2307] cert2308
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2107
    · exact tree2119
    · exact tree2131
    · exact tree2145
    · exact tree2162
    · exact tree2188
    · exact tree2214
    · exact tree2241
    · exact tree2250
    · exact tree2261
    · exact tree2272
    · exact tree2283
    · exact tree2294
    · exact tree2307
  · decide
def state2356 := stateFrom [11, 7, 6, 2, 0] 117440564 15207106
def cert2356 : SearchTree := .node []
theorem tree2356 : Closed state2356 := by
  apply closeTree state2356 [] cert2356
  · simp
  · decide
end E34C.Sorted14x2

namespace E34C.Sorted14x2
set_option maxRecDepth 10000
def state2365 := stateFrom [7, 6, 2, 0] 117440564 12583106
def cert2365 : SearchTree := .node [(3, .node []), (8, .node [(10, .node []), (11, .node [])]), (9, .node [(10, .node []), (11, .node [])]), (10, .node []), (11, .hole 0)]
theorem tree2365 : Closed state2365 := by
  apply closeTree state2365 [state2356] cert2365
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2356
  · decide
def state2415 := stateFrom [12, 6, 2, 0] 84149268 4264000
def cert2415 : SearchTree := .node [(8, .node []), (14, .node [(16, .node [])]), (16, .node [])]
theorem tree2415 : Closed state2415 := by
  apply closeTree state2415 [] cert2415
  · simp
  · decide
def state2440 := stateFrom [14, 6, 2, 0] 83955732 5259584
def cert2440 : SearchTree := .node [(10, .node [])]
theorem tree2440 : Closed state2440 := by
  apply closeTree state2440 [] cert2440
  · simp
  · decide
def state2447 := stateFrom [16, 6, 2, 0] 83902484 4527168
def cert2447 : SearchTree := .node [(20, .node [])]
theorem tree2447 : Closed state2447 := by
  apply closeTree state2447 [] cert2447
  · simp
  · decide
def state2456 := stateFrom [20, 6, 2, 0] 84149268 5259584
def cert2456 : SearchTree := .node [(8, .node []), (16, .node []), (22, .node [])]
theorem tree2456 : Closed state2456 := by
  apply closeTree state2456 [] cert2456
  · simp
  · decide
def state2463 := stateFrom [22, 6, 2, 0] 84934932 4264000
def cert2463 : SearchTree := .node [(14, .node [])]
theorem tree2463 : Closed state2463 := by
  apply closeTree state2463 [] cert2463
  · simp
  · decide
def state2464 := stateFrom [6, 2, 0] 83886100 4194368
def cert2464 : SearchTree := .node [(7, .hole 0), (9, .node [(8, .node []), (13, .node [])]), (11, .node [(15, .node [])]), (12, .hole 1), (13, .node [(17, .node [])]), (14, .hole 2), (16, .hole 3), (20, .hole 4), (22, .hole 5)]
theorem tree2464 : Closed state2464 := by
  apply closeTree state2464 [state2365, state2415, state2440, state2447, state2456, state2463] cert2464
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2365
    · exact tree2415
    · exact tree2440
    · exact tree2447
    · exact tree2456
    · exact tree2463
  · decide
def state2528 := stateFrom [14, 7, 2, 0] 100732964 10502784
def cert2528 : SearchTree := .node []
theorem tree2528 : Closed state2528 := by
  apply closeTree state2528 [] cert2528
  · simp
  · decide
def state2546 := stateFrom [15, 7, 2, 0] 100802596 9470336
def cert2546 : SearchTree := .node [(10, .node [])]
theorem tree2546 : Closed state2546 := by
  apply closeTree state2546 [] cert2546
  · simp
  · decide
def state2557 := stateFrom [16, 7, 2, 0] 100679716 8984704
def cert2557 : SearchTree := .node [(21, .node [])]
theorem tree2557 : Closed state2557 := by
  apply closeTree state2557 [] cert2557
  · simp
  · decide
def state2578 := stateFrom [17, 7, 2, 0] 100696100 8791168
def cert2578 : SearchTree := .node [(9, .node []), (20, .node [])]
theorem tree2578 : Closed state2578 := by
  apply closeTree state2578 [] cert2578
  · simp
  · decide
def state2587 := stateFrom [18, 7, 2, 0] 100732964 8791168
def cert2587 : SearchTree := .node []
theorem tree2587 : Closed state2587 := by
  apply closeTree state2587 [] cert2587
  · simp
  · decide
def state2598 := stateFrom [19, 7, 2, 0] 100802596 8984704
def cert2598 : SearchTree := .node []
theorem tree2598 : Closed state2598 := by
  apply closeTree state2598 [] cert2598
  · simp
  · decide
def state2616 := stateFrom [20, 7, 2, 0] 100926500 9470336
def cert2616 : SearchTree := .node [(9, .node []), (17, .node []), (22, .node [])]
theorem tree2616 : Closed state2616 := by
  apply closeTree state2616 [] cert2616
  · simp
  · decide
def state2635 := stateFrom [21, 7, 2, 0] 101189668 10502784
def cert2635 : SearchTree := .node [(16, .node []), (24, .node [])]
theorem tree2635 : Closed state2635 := by
  apply closeTree state2635 [] cert2635
  · simp
  · decide
def state2645 := stateFrom [22, 7, 2, 0] 101712164 12722368
def cert2645 : SearchTree := .node []
theorem tree2645 : Closed state2645 := by
  apply closeTree state2645 [] cert2645
  · simp
  · decide
def state2664 := stateFrom [23, 7, 2, 0] 102760996 8458368
def cert2664 : SearchTree := .node [(14, .node [])]
theorem tree2664 : Closed state2664 := by
  apply closeTree state2664 [] cert2664
  · simp
  · decide
def state2677 := stateFrom [24, 7, 2, 0] 104857700 25692304
def cert2677 : SearchTree := .node [(1, .node [])]
theorem tree2677 : Closed state2677 := by
  apply closeTree state2677 [] cert2677
  · simp
  · decide
def state2717 := stateFrom [27, 7, 2, 0] 100663332 143655304
def cert2717 : SearchTree := .node [(1, .node []), (3, .node []), (9, .node []), (17, .node [])]
theorem tree2717 : Closed state2717 := by
  apply closeTree state2717 [] cert2717
  · simp
  · decide
def state2718 := stateFrom [7, 2, 0] 100663332 8388736
def cert2718 : SearchTree := .node [(8, .node [(10, .node [])]), (11, .node [(14, .node [])]), (12, .node [(9, .node []), (17, .node [])]), (13, .node []), (14, .hole 0), (15, .hole 1), (16, .hole 2), (17, .hole 3), (18, .hole 4), (19, .hole 5), (20, .hole 6), (21, .hole 7), (22, .hole 8), (23, .hole 9), (24, .hole 10), (27, .hole 11)]
theorem tree2718 : Closed state2718 := by
  apply closeTree state2718 [state2528, state2546, state2557, state2578, state2587, state2598, state2616, state2635, state2645, state2664, state2677, state2717] cert2718
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2528
    · exact tree2546
    · exact tree2557
    · exact tree2578
    · exact tree2587
    · exact tree2598
    · exact tree2616
    · exact tree2635
    · exact tree2645
    · exact tree2664
    · exact tree2677
    · exact tree2717
  · decide
def state2784 := stateFrom [16, 8, 2, 0] 71319620 1118464
def cert2784 : SearchTree := .node [(10, .node [(12, .node [])]), (12, .node [])]
theorem tree2784 : Closed state2784 := by
  apply closeTree state2784 [] cert2784
  · simp
  · decide
def state2798 := stateFrom [20, 8, 2, 0] 71566404 1118464
def cert2798 : SearchTree := .node [(14, .node [])]
theorem tree2798 : Closed state2798 := by
  apply closeTree state2798 [] cert2798
  · simp
  · decide
def state2811 := stateFrom [24, 8, 2, 0] 71303236 17895696
def cert2811 : SearchTree := .node [(3, .node []), (10, .node []), (14, .node [])]
theorem tree2811 : Closed state2811 := by
  apply closeTree state2811 [] cert2811
  · simp
  · decide
def state2812 := stateFrom [8, 2, 0] 71303236 1048832
def cert2812 : SearchTree := .node [(9, .node [(3, .node [])]), (11, .node []), (12, .node [(14, .node [])]), (13, .node []), (16, .hole 0), (18, .node [(20, .node [])]), (20, .hole 1), (24, .hole 2)]
theorem tree2812 : Closed state2812 := by
  apply closeTree state2812 [state2784, state2798, state2811] cert2812
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree2784
    · exact tree2798
    · exact tree2811
  · decide
def state2882 := stateFrom [16, 9, 2, 0] 75513988 2167296
def cert2882 : SearchTree := .node [(11, .node []), (18, .node [])]
theorem tree2882 : Closed state2882 := by
  apply closeTree state2882 [] cert2882
  · simp
  · decide
def state2898 := stateFrom [17, 9, 2, 0] 75530372 3285760
def cert2898 : SearchTree := .node [(12, .node []), (22, .node []), (27, .node [])]
theorem tree2898 : Closed state2898 := by
  apply closeTree state2898 [] cert2898
  · simp
  · decide
def state2919 := stateFrom [19, 9, 2, 0] 75636868 2887168
def cert2919 : SearchTree := .node []
theorem tree2919 : Closed state2919 := by
  apply closeTree state2919 [] cert2919
  · simp
  · decide
def state2929 := stateFrom [20, 9, 2, 0] 75760772 3285760
def cert2929 : SearchTree := .node [(27, .node [])]
theorem tree2929 : Closed state2929 := by
  apply closeTree state2929 [] cert2929
  · simp
  · decide
def state2949 := stateFrom [21, 9, 2, 0] 76023940 2167296
def cert2949 : SearchTree := .node [(14, .node [])]
theorem tree2949 : Closed state2949 := by
  apply closeTree state2949 [] cert2949
  · simp
  · decide
def state2963 := stateFrom [22, 9, 2, 0] 76546436 6324800
def cert2963 : SearchTree := .node [(17, .node [])]
theorem tree2963 : Closed state2963 := by
  apply closeTree state2963 [] cert2963
  · simp
  · decide
def state2977 := stateFrom [24, 9, 2, 0] 79691972 19014160
def cert2977 : SearchTree := .node [(3, .node [])]
theorem tree2977 : Closed state2977 := by
  apply closeTree state2977 [] cert2977
  · simp
  · decide
def state3004 := stateFrom [25, 9, 2, 0] 75497604 35721760
def cert3004 : SearchTree := .node [(11, .node []), (14, .node []), (18, .node []), (27, .node [])]
theorem tree3004 : Closed state3004 := by
  apply closeTree state3004 [] cert3004
  · simp
  · decide
def state3018 := stateFrom [27, 9, 2, 0] 109052068 136578568
def cert3018 : SearchTree := .node [(12, .node []), (22, .node [])]
theorem tree3018 : Closed state3018 := by
  apply closeTree state3018 [] cert3018
  · simp
  · decide
def state3019 := stateFrom [9, 2, 0] 75497604 2097664
def cert3019 : SearchTree := .node [(10, .node []), (12, .node [(14, .node []), (27, .node [])]), (13, .node [(18, .node [])]), (15, .node []), (16, .hole 0), (17, .hole 1), (18, .node []), (19, .hole 2), (20, .hole 3), (21, .hole 4), (22, .hole 5), (24, .hole 6), (25, .hole 7), (27, .hole 8)]
theorem tree3019 : Closed state3019 := by
  apply closeTree state3019 [state2882, state2898, state2919, state2929, state2949, state2963, state2977, state3004, state3018] cert3019
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2882
    · exact tree2898
    · exact tree2919
    · exact tree2929
    · exact tree2949
    · exact tree2963
    · exact tree2977
    · exact tree3004
    · exact tree3018
  · decide
def state3071 := stateFrom [16, 10, 2, 0] 68174084 4527168
def cert3071 : SearchTree := .node [(12, .node []), (18, .node []), (24, .node [])]
theorem tree3071 : Closed state3071 := by
  apply closeTree state3071 [] cert3071
  · simp
  · decide
end E34C.Sorted14x2
