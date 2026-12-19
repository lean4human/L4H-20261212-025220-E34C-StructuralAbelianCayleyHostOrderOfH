import Sorted35Compact2Bundle

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state1966 := stateFrom [13, 2, 1, 0] 17188261890 8610916356
def cert1966 : SearchTree := .node [(3, .node []), (5, .node []), (6, .node []), (8, .hole 0), (10, .node []), (14, .hole 1), (16, .node []), (17, .node []), (18, .node []), (20, .node []), (21, .hole 2), (22, .hole 3), (25, .hole 4), (27, .hole 5), (29, .hole 6), (30, .hole 7), (31, .hole 8)]
theorem tree1966 : Closed state1966 := by
  apply closeTree state1966 [state1820, state1871, state1895, state1901, state1954, state1958, state1961, state1962, state1963] cert1966
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1820
    · exact tree1871
    · exact tree1895
    · exact tree1901
    · exact tree1954
    · exact tree1958
    · exact tree1961
    · exact tree1962
    · exact tree1963
  · decide
def state2001 := stateFrom [22, 27, 3, 14, 2, 1, 0] 17234406402 14172148524
def cert2001 : SearchTree := .node [(9, .node [(21, .node [])]), (21, .node [(33, .node [])]), (32, .node []), (33, .node [])]
theorem tree2001 : Closed state2001 := by
  apply closeTree state2001 [] cert2001
  · simp
  · decide
def state2017 := stateFrom [34, 27, 3, 14, 2, 1, 0] 17234406402 15513736092
def cert2017 : SearchTree := .node [(9, .node [(21, .node [])]), (21, .node [(33, .node [])]), (33, .node [])]
theorem tree2017 : Closed state2017 := by
  apply closeTree state2017 [] cert2017
  · simp
  · decide
def state2018 := stateFrom [27, 3, 14, 2, 1, 0] 17234406402 13096735500
def cert2018 : SearchTree := .node [(10, .node [(9, .node [(21, .node [])]), (20, .node []), (21, .node [])]), (22, .hole 0), (34, .hole 1)]
theorem tree2018 : Closed state2018 := by
  apply closeTree state2018 [state2001, state2017] cert2018
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree2001
    · exact tree2017
  · decide
def state2024 := stateFrom [3, 14, 2, 1, 0] 17200850946 12895408140
def cert2024 : SearchTree := .node [(27, .hole 0)]
theorem tree2024 : Closed state2024 := by
  apply closeTree state2024 [state2018] cert2024
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2018
  · decide
def state2079 := stateFrom [11, 14, 2, 1, 0] 21546148362 8650775556
def cert2079 : SearchTree := .node []
theorem tree2079 : Closed state2079 := by
  apply closeTree state2079 [] cert2079
  · simp
  · decide
def state2125 := stateFrom [32, 15, 14, 2, 1, 0] 18258206754 15043973148
def cert2125 : SearchTree := .node [(5, .node [(4, .node [])]), (17, .node []), (22, .node [(4, .node []), (21, .node [])])]
theorem tree2125 : Closed state2125 := by
  apply closeTree state2125 [] cert2125
  · simp
  · decide
def state2127 := stateFrom [15, 14, 2, 1, 0] 17184071682 8601522180
def cert2127 : SearchTree := .node [(24, .node [(9, .node [(18, .node [])]), (22, .node [(21, .node []), (31, .node []), (32, .node [])])]), (32, .hole 0)]
theorem tree2127 : Closed state2127 := by
  apply closeTree state2127 [state2125] cert2127
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2125
  · decide
def state2130 := stateFrom [17, 14, 2, 1, 0] 21480120330 8601423876
def cert2130 : SearchTree := .node []
theorem tree2130 : Closed state2130 := by
  apply closeTree state2130 [] cert2130
  · simp
  · decide
def state2135 := stateFrom [18, 14, 2, 1, 0] 19332145170 8600834052
def cert2135 : SearchTree := .node []
theorem tree2135 : Closed state2135 := by
  apply closeTree state2135 [] cert2135
  · simp
  · decide
def state2139 := stateFrom [20, 14, 2, 1, 0] 17721335874 8602112004
def cert2139 : SearchTree := .node []
theorem tree2139 : Closed state2139 := by
  apply closeTree state2139 [] cert2139
  · simp
  · decide
def state2145 := stateFrom [21, 14, 2, 1, 0] 17453097090 8601522180
def cert2145 : SearchTree := .node []
theorem tree2145 : Closed state2145 := by
  apply closeTree state2145 [] cert2145
  · simp
  · decide
def state2170 := stateFrom [24, 14, 2, 1, 0] 17217627138 8617220100
def cert2170 : SearchTree := .node [(27, .node [(10, .node [(7, .node []), (20, .node [])]), (22, .node [(9, .node [])])])]
theorem tree2170 : Closed state2170 := by
  apply closeTree state2170 [] cert2170
  · simp
  · decide
def state2174 := stateFrom [27, 14, 2, 1, 0] 17217627138 8801768196
def cert2174 : SearchTree := .node []
theorem tree2174 : Closed state2174 := by
  apply closeTree state2174 [] cert2174
  · simp
  · decide
def state2176 := stateFrom [29, 14, 2, 1, 0] 17319371010 9405747396
def cert2176 : SearchTree := .node []
theorem tree2176 : Closed state2176 := by
  apply closeTree state2176 [] cert2176
  · simp
  · decide
def state2177 := stateFrom [30, 14, 2, 1, 0] 17453097090 10211053668
def cert2177 : SearchTree := .node []
theorem tree2177 : Closed state2177 := by
  apply closeTree state2177 [] cert2177
  · simp
  · decide
def state2178 := stateFrom [31, 14, 2, 1, 0] 17721335874 11821666356
def cert2178 : SearchTree := .node []
theorem tree2178 : Closed state2178 := by
  apply closeTree state2178 [] cert2178
  · simp
  · decide
def state2179 := stateFrom [32, 14, 2, 1, 0] 18258206754 15042891804
def cert2179 : SearchTree := .node []
theorem tree2179 : Closed state2179 := by
  apply closeTree state2179 [] cert2179
  · simp
  · decide
def state2181 := stateFrom [14, 2, 1, 0] 17184071682 8600440836
def cert2181 : SearchTree := .node [(3, .hole 0), (5, .node []), (6, .node [(10, .node [(31, .node [(30, .node [])])])]), (8, .node []), (9, .node []), (10, .node []), (11, .hole 1), (15, .hole 2), (17, .hole 3), (18, .hole 4), (20, .hole 5), (21, .hole 6), (24, .hole 7), (27, .hole 8), (29, .hole 9), (30, .hole 10), (31, .hole 11), (32, .hole 12)]
theorem tree2181 : Closed state2181 := by
  apply closeTree state2181 [state2024, state2079, state2127, state2130, state2135, state2139, state2145, state2170, state2174, state2176, state2177, state2178, state2179] cert2181
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2024
    · exact tree2079
    · exact tree2127
    · exact tree2130
    · exact tree2135
    · exact tree2139
    · exact tree2145
    · exact tree2170
    · exact tree2174
    · exact tree2176
    · exact tree2177
    · exact tree2178
    · exact tree2179
  · decide
def state2208 := stateFrom [21, 26, 3, 15, 2, 1, 0] 17207154690 14602446444
def cert2208 : SearchTree := .node [(9, .node []), (10, .node []), (32, .node []), (33, .node [])]
theorem tree2208 : Closed state2208 := by
  apply closeTree state2208 [] cert2208
  · simp
  · decide
def state2220 := stateFrom [26, 3, 15, 2, 1, 0] 17207154690 12990850572
def cert2220 : SearchTree := .node [(11, .node [(10, .node [(32, .node [])]), (32, .node [])]), (21, .hole 0), (34, .node [(10, .node []), (33, .node [])])]
theorem tree2220 : Closed state2220 := by
  apply closeTree state2220 [state2208] cert2220
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2208
  · decide
def state2234 := stateFrom [3, 15, 2, 1, 0] 17190375426 12890185740
def cert2234 : SearchTree := .node [(26, .hole 0), (27, .node [(34, .node [])])]
theorem tree2234 : Closed state2234 := by
  apply closeTree state2234 [state2220] cert2234
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2220
  · decide
def state2276 := stateFrom [6, 16, 9, 15, 2, 1, 0] 17987289282 16346883900
def cert2276 : SearchTree := .node [(5, .node [(13, .node []), (20, .node [])]), (12, .node [(20, .node [])]), (13, .node []), (20, .node []), (27, .node [])]
theorem tree2276 : Closed state2276 := by
  apply closeTree state2276 [] cert2276
  · simp
  · decide
def state2297 := stateFrom [16, 9, 15, 2, 1, 0] 17987289282 8797135620
def cert2297 : SearchTree := .node [(6, .hole 0), (28, .node [(27, .node [])]), (34, .node [(13, .node []), (20, .node []), (27, .node [])])]
theorem tree2297 : Closed state2297 := by
  apply closeTree state2297 [state2276] cert2297
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2276
  · decide
def state2303 := stateFrom [9, 15, 2, 1, 0] 17987289282 8796545796
def cert2303 : SearchTree := .node [(16, .hole 0)]
theorem tree2303 : Closed state2303 := by
  apply closeTree state2303 [state2297] cert2303
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2297
  · decide
def state2352 := stateFrom [27, 23, 16, 15, 2, 1, 0] 17584636290 10869128724
def cert2352 : SearchTree := .node [(6, .node []), (13, .node []), (20, .node [])]
theorem tree2352 : Closed state2352 := by
  apply closeTree state2352 [] cert2352
  · simp
  · decide
def state2366 := stateFrom [34, 23, 16, 15, 2, 1, 0] 17584636290 12916340748
def cert2366 : SearchTree := .node [(6, .node []), (13, .node []), (20, .node [])]
theorem tree2366 : Closed state2366 := by
  apply closeTree state2366 [] cert2366
  · simp
  · decide
def state2367 := stateFrom [23, 16, 15, 2, 1, 0] 17584636290 8604200964
def cert2367 : SearchTree := .node [(6, .node [(13, .node []), (20, .node [])]), (21, .node [(13, .node []), (20, .node [])]), (27, .hole 0), (34, .hole 1)]
theorem tree2367 : Closed state2367 := by
  apply closeTree state2367 [state2352, state2366] cert2367
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree2352
    · exact tree2366
  · decide
def state2405 := stateFrom [31, 33, 16, 15, 2, 1, 0] 19329859602 14501388396
def cert2405 : SearchTree := .node [(10, .node [(13, .node [])]), (13, .node []), (27, .node [])]
theorem tree2405 : Closed state2405 := by
  apply closeTree state2405 [] cert2405
  · simp
  · decide
end E34C.Sorted35

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state2406 := stateFrom [33, 16, 15, 2, 1, 0] 19329859602 12890775564
def cert2406 : SearchTree := .node [(4, .node [(8, .node []), (25, .node [])]), (21, .node [(7, .node []), (25, .node [])]), (31, .hole 0)]
theorem tree2406 : Closed state2406 := by
  apply closeTree state2406 [state2405] cert2406
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2405
  · decide
def state2407 := stateFrom [16, 15, 2, 1, 0] 17181982722 8595808260
def cert2407 : SearchTree := .node [(23, .hole 0), (27, .node [(34, .node [])]), (33, .hole 1)]
theorem tree2407 : Closed state2407 := by
  apply closeTree state2407 [state2367, state2406] cert2407
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree2367
    · exact tree2406
  · decide
def state2429 := stateFrom [27, 15, 2, 1, 0] 17223930882 8796545796
def cert2429 : SearchTree := .node []
theorem tree2429 : Closed state2429 := by
  apply closeTree state2429 [] cert2429
  · simp
  · decide
def state2431 := stateFrom [29, 15, 2, 1, 0] 17316200706 9400524996
def cert2431 : SearchTree := .node []
theorem tree2431 : Closed state2431 := by
  apply closeTree state2431 [] cert2431
  · simp
  · decide
def state2432 := stateFrom [31, 15, 2, 1, 0] 17719443522 11816443956
def cert2432 : SearchTree := .node []
theorem tree2432 : Closed state2432 := by
  apply closeTree state2432 [] cert2432
  · simp
  · decide
def state2433 := stateFrom [32, 15, 2, 1, 0] 18256117794 15037669404
def cert2433 : SearchTree := .node []
theorem tree2433 : Closed state2433 := by
  apply closeTree state2433 [] cert2433
  · simp
  · decide
def state2434 := stateFrom [33, 15, 2, 1, 0] 19329859602 12890185740
def cert2434 : SearchTree := .node []
theorem tree2434 : Closed state2434 := by
  apply closeTree state2434 [] cert2434
  · simp
  · decide
def state2435 := stateFrom [15, 2, 1, 0] 17181982722 8595218436
def cert2435 : SearchTree := .node [(3, .hole 0), (5, .node []), (7, .node []), (9, .hole 1), (10, .node []), (12, .node []), (16, .hole 2), (18, .node []), (20, .node []), (23, .node []), (26, .node []), (27, .hole 3), (29, .hole 4), (31, .hole 5), (32, .hole 6), (33, .hole 7)]
theorem tree2435 : Closed state2435 := by
  apply closeTree state2435 [state2234, state2303, state2407, state2429, state2431, state2432, state2433, state2434] cert2435
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2234
    · exact tree2303
    · exact tree2407
    · exact tree2429
    · exact tree2431
    · exact tree2432
    · exact tree2433
    · exact tree2434
  · decide
def state2496 := stateFrom [13, 16, 2, 1, 0] 21492697098 8605233156
def cert2496 : SearchTree := .node []
theorem tree2496 : Closed state2496 := by
  apply closeTree state2496 [] cert2496
  · simp
  · decide
def state2546 := stateFrom [27, 17, 16, 2, 1, 0] 17231285250 8794358532
def cert2546 : SearchTree := .node [(10, .node [(30, .node [])]), (20, .node [(30, .node [])]), (30, .node [])]
theorem tree2546 : Closed state2546 := by
  apply closeTree state2546 [] cert2546
  · simp
  · decide
def state2549 := stateFrom [17, 16, 2, 1, 0] 17180950530 8593031172
def cert2549 : SearchTree := .node [(22, .node [(5, .node [(25, .node [])]), (29, .node [(9, .node []), (14, .node [])])]), (27, .hole 0)]
theorem tree2549 : Closed state2549 := by
  apply closeTree state2549 [state2546] cert2549
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2546
  · decide
def state2555 := stateFrom [22, 16, 2, 1, 0] 17717821506 8596840452
def cert2555 : SearchTree := .node []
theorem tree2555 : Closed state2555 := by
  apply closeTree state2555 [] cert2555
  · simp
  · decide
def state2559 := stateFrom [24, 16, 2, 1, 0] 17319371010 8617809924
def cert2559 : SearchTree := .node []
theorem tree2559 : Closed state2559 := by
  apply closeTree state2559 [] cert2559
  · simp
  · decide
def state2564 := stateFrom [25, 16, 2, 1, 0] 17256452610 8642972676
def cert2564 : SearchTree := .node []
theorem tree2564 : Closed state2564 := by
  apply closeTree state2564 [] cert2564
  · simp
  · decide
def state2566 := stateFrom [27, 16, 2, 1, 0] 17231285250 8793965316
def cert2566 : SearchTree := .node []
theorem tree2566 : Closed state2566 := by
  apply closeTree state2566 [] cert2566
  · simp
  · decide
def state2569 := stateFrom [29, 16, 2, 1, 0] 17319371010 9397944516
def cert2569 : SearchTree := .node []
theorem tree2569 : Closed state2569 := by
  apply closeTree state2569 [] cert2569
  · simp
  · decide
def state2570 := stateFrom [31, 16, 2, 1, 0] 17717821506 11813863476
def cert2570 : SearchTree := .node []
theorem tree2570 : Closed state2570 := by
  apply closeTree state2570 [] cert2570
  · simp
  · decide
def state2571 := stateFrom [33, 16, 2, 1, 0] 19328827410 12887605260
def cert2571 : SearchTree := .node []
theorem tree2571 : Closed state2571 := by
  apply closeTree state2571 [] cert2571
  · simp
  · decide
def state2572 := stateFrom [16, 2, 1, 0] 17180950530 8592637956
def cert2572 : SearchTree := .node [(3, .node []), (5, .node []), (6, .node []), (7, .node []), (9, .node []), (10, .node []), (11, .node []), (12, .node []), (13, .hole 0), (17, .hole 1), (22, .hole 2), (24, .hole 3), (25, .hole 4), (27, .hole 5), (29, .hole 6), (31, .hole 7), (33, .hole 8)]
theorem tree2572 : Closed state2572 := by
  apply closeTree state2572 [state2496, state2549, state2555, state2559, state2564, state2566, state2569, state2570, state2571] cert2572
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2496
    · exact tree2549
    · exact tree2555
    · exact tree2559
    · exact tree2564
    · exact tree2566
    · exact tree2569
    · exact tree2570
    · exact tree2571
  · decide
def state2644 := stateFrom [10, 17, 2, 1, 0] 17583112578 8692073988
def cert2644 : SearchTree := .node [(18, .node [(7, .node [(6, .node []), (14, .node []), (15, .node []), (23, .node [])]), (27, .node [])])]
theorem tree2644 : Closed state2644 := by
  apply closeTree state2644 [] cert2644
  · simp
  · decide
def state2691 := stateFrom [18, 17, 2, 1, 0] 17180459010 8591409156
def cert2691 : SearchTree := .node [(21, .node [(31, .node [(12, .node []), (28, .node []), (30, .node [])])])]
theorem tree2691 : Closed state2691 := by
  apply closeTree state2691 [] cert2691
  · simp
  · decide
def state2719 := stateFrom [21, 17, 2, 1, 0] 19327942674 8593522692
def cert2719 : SearchTree := .node [(33, .node [(4, .node [(8, .node [])]), (19, .node [(15, .node [])])])]
theorem tree2719 : Closed state2719 := by
  apply closeTree state2719 [] cert2719
  · simp
  · decide
def state2724 := stateFrom [23, 17, 2, 1, 0] 17719443522 8604004356
def cert2724 : SearchTree := .node []
theorem tree2724 : Closed state2724 := by
  apply closeTree state2724 [] cert2724
  · simp
  · decide
def state2729 := stateFrom [25, 17, 2, 1, 0] 17323069698 8641743876
def cert2729 : SearchTree := .node []
theorem tree2729 : Closed state2729 := by
  apply closeTree state2729 [] cert2729
  · simp
  · decide
def state2732 := stateFrom [27, 17, 2, 1, 0] 17214014466 8792736516
def cert2732 : SearchTree := .node []
theorem tree2732 : Closed state2732 := by
  apply closeTree state2732 [] cert2732
  · simp
  · decide
def state2735 := stateFrom [28, 17, 2, 1, 0] 17264347650 8994062724
def cert2735 : SearchTree := .node []
theorem tree2735 : Closed state2735 := by
  apply closeTree state2735 [] cert2735
  · simp
  · decide
def state2737 := stateFrom [29, 17, 2, 1, 0] 17323069698 9396715716
def cert2737 : SearchTree := .node []
theorem tree2737 : Closed state2737 := by
  apply closeTree state2737 [] cert2737
  · simp
  · decide
def state2739 := stateFrom [31, 17, 2, 1, 0] 17719443522 11812634676
def cert2739 : SearchTree := .node []
theorem tree2739 : Closed state2739 := by
  apply closeTree state2739 [] cert2739
  · simp
  · decide
def state2740 := stateFrom [33, 17, 2, 1, 0] 19327942674 12886376460
def cert2740 : SearchTree := .node []
theorem tree2740 : Closed state2740 := by
  apply closeTree state2740 [] cert2740
  · simp
  · decide
def state2741 := stateFrom [17, 2, 1, 0] 17180459010 8591409156
def cert2741 : SearchTree := .node [(3, .node []), (5, .node []), (7, .node []), (8, .node []), (10, .hole 0), (11, .node []), (12, .node []), (13, .node []), (14, .node []), (18, .hole 1), (21, .hole 2), (23, .hole 3), (25, .hole 4), (27, .hole 5), (28, .hole 6), (29, .hole 7), (31, .hole 8), (33, .hole 9)]
theorem tree2741 : Closed state2741 := by
  apply closeTree state2741 [state2644, state2691, state2719, state2724, state2729, state2732, state2735, state2737, state2739, state2740] cert2741
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2644
    · exact tree2691
    · exact tree2719
    · exact tree2724
    · exact tree2729
    · exact tree2732
    · exact tree2735
    · exact tree2737
    · exact tree2739
    · exact tree2740
  · decide
def state2800 := stateFrom [21, 20, 2, 1, 0] 17180459010 8593522692
def cert2800 : SearchTree := .node [(29, .node [(8, .node []), (26, .node [(25, .node [])]), (34, .node [])])]
theorem tree2800 : Closed state2800 := by
  apply closeTree state2800 [] cert2800
  · simp
  · decide
def state2819 := stateFrom [20, 2, 1, 0] 17180459010 8591409156
def cert2819 : SearchTree := .node [(6, .node []), (11, .node []), (12, .node [(21, .node [])]), (21, .hole 0), (23, .node []), (27, .node []), (29, .node []), (33, .node [])]
theorem tree2819 : Closed state2819 := by
  apply closeTree state2819 [state2800] cert2819
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2800
  · decide
def state2898 := stateFrom [12, 21, 2, 1, 0] 17281615362 8617809924
def cert2898 : SearchTree := .node [(22, .node [(5, .node []), (15, .node [(5, .node []), (14, .node [])]), (25, .node [(5, .node [])])])]
theorem tree2898 : Closed state2898 := by
  apply closeTree state2898 [] cert2898
  · simp
  · decide
def state2931 := stateFrom [17, 21, 2, 1, 0] 19328434194 8593031172
def cert2931 : SearchTree := .node [(22, .node [(30, .node [(10, .node [])]), (34, .node [(19, .node [])])])]
theorem tree2931 : Closed state2931 := by
  apply closeTree state2931 [] cert2931
  · simp
  · decide
def state2946 := stateFrom [25, 21, 2, 1, 0] 19336826898 8642972676
def cert2946 : SearchTree := .node []
theorem tree2946 : Closed state2946 := by
  apply closeTree state2946 [] cert2946
  · simp
  · decide
def state2950 := stateFrom [26, 21, 2, 1, 0] 18271471650 8693302788
def cert2950 : SearchTree := .node []
theorem tree2950 : Closed state2950 := by
  apply closeTree state2950 [] cert2950
  · simp
  · decide
def state2953 := stateFrom [27, 21, 2, 1, 0] 17751376962 8793965316
def cert2953 : SearchTree := .node []
theorem tree2953 : Closed state2953 := by
  apply closeTree state2953 [] cert2953
  · simp
  · decide
def state2955 := stateFrom [29, 21, 2, 1, 0] 17315168514 9397944516
def cert2955 : SearchTree := .node []
theorem tree2955 : Closed state2955 := by
  apply closeTree state2955 [] cert2955
  · simp
  · decide
def state2956 := stateFrom [30, 21, 2, 1, 0] 17516495490 10203250788
def cert2956 : SearchTree := .node []
theorem tree2956 : Closed state2956 := by
  apply closeTree state2956 [] cert2956
  · simp
  · decide
def state2957 := stateFrom [31, 21, 2, 1, 0] 17751376962 11813863476
def cert2957 : SearchTree := .node []
theorem tree2957 : Closed state2957 := by
  apply closeTree state2957 [] cert2957
  · simp
  · decide
def state2958 := stateFrom [32, 21, 2, 1, 0] 18271471650 15035088924
def cert2958 : SearchTree := .node []
theorem tree2958 : Closed state2958 := by
  apply closeTree state2958 [] cert2958
  · simp
  · decide
def state2959 := stateFrom [33, 21, 2, 1, 0] 19336826898 12887605260
def cert2959 : SearchTree := .node []
theorem tree2959 : Closed state2959 := by
  apply closeTree state2959 [] cert2959
  · simp
  · decide
end E34C.Sorted35
