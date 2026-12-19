import Sorted34Compact2Bundle

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state2062 := stateFrom [13, 18, 2, 1, 0] 9135327266 4301598724
def cert2062 : SearchTree := .node [(19, .node [(11, .node [(22, .node [])]), (28, .node [(22, .node [])])])]
theorem tree2062 : Closed state2062 := by
  apply closeTree state2062 [] cert2062
  · simp
  · decide
def state2067 := stateFrom [14, 18, 2, 1, 0] 9668005906 4298465284
def cert2067 : SearchTree := .node []
theorem tree2067 : Closed state2067 := by
  apply closeTree state2067 [] cert2067
  · simp
  · decide
def state2082 := stateFrom [15, 18, 2, 1, 0] 10739654666 4296916996
def cert2082 : SearchTree := .node [(19, .node [])]
theorem tree2082 : Closed state2082 := by
  apply closeTree state2082 [] cert2082
  · simp
  · decide
def state2144 := stateFrom [33, 28, 19, 18, 2, 1, 0] 8707507970 7383924972
def cert2144 : SearchTree := .node [(7, .node []), (16, .node [(32, .node [])]), (32, .node [])]
theorem tree2144 : Closed state2144 := by
  apply closeTree state2144 [] cert2144
  · simp
  · decide
def state2145 := stateFrom [28, 19, 18, 2, 1, 0] 8707507970 4698505412
def cert2145 : SearchTree := .node [(24, .node [(7, .node []), (15, .node []), (16, .node [])]), (33, .hole 0)]
theorem tree2145 : Closed state2145 := by
  apply closeTree state2145 [state2144] cert2145
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2144
  · decide
def state2160 := stateFrom [30, 19, 18, 2, 1, 0] 8871090242 5906464820
def cert2160 : SearchTree := .node [(11, .node [(5, .node [])]), (28, .node [(5, .node [])])]
theorem tree2160 : Closed state2160 := by
  apply closeTree state2160 [] cert2160
  · simp
  · decide
def state2172 := stateFrom [19, 18, 2, 1, 0] 8590065666 4295852036
def cert2172 : SearchTree := .node [(22, .node []), (24, .node [(5, .node [(11, .node [])]), (22, .node []), (28, .node [(11, .node [])])]), (28, .hole 0), (30, .hole 1), (32, .node [])]
theorem tree2172 : Closed state2172 := by
  apply closeTree state2172 [state2145, state2160] cert2172
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree2145
    · exact tree2160
  · decide
def state2178 := stateFrom [21, 18, 2, 1, 0] 10738106378 4298465284
def cert2178 : SearchTree := .node []
theorem tree2178 : Closed state2178 := by
  apply closeTree state2178 [] cert2178
  · simp
  · decide
def state2183 := stateFrom [22, 18, 2, 1, 0] 9664872466 4301598724
def cert2183 : SearchTree := .node []
theorem tree2183 : Closed state2183 := by
  apply closeTree state2183 [] cert2183
  · simp
  · decide
def state2188 := stateFrom [23, 18, 2, 1, 0] 9129041954 4307884036
def cert2188 : SearchTree := .node []
theorem tree2188 : Closed state2188 := by
  apply closeTree state2188 [] cert2188
  · simp
  · decide
def state2228 := stateFrom [33, 30, 24, 18, 2, 1, 0] 8862699586 8112672316
def cert2228 : SearchTree := .node [(5, .node []), (11, .node [])]
theorem tree2228 : Closed state2228 := by
  apply closeTree state2228 [] cert2228
  · simp
  · decide
def state2229 := stateFrom [30, 24, 18, 2, 1, 0] 8862699586 5931076660
def cert2229 : SearchTree := .node [(22, .node [(5, .node []), (16, .node [])]), (28, .node [(11, .node [(16, .node [])]), (16, .node [])]), (33, .hole 0)]
theorem tree2229 : Closed state2229 := by
  apply closeTree state2229 [state2228] cert2229
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2228
  · decide
def state2232 := stateFrom [24, 18, 2, 1, 0] 8862699586 4320463876
def cert2232 : SearchTree := .node [(30, .hole 0)]
theorem tree2232 : Closed state2232 := by
  apply closeTree state2232 [state2229] cert2232
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2229
  · decide
def state2236 := stateFrom [25, 18, 2, 1, 0] 8732674178 4345628164
def cert2236 : SearchTree := .node []
theorem tree2236 : Closed state2236 := by
  apply closeTree state2236 [] cert2236
  · simp
  · decide
def state2239 := stateFrom [27, 18, 2, 1, 0] 8623620610 4496621956
def cert2239 : SearchTree := .node []
theorem tree2239 : Closed state2239 := by
  apply closeTree state2239 [] cert2239
  · simp
  · decide
def state2241 := stateFrom [28, 18, 2, 1, 0] 8673953026 4697948356
def cert2241 : SearchTree := .node []
theorem tree2241 : Closed state2241 := by
  apply closeTree state2241 [] cert2241
  · simp
  · decide
def state2242 := stateFrom [29, 18, 2, 1, 0] 8732674178 5100601444
def cert2242 : SearchTree := .node []
theorem tree2242 : Closed state2242 := by
  apply closeTree state2242 [] cert2242
  · simp
  · decide
def state2243 := stateFrom [30, 18, 2, 1, 0] 8862699586 5905907764
def cert2243 : SearchTree := .node []
theorem tree2243 : Closed state2243 := by
  apply closeTree state2243 [] cert2243
  · simp
  · decide
def state2244 := stateFrom [31, 18, 2, 1, 0] 9129041954 7516520476
def cert2244 : SearchTree := .node []
theorem tree2244 : Closed state2244 := by
  apply closeTree state2244 [] cert2244
  · simp
  · decide
def state2245 := stateFrom [32, 18, 2, 1, 0] 9664872466 6442778636
def cert2245 : SearchTree := .node []
theorem tree2245 : Closed state2245 := by
  apply closeTree state2245 [] cert2245
  · simp
  · decide
def state2246 := stateFrom [18, 2, 1, 0] 8590065666 4295294980
def cert2246 : SearchTree := .node [(3, .node [(10, .node []), (11, .node []), (22, .node []), (27, .node []), (28, .node [])]), (5, .node [(19, .node [])]), (6, .hole 0), (7, .hole 1), (8, .hole 2), (10, .hole 3), (11, .hole 4), (12, .hole 5), (13, .hole 6), (14, .hole 7), (15, .hole 8), (19, .hole 9), (21, .hole 10), (22, .hole 11), (23, .hole 12), (24, .hole 13), (25, .hole 14), (27, .hole 15), (28, .hole 16), (29, .hole 17), (30, .hole 18), (31, .hole 19), (32, .hole 20)]
theorem tree2246 : Closed state2246 := by
  apply closeTree state2246 [state1945, state1968, state1979, state1991, state2023, state2043, state2062, state2067, state2082, state2172, state2178, state2183, state2188, state2232, state2236, state2239, state2241, state2242, state2243, state2244, state2245] cert2246
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1945
    · exact tree1968
    · exact tree1979
    · exact tree1991
    · exact tree2023
    · exact tree2043
    · exact tree2062
    · exact tree2067
    · exact tree2082
    · exact tree2172
    · exact tree2178
    · exact tree2183
    · exact tree2188
    · exact tree2232
    · exact tree2236
    · exact tree2239
    · exact tree2241
    · exact tree2242
    · exact tree2243
    · exact tree2244
    · exact tree2245
  · decide
def state2283 := stateFrom [25, 11, 3, 19, 2, 1, 0] 8690926338 6742006860
def cert2283 : SearchTree := .node [(7, .node [(24, .node [])]), (24, .node [])]
theorem tree2283 : Closed state2283 := by
  apply closeTree state2283 [] cert2283
  · simp
  · decide
def state2293 := stateFrom [33, 11, 3, 19, 2, 1, 0] 8690926338 7547313180
def cert2293 : SearchTree := .node [(7, .node [(24, .node [])]), (24, .node [])]
theorem tree2293 : Closed state2293 := by
  apply closeTree state2293 [] cert2293
  · simp
  · decide
def state2294 := stateFrom [11, 3, 19, 2, 1, 0] 8690926338 6468307980
def cert2294 : SearchTree := .node [(8, .node [(7, .node [(24, .node [])]), (24, .node [])]), (16, .node [(7, .node [(24, .node [])]), (24, .node [])]), (25, .hole 0), (33, .hole 1)]
theorem tree2294 : Closed state2294 := by
  apply closeTree state2294 [state2283, state2293] cert2294
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree2283
    · exact tree2293
  · decide
def state2334 := stateFrom [25, 28, 3, 19, 2, 1, 0] 8690926338 6875159756
def cert2334 : SearchTree := .node [(7, .node [(24, .node [])]), (24, .node [])]
theorem tree2334 : Closed state2334 := by
  apply closeTree state2334 [] cert2334
  · simp
  · decide
def state2346 := stateFrom [33, 28, 3, 19, 2, 1, 0] 8690926338 8457470204
def cert2346 : SearchTree := .node [(7, .node [(24, .node [])]), (24, .node [])]
theorem tree2346 : Closed state2346 := by
  apply closeTree state2346 [] cert2346
  · simp
  · decide
def state2347 := stateFrom [28, 3, 19, 2, 1, 0] 8690926338 6845792460
def cert2347 : SearchTree := .node [(8, .node [(7, .node [(24, .node [])]), (24, .node [])]), (16, .node [(7, .node [(24, .node [])]), (24, .node [])]), (25, .hole 0), (33, .hole 1)]
theorem tree2347 : Closed state2347 := by
  apply closeTree state2347 [state2334, state2346] cert2347
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree2334
    · exact tree2346
  · decide
def state2352 := stateFrom [3, 19, 2, 1, 0] 8590262274 6443139084
def cert2352 : SearchTree := .node [(11, .hole 0), (28, .hole 1)]
theorem tree2352 : Closed state2352 := by
  apply closeTree state2352 [state2294, state2347] cert2352
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree2294
    · exact tree2347
  · decide
def state2430 := stateFrom [25, 20, 11, 19, 2, 1, 0] 8690926338 5127195748
def cert2430 : SearchTree := .node [(7, .node [(24, .node [])]), (24, .node [])]
theorem tree2430 : Closed state2430 := by
  apply closeTree state2430 [] cert2430
  · simp
  · decide
def state2441 := stateFrom [33, 20, 11, 19, 2, 1, 0] 8690926338 6475676684
def cert2441 : SearchTree := .node [(7, .node [(24, .node [])]), (24, .node [])]
theorem tree2441 : Closed state2441 := by
  apply closeTree state2441 [] cert2441
  · simp
  · decide
def state2442 := stateFrom [20, 11, 19, 2, 1, 0] 8690926338 4321889284
def cert2442 : SearchTree := .node [(8, .node [(7, .node [(24, .node [])]), (24, .node [])]), (16, .node [(7, .node [(24, .node [])]), (24, .node [])]), (25, .hole 0), (33, .hole 1)]
theorem tree2442 : Closed state2442 := by
  apply closeTree state2442 [state2430, state2441] cert2442
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree2430
    · exact tree2441
  · decide
def state2446 := stateFrom [11, 19, 2, 1, 0] 8690926338 4320824324
def cert2446 : SearchTree := .node [(20, .hole 0)]
theorem tree2446 : Closed state2446 := by
  apply closeTree state2446 [state2442] cert2446
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2442
  · decide
def state2465 := stateFrom [15, 19, 2, 1, 0] 9666109458 4296720388
def cert2465 : SearchTree := .node []
theorem tree2465 : Closed state2465 := by
  apply closeTree state2465 [] cert2465
  · simp
  · decide
def state2501 := stateFrom [25, 28, 20, 19, 2, 1, 0] 8690926338 7408897260
def cert2501 : SearchTree := .node [(7, .node [(24, .node [])]), (24, .node [])]
theorem tree2501 : Closed state2501 := by
  apply closeTree state2501 [] cert2501
  · simp
  · decide
def state2513 := stateFrom [33, 28, 20, 19, 2, 1, 0] 8690926338 7385833708
def cert2513 : SearchTree := .node [(7, .node [(24, .node [])]), (24, .node [])]
theorem tree2513 : Closed state2513 := by
  apply closeTree state2513 [] cert2513
  · simp
  · decide
end E34C.Sorted34

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state2514 := stateFrom [28, 20, 19, 2, 1, 0] 8690926338 4699373764
def cert2514 : SearchTree := .node [(8, .node [(7, .node [(24, .node [])]), (24, .node [])]), (16, .node [(7, .node [(24, .node [])]), (24, .node [])]), (25, .hole 0), (33, .hole 1)]
theorem tree2514 : Closed state2514 := by
  apply closeTree state2514 [state2501, state2513] cert2514
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree2501
    · exact tree2513
  · decide
def state2519 := stateFrom [20, 19, 2, 1, 0] 8590262274 4296720388
def cert2519 : SearchTree := .node [(28, .hole 0)]
theorem tree2519 : Closed state2519 := by
  apply closeTree state2519 [state2514] cert2519
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2514
  · decide
def state2524 := stateFrom [22, 19, 2, 1, 0] 10738810890 4301959172
def cert2524 : SearchTree := .node []
theorem tree2524 : Closed state2524 := by
  apply closeTree state2524 [] cert2524
  · simp
  · decide
def state2528 := stateFrom [23, 19, 2, 1, 0] 9666109458 4308244484
def cert2528 : SearchTree := .node []
theorem tree2528 : Closed state2528 := by
  apply closeTree state2528 [] cert2528
  · simp
  · decide
def state2532 := stateFrom [24, 19, 2, 1, 0] 9131331618 4320824324
def cert2532 : SearchTree := .node []
theorem tree2532 : Closed state2532 := by
  apply closeTree state2532 [] cert2532
  · simp
  · decide
def state2535 := stateFrom [25, 19, 2, 1, 0] 8867088450 4345988612
def cert2535 : SearchTree := .node []
theorem tree2535 : Closed state2535 := by
  apply closeTree state2535 [] cert2535
  · simp
  · decide
def state2539 := stateFrom [26, 19, 2, 1, 0] 8741258370 4396319492
def cert2539 : SearchTree := .node []
theorem tree2539 : Closed state2539 := by
  apply closeTree state2539 [] cert2539
  · simp
  · decide
def state2541 := stateFrom [28, 19, 2, 1, 0] 8690926338 4698308804
def cert2541 : SearchTree := .node []
theorem tree2541 : Closed state2541 := by
  apply closeTree state2541 [] cert2541
  · simp
  · decide
def state2542 := stateFrom [29, 19, 2, 1, 0] 8741258370 5100961892
def cert2542 : SearchTree := .node []
theorem tree2542 : Closed state2542 := by
  apply closeTree state2542 [] cert2542
  · simp
  · decide
def state2543 := stateFrom [30, 19, 2, 1, 0] 8867088450 5906268212
def cert2543 : SearchTree := .node []
theorem tree2543 : Closed state2543 := by
  apply closeTree state2543 [] cert2543
  · simp
  · decide
def state2544 := stateFrom [31, 19, 2, 1, 0] 9131331618 7516880924
def cert2544 : SearchTree := .node []
theorem tree2544 : Closed state2544 := by
  apply closeTree state2544 [] cert2544
  · simp
  · decide
def state2545 := stateFrom [32, 19, 2, 1, 0] 9666109458 6443139084
def cert2545 : SearchTree := .node []
theorem tree2545 : Closed state2545 := by
  apply closeTree state2545 [] cert2545
  · simp
  · decide
def state2546 := stateFrom [19, 2, 1, 0] 8590262274 4295655428
def cert2546 : SearchTree := .node [(3, .hole 0), (5, .node []), (6, .node []), (7, .node []), (8, .node []), (9, .node []), (11, .hole 1), (12, .node []), (13, .node []), (14, .node []), (15, .hole 2), (20, .hole 3), (22, .hole 4), (23, .hole 5), (24, .hole 6), (25, .hole 7), (26, .hole 8), (28, .hole 9), (29, .hole 10), (30, .hole 11), (31, .hole 12), (32, .hole 13)]
theorem tree2546 : Closed state2546 := by
  apply closeTree state2546 [state2352, state2446, state2465, state2519, state2524, state2528, state2532, state2535, state2539, state2541, state2542, state2543, state2544, state2545] cert2546
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2352
    · exact tree2446
    · exact tree2465
    · exact tree2519
    · exact tree2524
    · exact tree2528
    · exact tree2532
    · exact tree2535
    · exact tree2539
    · exact tree2541
    · exact tree2542
    · exact tree2543
    · exact tree2544
    · exact tree2545
  · decide
def state2616 := stateFrom [5, 20, 2, 1, 0] 10737975306 5906972724
def cert2616 : SearchTree := .node [(17, .node [(12, .node [(9, .node [])]), (15, .node [(30, .node [])])])]
theorem tree2616 : Closed state2616 := by
  apply closeTree state2616 [] cert2616
  · simp
  · decide
def state2643 := stateFrom [11, 20, 2, 1, 0] 8624046594 4321528836
def cert2643 : SearchTree := .node [(28, .node [(8, .node []), (25, .node [])])]
theorem tree2643 : Closed state2643 := by
  apply closeTree state2643 [] cert2643
  · simp
  · decide
def state2651 := stateFrom [14, 20, 2, 1, 0] 8863125570 4298465284
def cert2651 : SearchTree := .node []
theorem tree2651 : Closed state2651 := by
  apply closeTree state2651 [] cert2651
  · simp
  · decide
def state2674 := stateFrom [17, 20, 2, 1, 0] 10737975306 4296491012
def cert2674 : SearchTree := .node [(21, .node [(15, .node [(12, .node [])])])]
theorem tree2674 : Closed state2674 := by
  apply closeTree state2674 [] cert2674
  · simp
  · decide
def state2682 := stateFrom [21, 20, 2, 1, 0] 8590491650 4298465284
def cert2682 : SearchTree := .node []
theorem tree2682 : Closed state2682 := by
  apply closeTree state2682 [] cert2682
  · simp
  · decide
def state2686 := stateFrom [23, 20, 2, 1, 0] 10740080650 4308948996
def cert2686 : SearchTree := .node []
theorem tree2686 : Closed state2686 := by
  apply closeTree state2686 [] cert2686
  · simp
  · decide
def state2691 := stateFrom [28, 20, 2, 1, 0] 8657600770 4699013316
def cert2691 : SearchTree := .node []
theorem tree2691 : Closed state2691 := by
  apply closeTree state2691 [] cert2691
  · simp
  · decide
def state2693 := stateFrom [30, 20, 2, 1, 0] 8875705410 5906972724
def cert2693 : SearchTree := .node []
theorem tree2693 : Closed state2693 := by
  apply closeTree state2693 [] cert2693
  · simp
  · decide
def state2695 := stateFrom [32, 20, 2, 1, 0] 9668431890 6443843596
def cert2695 : SearchTree := .node []
theorem tree2695 : Closed state2695 := by
  apply closeTree state2695 [] cert2695
  · simp
  · decide
def state2696 := stateFrom [20, 2, 1, 0] 8590491650 4296359940
def cert2696 : SearchTree := .node [(3, .node [(11, .node [(8, .node []), (25, .node [])]), (28, .node [(8, .node []), (25, .node [])])]), (5, .hole 0), (7, .node []), (11, .hole 1), (14, .hole 2), (17, .hole 3), (21, .hole 4), (23, .hole 5), (28, .hole 6), (30, .hole 7), (32, .hole 8)]
theorem tree2696 : Closed state2696 := by
  apply closeTree state2696 [state2616, state2643, state2651, state2674, state2682, state2686, state2691, state2693, state2695] cert2696
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2616
    · exact tree2643
    · exact tree2651
    · exact tree2674
    · exact tree2682
    · exact tree2686
    · exact tree2691
    · exact tree2693
    · exact tree2695
  · decide
def state2760 := stateFrom [12, 21, 2, 1, 0] 8641332738 4310218756
def cert2760 : SearchTree := .node [(22, .node [(24, .node []), (33, .node [])])]
theorem tree2760 : Closed state2760 := by
  apply closeTree state2760 [] cert2760
  · simp
  · decide
def state2805 := stateFrom [26, 16, 21, 2, 1, 0] 9144648738 4398621444
def cert2805 : SearchTree := .node [(5, .node [(19, .node [])]), (10, .node []), (24, .node []), (29, .node [(19, .node [])])]
theorem tree2805 : Closed state2805 := by
  apply closeTree state2805 [] cert2805
  · simp
  · decide
def state2807 := stateFrom [16, 21, 2, 1, 0] 9127870498 4297957380
def cert2807 : SearchTree := .node [(22, .node [(5, .node [(25, .node [])]), (14, .node [(9, .node []), (13, .node [])])]), (26, .hole 0)]
theorem tree2807 : Closed state2807 := by
  apply closeTree state2807 [state2805] cert2807
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2805
  · decide
def state2840 := stateFrom [22, 21, 2, 1, 0] 8590999554 4301828100
def cert2840 : SearchTree := .node [(29, .node [(26, .node [(6, .node []), (19, .node [])]), (33, .node [(6, .node [])])])]
theorem tree2840 : Closed state2840 := by
  apply closeTree state2840 [] cert2840
  · simp
  · decide
def state2860 := stateFrom [26, 21, 2, 1, 0] 9144648738 4398293764
def cert2860 : SearchTree := .node [(31, .node [(5, .node []), (10, .node [])])]
theorem tree2860 : Closed state2860 := by
  apply closeTree state2860 [] cert2860
  · simp
  · decide
def state2866 := stateFrom [31, 21, 2, 1, 0] 9144648738 7518855196
def cert2866 : SearchTree := .node []
theorem tree2866 : Closed state2866 := by
  apply closeTree state2866 [] cert2866
  · simp
  · decide
def state2868 := stateFrom [21, 2, 1, 0] 8590999554 4297629700
def cert2868 : SearchTree := .node [(3, .node []), (5, .node [(22, .node [])]), (7, .node []), (9, .node []), (12, .hole 0), (16, .hole 1), (22, .hole 2), (24, .node []), (26, .hole 3), (27, .node []), (29, .node []), (31, .hole 4)]
theorem tree2868 : Closed state2868 := by
  apply closeTree state2868 [state2760, state2807, state2840, state2860, state2866] cert2868
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree2760
    · exact tree2807
    · exact tree2840
    · exact tree2860
    · exact tree2866
  · decide
def state2904 := stateFrom [13, 15, 9, 22, 2, 1, 0] 8994693314 5483584276
def cert2904 : SearchTree := .node [(12, .node [(20, .node [])]), (19, .node []), (20, .node []), (26, .node [])]
theorem tree2904 : Closed state2904 := by
  apply closeTree state2904 [] cert2904
  · simp
  · decide
def state2921 := stateFrom [33, 15, 9, 22, 2, 1, 0] 8994693314 6574432012
def cert2921 : SearchTree := .node [(5, .node []), (20, .node []), (26, .node [])]
theorem tree2921 : Closed state2921 := by
  apply closeTree state2921 [] cert2921
  · simp
  · decide
def state2922 := stateFrom [15, 9, 22, 2, 1, 0] 8994693314 4401451780
def cert2922 : SearchTree := .node [(6, .node [(5, .node []), (12, .node []), (19, .node [])]), (13, .hole 0), (27, .node [(20, .node []), (26, .node [])]), (33, .hole 1)]
theorem tree2922 : Closed state2922 := by
  apply closeTree state2922 [state2904, state2921] cert2922
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree2904
    · exact tree2921
  · decide
def state2927 := stateFrom [9, 22, 2, 1, 0] 8726257794 4400894724
def cert2927 : SearchTree := .node [(15, .hole 0)]
theorem tree2927 : Closed state2927 := by
  apply closeTree state2927 [state2922] cert2927
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2922
  · decide
def state2972 := stateFrom [33, 23, 15, 22, 2, 1, 0] 8793366914 6473767948
def cert2972 : SearchTree := .node [(20, .node [])]
theorem tree2972 : Closed state2972 := by
  apply closeTree state2972 [] cert2972
  · simp
  · decide
def state2973 := stateFrom [23, 15, 22, 2, 1, 0] 8793366914 4309178372
def cert2973 : SearchTree := .node [(13, .node [(5, .node []), (6, .node [(20, .node [])]), (20, .node [])]), (26, .node [(18, .node [])]), (33, .hole 0)]
theorem tree2973 : Closed state2973 := by
  apply closeTree state2973 [state2972] cert2973
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2972
  · decide
def state2977 := stateFrom [15, 22, 2, 1, 0] 8726257794 4300787716
def cert2977 : SearchTree := .node [(23, .hole 0)]
theorem tree2977 : Closed state2977 := by
  apply closeTree state2977 [state2973] cert2977
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2973
  · decide
def state3002 := stateFrom [30, 22, 2, 1, 0] 8927584578 5910843444
def cert3002 : SearchTree := .node []
theorem tree3002 : Closed state3002 := by
  apply closeTree state3002 [] cert3002
  · simp
  · decide
end E34C.Sorted34
