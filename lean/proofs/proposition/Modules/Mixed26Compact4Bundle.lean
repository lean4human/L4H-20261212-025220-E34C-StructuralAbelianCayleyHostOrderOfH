import Mixed26Compact2Bundle

namespace E34C.Mixed26
set_option maxRecDepth 10000
def state2111 := stateFrom [19, 1, 0] 33816834 524416
def cert2111 : SearchTree := .node [(2, .node [(3, .node []), (20, .node [])]), (3, .node []), (5, .node []), (6, .node []), (7, .node []), (9, .node []), (12, .hole 0), (13, .hole 1), (14, .hole 2), (16, .hole 3), (17, .hole 4), (21, .hole 5), (24, .hole 6)]
theorem tree2111 : Closed state2111 := by
  apply closeTree state2111 [state2076, state2082, state2087, state2094, state2099, state2104, state2110] cert2111
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2076
    · exact tree2082
    · exact tree2087
    · exact tree2094
    · exact tree2099
    · exact tree2104
    · exact tree2110
  · decide
def state2159 := stateFrom [9, 20, 1, 0] 34341250 1215040
def cert2159 : SearchTree := .node []
theorem tree2159 : Closed state2159 := by
  apply closeTree state2159 [] cert2159
  · simp
  · decide
def state2166 := stateFrom [10, 20, 1, 0] 34210434 1115200
def cert2166 : SearchTree := .node [(11, .node [])]
theorem tree2166 : Closed state2166 := by
  apply closeTree state2166 [] cert2166
  · simp
  · decide
def state2172 := stateFrom [11, 20, 1, 0] 34145410 1215040
def cert2172 : SearchTree := .node []
theorem tree2172 : Closed state2172 := by
  apply closeTree state2172 [] cert2172
  · simp
  · decide
def state2178 := stateFrom [12, 20, 1, 0] 34113666 1331520
def cert2178 : SearchTree := .node []
theorem tree2178 : Closed state2178 := by
  apply closeTree state2178 [] cert2178
  · simp
  · decide
def state2183 := stateFrom [14, 20, 1, 0] 34087042 1069120
def cert2183 : SearchTree := .node [(21, .node [])]
theorem tree2183 : Closed state2183 := by
  apply closeTree state2183 [] cert2183
  · simp
  · decide
def state2188 := stateFrom [15, 20, 1, 0] 34099330 3180640
def cert2188 : SearchTree := .node []
theorem tree2188 : Closed state2188 := by
  apply closeTree state2188 [] cert2188
  · simp
  · decide
def state2194 := stateFrom [16, 20, 1, 0] 34113666 5309520
def cert2194 : SearchTree := .node []
theorem tree2194 : Closed state2194 := by
  apply closeTree state2194 [] cert2194
  · simp
  · decide
def state2200 := stateFrom [17, 20, 1, 0] 34145410 9568840
def cert2200 : SearchTree := .node []
theorem tree2200 : Closed state2200 := by
  apply closeTree state2200 [] cert2200
  · simp
  · decide
def state2206 := stateFrom [18, 20, 1, 0] 34210434 18088260
def cert2206 : SearchTree := .node []
theorem tree2206 : Closed state2206 := by
  apply closeTree state2206 [] cert2206
  · simp
  · decide
def state2211 := stateFrom [22, 20, 1, 0] 36176034 22020180
def cert2211 : SearchTree := .node []
theorem tree2211 : Closed state2211 := by
  apply closeTree state2211 [] cert2211
  · simp
  · decide
def state2217 := stateFrom [23, 20, 1, 0] 38273170 9437256
def cert2217 : SearchTree := .node [(24, .node [])]
theorem tree2217 : Closed state2217 := by
  apply closeTree state2217 [] cert2217
  · simp
  · decide
def state2223 := stateFrom [24, 20, 1, 0] 42467466 22020180
def cert2223 : SearchTree := .node []
theorem tree2223 : Closed state2223 := by
  apply closeTree state2223 [] cert2223
  · simp
  · decide
def state2224 := stateFrom [20, 1, 0] 34078850 1048640
def cert2224 : SearchTree := .node [(2, .node [(11, .node []), (21, .node [])]), (3, .node []), (4, .node []), (6, .node []), (8, .node [(21, .node [])]), (9, .hole 0), (10, .hole 1), (11, .hole 2), (12, .hole 3), (14, .hole 4), (15, .hole 5), (16, .hole 6), (17, .hole 7), (18, .hole 8), (22, .hole 9), (23, .hole 10), (24, .hole 11)]
theorem tree2224 : Closed state2224 := by
  apply closeTree state2224 [state2159, state2166, state2172, state2178, state2183, state2188, state2194, state2200, state2206, state2211, state2217, state2223] cert2224
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2159
    · exact tree2166
    · exact tree2172
    · exact tree2178
    · exact tree2183
    · exact tree2188
    · exact tree2194
    · exact tree2200
    · exact tree2206
    · exact tree2211
    · exact tree2217
    · exact tree2223
  · decide
def state2265 := stateFrom [7, 21, 1, 0] 34603074 2642080
def cert2265 : SearchTree := .node [(8, .node [])]
theorem tree2265 : Closed state2265 := by
  apply closeTree state2265 [] cert2265
  · simp
  · decide
def state2284 := stateFrom [14, 8, 21, 1, 0] 35127490 2388256
def cert2284 : SearchTree := .node [(15, .node [(6, .node [(5, .node []), (12, .node [])]), (19, .node [(12, .node []), (18, .node [])]), (25, .node [])])]
theorem tree2284 : Closed state2284 := by
  apply closeTree state2284 [] cert2284
  · simp
  · decide
def state2302 := stateFrom [15, 8, 21, 1, 0] 35127490 2423072
def cert2302 : SearchTree := .node [(14, .node [(6, .node [(5, .node []), (12, .node [])]), (19, .node [(12, .node []), (18, .node [])]), (25, .node [])])]
theorem tree2302 : Closed state2302 := by
  apply closeTree state2302 [] cert2302
  · simp
  · decide
def state2304 := stateFrom [8, 21, 1, 0] 35127490 2367776
def cert2304 : SearchTree := .node [(14, .hole 0), (15, .hole 1)]
theorem tree2304 : Closed state2304 := by
  apply closeTree state2304 [state2284, state2302] cert2304
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree2284
    · exact tree2302
  · decide
def state2318 := stateFrom [12, 21, 1, 0] 34637890 2249248
def cert2318 : SearchTree := .node []
theorem tree2318 : Closed state2318 := by
  apply closeTree state2318 [] cert2318
  · simp
  · decide
def state2324 := stateFrom [13, 21, 1, 0] 34623554 2367776
def cert2324 : SearchTree := .node []
theorem tree2324 : Closed state2324 := by
  apply closeTree state2324 [] cert2324
  · simp
  · decide
def state2328 := stateFrom [14, 21, 1, 0] 34611266 2642080
def cert2328 : SearchTree := .node [(8, .node []), (15, .node [])]
theorem tree2328 : Closed state2328 := by
  apply closeTree state2328 [] cert2328
  · simp
  · decide
def state2333 := stateFrom [16, 21, 1, 0] 34637890 2163744
def cert2333 : SearchTree := .node [(22, .node [])]
theorem tree2333 : Closed state2333 := by
  apply closeTree state2333 [] cert2333
  · simp
  · decide
def state2339 := stateFrom [17, 21, 1, 0] 34669634 6423088
def cert2339 : SearchTree := .node []
theorem tree2339 : Closed state2339 := by
  apply closeTree state2339 [] cert2339
  · simp
  · decide
def state2343 := stateFrom [18, 21, 1, 0] 34734658 10748200
def cert2343 : SearchTree := .node []
theorem tree2343 : Closed state2343 := by
  apply closeTree state2343 [] cert2343
  · simp
  · decide
def state2348 := stateFrom [19, 21, 1, 0] 34865474 19398820
def cert2348 : SearchTree := .node []
theorem tree2348 : Closed state2348 := by
  apply closeTree state2348 [] cert2348
  · simp
  · decide
def state2353 := stateFrom [23, 21, 1, 0] 38797394 27263020
def cert2353 : SearchTree := .node []
theorem tree2353 : Closed state2353 := by
  apply closeTree state2353 [] cert2353
  · simp
  · decide
def state2354 := stateFrom [21, 1, 0] 34603074 2097184
def cert2354 : SearchTree := .node [(2, .node [(8, .node []), (15, .node []), (22, .node [])]), (3, .node []), (4, .node []), (5, .node []), (7, .hole 0), (8, .hole 1), (9, .node []), (12, .hole 2), (13, .hole 3), (14, .hole 4), (16, .hole 5), (17, .hole 6), (18, .hole 7), (19, .hole 8), (23, .hole 9)]
theorem tree2354 : Closed state2354 := by
  apply closeTree state2354 [state2265, state2304, state2318, state2324, state2328, state2333, state2339, state2343, state2348, state2353] cert2354
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2265
    · exact tree2304
    · exact tree2318
    · exact tree2324
    · exact tree2328
    · exact tree2333
    · exact tree2339
    · exact tree2343
    · exact tree2348
    · exact tree2353
  · decide
def state2390 := stateFrom [6, 22, 1, 0] 35651618 5309520
def cert2390 : SearchTree := .node [(7, .node []), (17, .node [])]
theorem tree2390 : Closed state2390 := by
  apply closeTree state2390 [] cert2390
  · simp
  · decide
def state2408 := stateFrom [9, 22, 1, 0] 35914018 4334096
def cert2408 : SearchTree := .node []
theorem tree2408 : Closed state2408 := by
  apply closeTree state2408 [] cert2408
  · simp
  · decide
def state2415 := stateFrom [10, 22, 1, 0] 35783202 4281360
def cert2415 : SearchTree := .node []
theorem tree2415 : Closed state2415 := by
  apply closeTree state2415 [] cert2415
  · simp
  · decide
def state2418 := stateFrom [11, 22, 1, 0] 35718178 4229136
def cert2418 : SearchTree := .node [(12, .node [])]
theorem tree2418 : Closed state2418 := by
  apply closeTree state2418 [] cert2418
  · simp
  · decide
def state2425 := stateFrom [12, 22, 1, 0] 35686434 4281360
def cert2425 : SearchTree := .node [(7, .node []), (17, .node [])]
theorem tree2425 : Closed state2425 := by
  apply closeTree state2425 [] cert2425
  · simp
  · decide
def state2429 := stateFrom [13, 22, 1, 0] 35672098 4334096
def cert2429 : SearchTree := .node []
theorem tree2429 : Closed state2429 := by
  apply closeTree state2429 [] cert2429
  · simp
  · decide
def state2435 := stateFrom [14, 22, 1, 0] 35659810 4477200
def cert2435 : SearchTree := .node [(9, .node [])]
theorem tree2435 : Closed state2435 := by
  apply closeTree state2435 [] cert2435
  · simp
  · decide
def state2441 := stateFrom [16, 22, 1, 0] 35686434 5309520
def cert2441 : SearchTree := .node [(17, .node [])]
theorem tree2441 : Closed state2441 := by
  apply closeTree state2441 [] cert2441
  · simp
  · decide
def state2448 := stateFrom [18, 22, 1, 0] 35783202 4456720
def cert2448 : SearchTree := .node [(23, .node [])]
theorem tree2448 : Closed state2448 := by
  apply closeTree state2448 [] cert2448
  · simp
  · decide
def state2454 := stateFrom [20, 22, 1, 0] 36176034 22020180
def cert2454 : SearchTree := .node []
theorem tree2454 : Closed state2454 := by
  apply closeTree state2454 [] cert2454
  · simp
  · decide
def state2458 := stateFrom [24, 22, 1, 0] 44040234 20971540
def cert2458 : SearchTree := .node []
theorem tree2458 : Closed state2458 := by
  apply closeTree state2458 [] cert2458
  · simp
  · decide
def state2459 := stateFrom [22, 1, 0] 35651618 4194320
def cert2459 : SearchTree := .node [(2, .node [(12, .node []), (17, .node []), (23, .node [])]), (3, .node []), (4, .node []), (6, .hole 0), (7, .node []), (8, .node []), (9, .hole 1), (10, .hole 2), (11, .hole 3), (12, .hole 4), (13, .hole 5), (14, .hole 6), (16, .hole 7), (18, .hole 8), (20, .hole 9), (24, .hole 10)]
theorem tree2459 : Closed state2459 := by
  apply closeTree state2459 [state2390, state2408, state2415, state2418, state2425, state2429, state2435, state2441, state2448, state2454, state2458] cert2459
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2390
    · exact tree2408
    · exact tree2415
    · exact tree2418
    · exact tree2425
    · exact tree2429
    · exact tree2435
    · exact tree2441
    · exact tree2448
    · exact tree2454
    · exact tree2458
  · decide
def state2508 := stateFrom [9, 23, 1, 0] 38011154 8540680
def cert2508 : SearchTree := .node []
theorem tree2508 : Closed state2508 := by
  apply closeTree state2508 [] cert2508
  · simp
  · decide
def state2514 := stateFrom [10, 23, 1, 0] 37880338 8463368
def cert2514 : SearchTree := .node []
theorem tree2514 : Closed state2514 := by
  apply closeTree state2514 [] cert2514
  · simp
  · decide
def state2522 := stateFrom [13, 23, 1, 0] 37769234 8463368
def cert2522 : SearchTree := .node []
theorem tree2522 : Closed state2522 := by
  apply closeTree state2522 [] cert2522
  · simp
  · decide
def state2528 := stateFrom [14, 23, 1, 0] 37756946 8540680
def cert2528 : SearchTree := .node [(10, .node [])]
theorem tree2528 : Closed state2528 := by
  apply closeTree state2528 [] cert2528
  · simp
  · decide
def state2536 := stateFrom [15, 23, 1, 0] 37769234 8685832
def cert2536 : SearchTree := .node []
theorem tree2536 : Closed state2536 := by
  apply closeTree state2536 [] cert2536
  · simp
  · decide
def state2539 := stateFrom [16, 23, 1, 0] 37783570 8979592
def cert2539 : SearchTree := .node []
theorem tree2539 : Closed state2539 := by
  apply closeTree state2539 [] cert2539
  · simp
  · decide
def state2546 := stateFrom [17, 23, 1, 0] 37815314 9568840
def cert2546 : SearchTree := .node []
theorem tree2546 : Closed state2546 := by
  apply closeTree state2546 [] cert2546
  · simp
  · decide
def state2551 := stateFrom [18, 23, 1, 0] 37880338 10748200
def cert2551 : SearchTree := .node [(14, .node []), (19, .node [])]
theorem tree2551 : Closed state2551 := by
  apply closeTree state2551 [] cert2551
  · simp
  · decide
def state2557 := stateFrom [20, 23, 1, 0] 38273170 9437256
def cert2557 : SearchTree := .node [(24, .node [])]
theorem tree2557 : Closed state2557 := by
  apply closeTree state2557 [] cert2557
  · simp
  · decide
def state2562 := stateFrom [21, 23, 1, 0] 38797394 27263020
def cert2562 : SearchTree := .node []
theorem tree2562 : Closed state2562 := by
  apply closeTree state2562 [] cert2562
  · simp
  · decide
def state2563 := stateFrom [23, 1, 0] 37748754 8388616
def cert2563 : SearchTree := .node [(2, .node [(24, .node [])]), (3, .node []), (5, .node [(6, .node []), (14, .node [])]), (6, .node []), (8, .node []), (9, .hole 0), (10, .hole 1), (13, .hole 2), (14, .hole 3), (15, .hole 4), (16, .hole 5), (17, .hole 6), (18, .hole 7), (20, .hole 8), (21, .hole 9)]
theorem tree2563 : Closed state2563 := by
  apply closeTree state2563 [state2508, state2514, state2522, state2528, state2536, state2539, state2546, state2551, state2557, state2562] cert2563
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2508
    · exact tree2514
    · exact tree2522
    · exact tree2528
    · exact tree2536
    · exact tree2539
    · exact tree2546
    · exact tree2551
    · exact tree2557
    · exact tree2562
  · decide
def state2625 := stateFrom [10, 24, 1, 0] 42074634 16864260
def cert2625 : SearchTree := .node []
theorem tree2625 : Closed state2625 := by
  apply closeTree state2625 [] cert2625
  · simp
  · decide
def state2631 := stateFrom [11, 24, 1, 0] 42009610 16820228
def cert2631 : SearchTree := .node [(14, .node [])]
theorem tree2631 : Closed state2631 := by
  apply closeTree state2631 [] cert2631
  · simp
  · decide
end E34C.Mixed26

namespace E34C.Mixed26
set_option maxRecDepth 10000
def state2638 := stateFrom [12, 24, 1, 0] 41977866 16797700
def cert2638 : SearchTree := .node [(13, .node [])]
theorem tree2638 : Closed state2638 := by
  apply closeTree state2638 [] cert2638
  · simp
  · decide
def state2642 := stateFrom [13, 24, 1, 0] 41963530 16820228
def cert2642 : SearchTree := .node []
theorem tree2642 : Closed state2642 := by
  apply closeTree state2642 [] cert2642
  · simp
  · decide
def state2649 := stateFrom [14, 24, 1, 0] 41951242 16864260
def cert2649 : SearchTree := .node [(11, .node [])]
theorem tree2649 : Closed state2649 := by
  apply closeTree state2649 [] cert2649
  · simp
  · decide
def state2653 := stateFrom [15, 24, 1, 0] 41963530 16943620
def cert2653 : SearchTree := .node []
theorem tree2653 : Closed state2653 := by
  apply closeTree state2653 [] cert2653
  · simp
  · decide
def state2661 := stateFrom [16, 24, 1, 0] 41977866 17106180
def cert2661 : SearchTree := .node []
theorem tree2661 : Closed state2661 := by
  apply closeTree state2661 [] cert2661
  · simp
  · decide
def state2666 := stateFrom [17, 24, 1, 0] 42009610 17433220
def cert2666 : SearchTree := .node []
theorem tree2666 : Closed state2666 := by
  apply closeTree state2666 [] cert2666
  · simp
  · decide
def state2672 := stateFrom [18, 24, 1, 0] 42074634 18088260
def cert2672 : SearchTree := .node []
theorem tree2672 : Closed state2672 := by
  apply closeTree state2672 [] cert2672
  · simp
  · decide
def state2677 := stateFrom [19, 24, 1, 0] 42205450 19398820
def cert2677 : SearchTree := .node []
theorem tree2677 : Closed state2677 := by
  apply closeTree state2677 [] cert2677
  · simp
  · decide
def state2683 := stateFrom [20, 24, 1, 0] 42467466 22020180
def cert2683 : SearchTree := .node []
theorem tree2683 : Closed state2683 := by
  apply closeTree state2683 [] cert2683
  · simp
  · decide
def state2687 := stateFrom [22, 24, 1, 0] 44040234 20971540
def cert2687 : SearchTree := .node []
theorem tree2687 : Closed state2687 := by
  apply closeTree state2687 [] cert2687
  · simp
  · decide
def state2688 := stateFrom [24, 1, 0] 41943050 16777220
def cert2688 : SearchTree := .node [(2, .node [(5, .node [])]), (4, .node []), (5, .node []), (6, .node []), (7, .node []), (8, .node []), (9, .node []), (10, .hole 0), (11, .hole 1), (12, .hole 2), (13, .hole 3), (14, .hole 4), (15, .hole 5), (16, .hole 6), (17, .hole 7), (18, .hole 8), (19, .hole 9), (20, .hole 10), (22, .hole 11)]
theorem tree2688 : Closed state2688 := by
  apply closeTree state2688 [state2625, state2631, state2638, state2642, state2649, state2653, state2661, state2666, state2672, state2677, state2683, state2687] cert2688
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2625
    · exact tree2631
    · exact tree2638
    · exact tree2642
    · exact tree2649
    · exact tree2653
    · exact tree2661
    · exact tree2666
    · exact tree2672
    · exact tree2677
    · exact tree2683
    · exact tree2687
  · decide
def state2689 := stateFrom [1, 0] 33554434 0
def cert2689 : SearchTree := .node [(2, .hole 0), (3, .hole 1), (4, .hole 2), (5, .hole 3), (6, .hole 4), (7, .hole 5), (8, .hole 6), (9, .hole 7), (10, .hole 8), (11, .hole 9), (12, .hole 10), (13, .hole 11), (14, .hole 12), (15, .hole 13), (16, .hole 14), (17, .hole 15), (18, .hole 16), (19, .hole 17), (20, .hole 18), (21, .hole 19), (22, .hole 20), (23, .hole 21), (24, .hole 22)]
theorem tree2689 : Closed state2689 := by
  apply closeTree state2689 [state299, state423, state532, state620, state724, state814, state951, state1049, state1162, state1255, state1370, state1477, state1595, state1676, state1797, state1895, state2022, state2111, state2224, state2354, state2459, state2563, state2688] cert2689
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree299
    · exact tree423
    · exact tree532
    · exact tree620
    · exact tree724
    · exact tree814
    · exact tree951
    · exact tree1049
    · exact tree1162
    · exact tree1255
    · exact tree1370
    · exact tree1477
    · exact tree1595
    · exact tree1676
    · exact tree1797
    · exact tree1895
    · exact tree2022
    · exact tree2111
    · exact tree2224
    · exact tree2354
    · exact tree2459
    · exact tree2563
    · exact tree2688
  · decide
def state2725 := stateFrom [7, 6, 3, 2, 0] 54525974 12058856
def cert2725 : SearchTree := .node [(5, .node [(22, .node [(20, .node [(23, .node [])]), (21, .node []), (23, .node [(20, .node [])])])])]
theorem tree2725 : Closed state2725 := by
  apply closeTree state2725 [] cert2725
  · simp
  · decide
def state2728 := stateFrom [6, 3, 2, 0] 54525974 9437256
def cert2728 : SearchTree := .node [(5, .node [(7, .node [(22, .node [(20, .node [(23, .node [])]), (21, .node []), (23, .node [(20, .node [])])])])]), (7, .hole 0)]
theorem tree2728 : Closed state2728 := by
  apply closeTree state2728 [state2725] cert2728
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2725
  · decide
def state2766 := stateFrom [12, 3, 2, 0] 50398214 8540680
def cert2766 : SearchTree := .node []
theorem tree2766 : Closed state2766 := by
  apply closeTree state2766 [] cert2766
  · simp
  · decide
def state2774 := stateFrom [13, 3, 2, 0] 50366470 8463368
def cert2774 : SearchTree := .node [(14, .node [])]
theorem tree2774 : Closed state2774 := by
  apply closeTree state2774 [] cert2774
  · simp
  · decide
def state2779 := stateFrom [15, 3, 2, 0] 50339846 8443912
def cert2779 : SearchTree := .node [(16, .node [])]
theorem tree2779 : Closed state2779 := by
  apply closeTree state2779 [] cert2779
  · simp
  · decide
def state2798 := stateFrom [15, 16, 3, 2, 0] 50352134 8498184
def cert2798 : SearchTree := .node [(17, .node [(12, .node [(10, .node []), (11, .node [])]), (24, .node []), (25, .node [(11, .node []), (23, .node [])])])]
theorem tree2798 : Closed state2798 := by
  apply closeTree state2798 [] cert2798
  · simp
  · decide
def state2816 := stateFrom [17, 16, 3, 2, 0] 50352134 8629768
def cert2816 : SearchTree := .node [(15, .node [(12, .node [(10, .node []), (11, .node [])]), (24, .node []), (25, .node [(11, .node []), (23, .node [])])])]
theorem tree2816 : Closed state2816 := by
  apply closeTree state2816 [] cert2816
  · simp
  · decide
def state2818 := stateFrom [16, 3, 2, 0] 50352134 8463368
def cert2818 : SearchTree := .node [(15, .hole 0), (17, .hole 1)]
theorem tree2818 : Closed state2818 := by
  apply closeTree state2818 [state2798, state2816] cert2818
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree2798
    · exact tree2816
  · decide
def state2825 := stateFrom [17, 3, 2, 0] 50366470 8540680
def cert2825 : SearchTree := .node [(16, .node [])]
theorem tree2825 : Closed state2825 := by
  apply closeTree state2825 [] cert2825
  · simp
  · decide
def state2832 := stateFrom [18, 3, 2, 0] 50398214 8685832
def cert2832 : SearchTree := .node []
theorem tree2832 : Closed state2832 := by
  apply closeTree state2832 [] cert2832
  · simp
  · decide
def state2838 := stateFrom [19, 3, 2, 0] 50463238 8979592
def cert2838 : SearchTree := .node [(20, .node [])]
theorem tree2838 : Closed state2838 := by
  apply closeTree state2838 [] cert2838
  · simp
  · decide
def state2843 := stateFrom [20, 3, 2, 0] 50594054 9568840
def cert2843 : SearchTree := .node []
theorem tree2843 : Closed state2843 := by
  apply closeTree state2843 [] cert2843
  · simp
  · decide
def state2852 := stateFrom [21, 3, 2, 0] 50856070 10748200
def cert2852 : SearchTree := .node [(22, .node [])]
theorem tree2852 : Closed state2852 := by
  apply closeTree state2852 [] cert2852
  · simp
  · decide
def state2859 := stateFrom [22, 3, 2, 0] 51380294 13107352
def cert2859 : SearchTree := .node [(23, .node [])]
theorem tree2859 : Closed state2859 := by
  apply closeTree state2859 [] cert2859
  · simp
  · decide
def state2864 := stateFrom [23, 3, 2, 0] 52428838 9437256
def cert2864 : SearchTree := .node []
theorem tree2864 : Closed state2864 := by
  apply closeTree state2864 [] cert2864
  · simp
  · decide
def state2865 := stateFrom [3, 2, 0] 50331654 8388616
def cert2865 : SearchTree := .node [(6, .hole 0), (7, .node [(8, .node [])]), (8, .node []), (9, .node []), (10, .node [(11, .node [])]), (11, .node [(12, .node [])]), (12, .hole 1), (13, .hole 2), (15, .hole 3), (16, .hole 4), (17, .hole 5), (18, .hole 6), (19, .hole 7), (20, .hole 8), (21, .hole 9), (22, .hole 10), (23, .hole 11)]
theorem tree2865 : Closed state2865 := by
  apply closeTree state2865 [state2728, state2766, state2774, state2779, state2818, state2825, state2832, state2838, state2843, state2852, state2859, state2864] cert2865
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2728
    · exact tree2766
    · exact tree2774
    · exact tree2779
    · exact tree2818
    · exact tree2825
    · exact tree2832
    · exact tree2838
    · exact tree2843
    · exact tree2852
    · exact tree2859
    · exact tree2864
  · decide
def state2904 := stateFrom [8, 4, 2, 0] 17825860 4456720
def cert2904 : SearchTree := .node [(10, .node []), (14, .node []), (19, .node [])]
theorem tree2904 : Closed state2904 := by
  apply closeTree state2904 [] cert2904
  · simp
  · decide
def state2940 := stateFrom [23, 9, 4, 2, 0] 17322116 14811704
def cert2940 : SearchTree := .node [(11, .node [(12, .node [(5, .node [])]), (19, .node [(5, .node [])])])]
theorem tree2940 : Closed state2940 := by
  apply closeTree state2940 [] cert2940
  · simp
  · decide
def state2941 := stateFrom [9, 4, 2, 0] 17301636 6423088
def cert2941 : SearchTree := .node [(11, .node [(23, .node [(12, .node [(5, .node [])]), (19, .node [(5, .node [])])])]), (23, .hole 0)]
theorem tree2941 : Closed state2941 := by
  apply closeTree state2941 [state2940] cert2941
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2940
  · decide
def state2969 := stateFrom [11, 4, 2, 0] 16908804 4753552
def cert2969 : SearchTree := .node [(13, .node [])]
theorem tree2969 : Closed state2969 := by
  apply closeTree state2969 [] cert2969
  · simp
  · decide
def state2982 := stateFrom [12, 4, 2, 0] 16843780 4477200
def cert2982 : SearchTree := .node [(14, .node [])]
theorem tree2982 : Closed state2982 := by
  apply closeTree state2982 [] cert2982
  · simp
  · decide
def state2995 := stateFrom [13, 4, 2, 0] 16812036 4334096
def cert2995 : SearchTree := .node [(6, .node []), (19, .node [])]
theorem tree2995 : Closed state2995 := by
  apply closeTree state2995 [] cert2995
  · simp
  · decide
def state3011 := stateFrom [15, 4, 2, 0] 16785412 4229136
def cert3011 : SearchTree := .node [(6, .node []), (17, .node [])]
theorem tree3011 : Closed state3011 := by
  apply closeTree state3011 [] cert3011
  · simp
  · decide
def state3030 := stateFrom [17, 4, 2, 0] 16812036 4334096
def cert3030 : SearchTree := .node [(6, .node []), (19, .node [])]
theorem tree3030 : Closed state3030 := by
  apply closeTree state3030 [] cert3030
  · simp
  · decide
def state3043 := stateFrom [18, 4, 2, 0] 16843780 4477200
def cert3043 : SearchTree := .node [(20, .node [])]
theorem tree3043 : Closed state3043 := by
  apply closeTree state3043 [] cert3043
  · simp
  · decide
def state3061 := stateFrom [19, 4, 2, 0] 16908804 4753552
def cert3061 : SearchTree := .node [(6, .node []), (13, .node []), (21, .node [])]
theorem tree3061 : Closed state3061 := by
  apply closeTree state3061 [] cert3061
  · simp
  · decide
def state3078 := stateFrom [20, 4, 2, 0] 17039620 5309520
def cert3078 : SearchTree := .node [(6, .node []), (12, .node []), (22, .node [])]
theorem tree3078 : Closed state3078 := by
  apply closeTree state3078 [] cert3078
  · simp
  · decide
def state3091 := stateFrom [21, 4, 2, 0] 17301636 6423088
def cert3091 : SearchTree := .node [(6, .node []), (23, .node [])]
theorem tree3091 : Closed state3091 := by
  apply closeTree state3091 [] cert3091
  · simp
  · decide
def state3102 := stateFrom [22, 4, 2, 0] 17825860 4456720
def cert3102 : SearchTree := .node [(10, .node [])]
theorem tree3102 : Closed state3102 := by
  apply closeTree state3102 [] cert3102
  · simp
  · decide
end E34C.Mixed26
