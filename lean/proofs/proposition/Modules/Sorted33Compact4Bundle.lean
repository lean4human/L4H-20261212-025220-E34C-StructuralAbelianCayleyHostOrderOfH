import Sorted33Compact2Bundle

namespace E34C.Sorted33
set_option maxRecDepth 10000
def state2146 := stateFrom [26, 2, 1, 0] 4328521986 2231370372
def cert2146 : SearchTree := .node [(3, .node []), (5, .node []), (10, .hole 0), (14, .node []), (22, .node []), (27, .node [(31, .node [(4, .node [])])]), (29, .node []), (31, .hole 1)]
theorem tree2146 : Closed state2146 := by
  apply closeTree state2146 [state2116, state2145] cert2146
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree2116
    · exact tree2145
  · decide
def state2206 := stateFrom [13, 27, 2, 1, 0] 4366813314 2318414148
def cert2206 : SearchTree := .node []
theorem tree2206 : Closed state2206 := by
  apply closeTree state2206 [] cert2206
  · simp
  · decide
def state2220 := stateFrom [15, 27, 2, 1, 0] 4365234306 2316091716
def cert2220 : SearchTree := .node [(28, .node [(32, .node [(19, .node [])])])]
theorem tree2220 : Closed state2220 := by
  apply closeTree state2220 [] cert2220
  · simp
  · decide
def state2226 := stateFrom [17, 27, 2, 1, 0] 4370760834 2315452740
def cert2226 : SearchTree := .node []
theorem tree2226 : Closed state2226 := by
  apply closeTree state2226 [] cert2226
  · simp
  · decide
def state2230 := stateFrom [20, 27, 2, 1, 0] 4362371202 2316853572
def cert2230 : SearchTree := .node []
theorem tree2230 : Closed state2230 := by
  apply closeTree state2230 [] cert2230
  · simp
  · decide
def state2232 := stateFrom [22, 27, 2, 1, 0] 4631568546 2321553732
def cert2232 : SearchTree := .node []
theorem tree2232 : Closed state2232 := by
  apply closeTree state2232 [] cert2232
  · simp
  · decide
def state2235 := stateFrom [28, 27, 2, 1, 0] 4362076290 2583691620
def cert2235 : SearchTree := .node []
theorem tree2235 : Closed state2235 := by
  apply closeTree state2235 [] cert2235
  · simp
  · decide
def state2236 := stateFrom [31, 27, 2, 1, 0] 4898947218 3388997964
def cert2236 : SearchTree := .node []
theorem tree2236 : Closed state2236 := by
  apply closeTree state2236 [] cert2236
  · simp
  · decide
def state2237 := stateFrom [27, 2, 1, 0] 4362076290 2315256132
def cert2237 : SearchTree := .node [(3, .node []), (5, .node []), (9, .node [(28, .node [])]), (11, .node [(28, .node [(16, .node []), (24, .node [])])]), (13, .hole 0), (15, .hole 1), (17, .hole 2), (20, .hole 3), (22, .hole 4), (28, .hole 5), (31, .hole 6)]
theorem tree2237 : Closed state2237 := by
  apply closeTree state2237 [state2206, state2220, state2226, state2230, state2232, state2235, state2236] cert2237
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2206
    · exact tree2220
    · exact tree2226
    · exact tree2230
    · exact tree2232
    · exact tree2235
    · exact tree2236
  · decide
def state2287 := stateFrom [19, 22, 8, 28, 2, 1, 0] 4430782530 3613891500
def cert2287 : SearchTree := .node [(5, .node [])]
theorem tree2287 : Closed state2287 := by
  apply closeTree state2287 [] cert2287
  · simp
  · decide
def state2297 := stateFrom [32, 22, 8, 28, 2, 1, 0] 4430782530 4158660540
def cert2297 : SearchTree := .node [(12, .node []), (18, .node []), (26, .node [])]
theorem tree2297 : Closed state2297 := by
  apply closeTree state2297 [] cert2297
  · simp
  · decide
def state2298 := stateFrom [22, 8, 28, 2, 1, 0] 4430782530 2522880420
def cert2298 : SearchTree := .node [(6, .node [(5, .node []), (12, .node []), (25, .node []), (26, .node [])]), (13, .node [(12, .node []), (26, .node [])]), (19, .hole 0), (32, .hole 1)]
theorem tree2298 : Closed state2298 := by
  apply closeTree state2298 [state2287, state2297] cert2298
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree2287
    · exact tree2297
  · decide
def state2318 := stateFrom [8, 28, 2, 1, 0] 4430241858 2516582820
def cert2318 : SearchTree := .node [(22, .hole 0), (29, .node [(6, .node [(18, .node []), (26, .node [])])])]
theorem tree2318 : Closed state2318 := by
  apply closeTree state2318 [state2298] cert2318
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2298
  · decide
def state2348 := stateFrom [24, 28, 2, 1, 0] 4970252370 2508195492
def cert2348 : SearchTree := .node []
theorem tree2348 : Closed state2348 := by
  apply closeTree state2348 [] cert2348
  · simp
  · decide
def state2350 := stateFrom [29, 28, 2, 1, 0] 4429185090 3019899060
def cert2350 : SearchTree := .node []
theorem tree2350 : Closed state2350 := by
  apply closeTree state2350 [] cert2350
  · simp
  · decide
def state2351 := stateFrom [28, 2, 1, 0] 4429185090 2483028132
def cert2351 : SearchTree := .node [(3, .node []), (5, .node []), (8, .hole 0), (10, .node []), (12, .node [(29, .node [])]), (15, .node []), (17, .node []), (22, .node []), (24, .hole 1), (29, .hole 2)]
theorem tree2351 : Closed state2351 := by
  apply closeTree state2351 [state2318, state2348, state2350] cert2351
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree2318
    · exact tree2348
    · exact tree2350
  · decide
def state2392 := stateFrom [22, 24, 7, 29, 2, 1, 0] 4567795746 2914301652
def cert2392 : SearchTree := .node [(27, .node [])]
theorem tree2392 : Closed state2392 := by
  apply closeTree state2392 [] cert2392
  · simp
  · decide
def state2394 := stateFrom [24, 7, 29, 2, 1, 0] 4567795746 2910848724
def cert2394 : SearchTree := .node [(5, .node [(21, .node []), (27, .node [])]), (11, .node [(27, .node [])]), (16, .node [(27, .node [])]), (22, .hole 0)]
theorem tree2394 : Closed state2394 := by
  apply closeTree state2394 [state2392] cert2394
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2392
  · decide
def state2408 := stateFrom [7, 29, 2, 1, 0] 4567599138 2885681364
def cert2408 : SearchTree := .node [(24, .hole 0), (30, .node [(22, .node [(21, .node [])])])]
theorem tree2408 : Closed state2408 := by
  apply closeTree state2408 [state2394] cert2408
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2394
  · decide
def state2461 := stateFrom [30, 13, 29, 2, 1, 0] 4567795746 3895472220
def cert2461 : SearchTree := .node [(11, .node [(27, .node [])]), (22, .node [])]
theorem tree2461 : Closed state2461 := by
  apply closeTree state2461 [] cert2461
  · simp
  · decide
def state2462 := stateFrom [13, 29, 2, 1, 0] 4567795746 2821730388
def cert2462 : SearchTree := .node [(24, .node [(11, .node [(27, .node [])]), (16, .node []), (22, .node [(27, .node [])])]), (30, .hole 0)]
theorem tree2462 : Closed state2462 := by
  apply closeTree state2462 [state2461] cert2462
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2461
  · decide
def state2477 := stateFrom [24, 29, 2, 1, 0] 4567599138 2843739732
def cert2477 : SearchTree := .node []
theorem tree2477 : Closed state2477 := by
  apply closeTree state2477 [] cert2477
  · simp
  · decide
def state2478 := stateFrom [26, 29, 2, 1, 0] 5653922346 2919236052
def cert2478 : SearchTree := .node []
theorem tree2478 : Closed state2478 := by
  apply closeTree state2478 [] cert2478
  · simp
  · decide
def state2479 := stateFrom [30, 29, 2, 1, 0] 4563402786 3892314204
def cert2479 : SearchTree := .node []
theorem tree2479 : Closed state2479 := by
  apply closeTree state2479 [] cert2479
  · simp
  · decide
def state2480 := stateFrom [29, 2, 1, 0] 4563402786 2818572372
def cert2480 : SearchTree := .node [(3, .node []), (7, .hole 0), (9, .node []), (11, .node []), (12, .node []), (13, .hole 1), (16, .node []), (19, .node []), (20, .node []), (22, .node []), (24, .hole 2), (26, .hole 3), (30, .hole 4)]
theorem tree2480 : Closed state2480 := by
  apply closeTree state2480 [state2408, state2462, state2477, state2478, state2479] cert2480
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree2408
    · exact tree2462
    · exact tree2477
    · exact tree2478
    · exact tree2479
  · decide
def state2556 := stateFrom [26, 30, 2, 1, 0] 4848615954 3590324652
def cert2556 : SearchTree := .node []
theorem tree2556 : Closed state2556 := by
  apply closeTree state2556 [] cert2556
  · simp
  · decide
def state2557 := stateFrom [31, 30, 2, 1, 0] 4831838226 3489660972
def cert2557 : SearchTree := .node []
theorem tree2557 : Closed state2557 := by
  apply closeTree state2557 [] cert2557
  · simp
  · decide
def state2558 := stateFrom [30, 2, 1, 0] 4831838226 3489660972
def cert2558 : SearchTree := .node [(3, .node []), (6, .node [(31, .node [])]), (8, .node []), (11, .node []), (13, .node []), (14, .node []), (16, .node []), (26, .hole 0), (31, .hole 1)]
theorem tree2558 : Closed state2558 := by
  apply closeTree state2558 [state2556, state2557] cert2558
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree2556
    · exact tree2557
  · decide
def state2628 := stateFrom [19, 31, 2, 1, 0] 5371006986 2685190164
def cert2628 : SearchTree := .node []
theorem tree2628 : Closed state2628 := by
  apply closeTree state2628 [] cert2628
  · simp
  · decide
def state2632 := stateFrom [20, 31, 2, 1, 0] 5373200394 2685952020
def cert2632 : SearchTree := .node []
theorem tree2632 : Closed state2632 := by
  apply closeTree state2632 [] cert2632
  · simp
  · decide
def state2636 := stateFrom [24, 31, 2, 1, 0] 5440014474 2709521940
def cert2636 : SearchTree := .node []
theorem tree2636 : Closed state2636 := by
  apply closeTree state2636 [] cert2636
  · simp
  · decide
def state2638 := stateFrom [26, 31, 2, 1, 0] 5653922346 2785018260
def cert2638 : SearchTree := .node []
theorem tree2638 : Closed state2638 := by
  apply closeTree state2638 [] cert2638
  · simp
  · decide
def state2639 := stateFrom [28, 31, 2, 1, 0] 5435818122 3087007860
def cert2639 : SearchTree := .node []
theorem tree2639 : Closed state2639 := by
  apply closeTree state2639 [] cert2639
  · simp
  · decide
def state2640 := stateFrom [31, 2, 1, 0] 5368709130 2684354580
def cert2640 : SearchTree := .node [(5, .node []), (7, .node []), (8, .node []), (9, .node []), (13, .node []), (14, .node []), (15, .node []), (17, .node []), (19, .hole 0), (20, .hole 1), (24, .hole 2), (26, .hole 3), (28, .hole 4)]
theorem tree2640 : Closed state2640 := by
  apply closeTree state2640 [state2628, state2632, state2636, state2638, state2639] cert2640
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree2628
    · exact tree2632
    · exact tree2636
    · exact tree2638
    · exact tree2639
  · decide
def state2641 := stateFrom [2, 1, 0] 4294967298 2147483652
def cert2641 : SearchTree := .node [(4, .hole 0), (5, .hole 1), (6, .hole 2), (7, .hole 3), (8, .hole 4), (9, .hole 5), (10, .hole 6), (11, .hole 7), (12, .hole 8), (13, .hole 9), (14, .hole 10), (15, .hole 11), (16, .hole 12), (19, .hole 13), (20, .hole 14), (21, .hole 15), (22, .hole 16), (23, .hole 17), (24, .hole 18), (25, .hole 19), (26, .hole 20), (27, .hole 21), (28, .hole 22), (29, .hole 23), (30, .hole 24), (31, .hole 25)]
theorem tree2641 : Closed state2641 := by
  apply closeTree state2641 [state140, state209, state294, state438, state674, state773, state900, state1019, state1105, state1154, state1266, state1337, state1419, state1475, state1559, state1679, state1759, state1844, state1892, state2030, state2146, state2237, state2351, state2480, state2558, state2640] cert2641
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree140
    · exact tree209
    · exact tree294
    · exact tree438
    · exact tree674
    · exact tree773
    · exact tree900
    · exact tree1019
    · exact tree1105
    · exact tree1154
    · exact tree1266
    · exact tree1337
    · exact tree1419
    · exact tree1475
    · exact tree1559
    · exact tree1679
    · exact tree1759
    · exact tree1844
    · exact tree1892
    · exact tree2030
    · exact tree2146
    · exact tree2237
    · exact tree2351
    · exact tree2480
    · exact tree2558
    · exact tree2640
  · decide
end E34C.Sorted33

namespace E34C.Sorted33
set_option maxRecDepth 10000
def state2677 := stateFrom [8, 7, 6, 3, 1, 0] 7247757366 1308623304
def cert2677 : SearchTree := .node [(28, .node [(23, .node [(26, .node [])]), (24, .node [(27, .node [(25, .node [])])]), (26, .node []), (27, .node [])])]
theorem tree2677 : Closed state2677 := by
  apply closeTree state2677 [] cert2677
  · simp
  · decide
def state2690 := stateFrom [7, 6, 3, 1, 0] 7247757366 1275068616
def cert2690 : SearchTree := .node [(8, .hole 0)]
theorem tree2690 : Closed state2690 := by
  apply closeTree state2690 [state2677] cert2690
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2677
  · decide
def state2729 := stateFrom [6, 3, 1, 0] 6710886438 1207959624
def cert2729 : SearchTree := .node [(4, .node []), (7, .hole 0), (8, .node []), (10, .node []), (11, .node []), (21, .node [])]
theorem tree2729 : Closed state2729 := by
  apply closeTree state2729 [state2690] cert2729
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2690
  · decide
def state2826 := stateFrom [8, 3, 1, 0] 6509559942 1375732008
def cert2826 : SearchTree := .node [(9, .node [(10, .node [(31, .node [])])]), (10, .node []), (22, .node [])]
theorem tree2826 : Closed state2826 := by
  apply closeTree state2826 [] cert2826
  · simp
  · decide
def state2872 := stateFrom [10, 9, 3, 1, 0] 6543114630 1233126984
def cert2872 : SearchTree := .node [(11, .node [(25, .node [(24, .node [])])])]
theorem tree2872 : Closed state2872 := by
  apply closeTree state2872 [] cert2872
  · simp
  · decide
def state2890 := stateFrom [9, 3, 1, 0] 6476005638 1224737352
def cert2890 : SearchTree := .node [(4, .node []), (7, .node [(11, .node [(29, .node [(27, .node [])]), (31, .node [(27, .node [])])])]), (10, .hole 0), (11, .node [])]
theorem tree2890 : Closed state2890 := by
  apply closeTree state2890 [state2872] cert2890
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2872
  · decide
def state2945 := stateFrom [19, 10, 3, 1, 0] 6459425286 1150076040
def cert2945 : SearchTree := .node [(27, .node [])]
theorem tree2945 : Closed state2945 := by
  apply closeTree state2945 [] cert2945
  · simp
  · decide
def state2950 := stateFrom [27, 10, 3, 1, 0] 6459425286 1283458248
def cert2950 : SearchTree := .node []
theorem tree2950 : Closed state2950 := by
  apply closeTree state2950 [] cert2950
  · simp
  · decide
def state2953 := stateFrom [10, 3, 1, 0] 6459228678 1149240456
def cert2953 : SearchTree := .node [(4, .node []), (8, .node []), (11, .node [(12, .node []), (19, .node []), (27, .node [])]), (12, .node []), (19, .hole 0), (23, .node []), (27, .hole 1)]
theorem tree2953 : Closed state2953 := by
  apply closeTree state2953 [state2945, state2950] cert2953
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree2945
    · exact tree2950
  · decide
def state3007 := stateFrom [11, 3, 1, 0] 6450840582 1111492872
def cert3007 : SearchTree := .node [(4, .node []), (5, .node []), (7, .node []), (12, .node [(13, .node [])]), (13, .node [])]
theorem tree3007 : Closed state3007 := by
  apply closeTree state3007 [] cert3007
  · simp
  · decide
def state3060 := stateFrom [13, 12, 3, 1, 0] 6455036934 1093677576
def cert3060 : SearchTree := .node [(14, .node [(31, .node [(9, .node [(21, .node [])]), (20, .node []), (21, .node [])])])]
theorem tree3060 : Closed state3060 := by
  apply closeTree state3060 [] cert3060
  · simp
  · decide
def state3077 := stateFrom [12, 3, 1, 0] 6446647302 1092620808
def cert3077 : SearchTree := .node [(4, .node []), (5, .node []), (10, .node []), (13, .hole 0), (14, .node []), (25, .node [])]
theorem tree3077 : Closed state3077 := by
  apply closeTree state3077 [state3060] cert3077
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3060
  · decide
def state3146 := stateFrom [25, 14, 13, 3, 1, 0] 6448748550 1134061320
def cert3146 : SearchTree := .node [(21, .node [(9, .node []), (10, .node [(20, .node [])]), (20, .node [])]), (31, .node [(10, .node [])])]
theorem tree3146 : Closed state3146 := by
  apply closeTree state3146 [] cert3146
  · simp
  · decide
def state3149 := stateFrom [14, 13, 3, 1, 0] 6448748550 1083728904
def cert3149 : SearchTree := .node [(15, .node [(21, .node [(10, .node [(20, .node [])]), (20, .node [])])]), (25, .hole 0)]
theorem tree3149 : Closed state3149 := by
  apply closeTree state3149 [state3146] cert3149
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3146
  · decide
def state3191 := stateFrom [31, 25, 24, 13, 3, 1, 0] 6448748550 1603577832
def cert3191 : SearchTree := .node [(9, .node []), (10, .node [(20, .node [])]), (20, .node []), (30, .node [])]
theorem tree3191 : Closed state3191 := by
  apply closeTree state3191 [] cert3191
  · simp
  · decide
def state3192 := stateFrom [25, 24, 13, 3, 1, 0] 6448748550 1133520648
def cert3192 : SearchTree := .node [(21, .node [(9, .node []), (10, .node [(20, .node [])]), (20, .node [])]), (31, .hole 0)]
theorem tree3192 : Closed state3192 := by
  apply closeTree state3192 [state3191] cert3192
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3191
  · decide
def state3195 := stateFrom [24, 13, 3, 1, 0] 6448748550 1099965960
def cert3195 : SearchTree := .node [(25, .hole 0)]
theorem tree3195 : Closed state3195 := by
  apply closeTree state3195 [state3192] cert3195
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3192
  · decide
def state3202 := stateFrom [13, 3, 1, 0] 6444552198 1083188232
def cert3202 : SearchTree := .node [(4, .node []), (5, .node []), (11, .node []), (14, .hole 0), (15, .node []), (24, .hole 1), (25, .node [])]
theorem tree3202 : Closed state3202 := by
  apply closeTree state3202 [state3149, state3195] cert3202
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree3149
    · exact tree3195
  · decide
def state3246 := stateFrom [16, 14, 3, 1, 0] 6443507718 1078970376
def cert3246 : SearchTree := .node []
theorem tree3246 : Closed state3246 := by
  apply closeTree state3246 [] cert3246
  · simp
  · decide
def state3251 := stateFrom [23, 14, 3, 1, 0] 6460285446 1086868488
def cert3251 : SearchTree := .node []
theorem tree3251 : Closed state3251 := by
  apply closeTree state3251 [] cert3251
  · simp
  · decide
def state3253 := stateFrom [26, 14, 3, 1, 0] 6453998598 1179142536
def cert3253 : SearchTree := .node []
theorem tree3253 : Closed state3253 := by
  apply closeTree state3253 [] cert3253
  · simp
  · decide
def state3257 := stateFrom [14, 3, 1, 0] 6443507718 1078478856
def cert3257 : SearchTree := .node [(4, .node []), (5, .node []), (12, .node []), (15, .node [(16, .node [(20, .node [(7, .node []), (19, .node [])])])]), (16, .hole 0), (23, .hole 1), (26, .hole 2)]
theorem tree3257 : Closed state3257 := by
  apply closeTree state3257 [state3246, state3251, state3253] cert3257
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree3246
    · exact tree3251
    · exact tree3253
  · decide
def state3302 := stateFrom [15, 3, 1, 0] 6442991622 1076137992
def cert3302 : SearchTree := .node [(4, .node []), (13, .node []), (16, .node [(17, .node [])]), (17, .node []), (22, .node []), (29, .node [])]
theorem tree3302 : Closed state3302 := by
  apply closeTree state3302 [] cert3302
  · simp
  · decide
def state3346 := stateFrom [16, 3, 1, 0] 6442745862 1074995208
def cert3346 : SearchTree := .node [(4, .node []), (5, .node []), (14, .node []), (17, .node []), (21, .node [])]
theorem tree3346 : Closed state3346 := by
  apply closeTree state3346 [] cert3346
  · simp
  · decide
end E34C.Sorted33
