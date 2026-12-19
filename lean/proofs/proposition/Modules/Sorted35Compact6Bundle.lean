import Sorted35Compact4Bundle

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state2960 := stateFrom [21, 2, 1, 0] 17180950530 8592637956
def cert2960 : SearchTree := .node [(3, .node []), (6, .node []), (8, .node []), (9, .node []), (10, .node []), (12, .hole 0), (14, .node []), (17, .hole 1), (22, .node []), (24, .node []), (25, .hole 2), (26, .hole 3), (27, .hole 4), (29, .hole 5), (30, .hole 6), (31, .hole 7), (32, .hole 8), (33, .hole 9)]
theorem tree2960 : Closed state2960 := by
  apply closeTree state2960 [state2898, state2931, state2946, state2950, state2953, state2955, state2956, state2957, state2958, state2959] cert2960
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2898
    · exact tree2931
    · exact tree2946
    · exact tree2950
    · exact tree2953
    · exact tree2955
    · exact tree2956
    · exact tree2957
    · exact tree2958
    · exact tree2959
  · decide
def state3007 := stateFrom [6, 22, 2, 1, 0] 19330056210 10205831268
def cert3007 : SearchTree := .node []
theorem tree3007 : Closed state3007 := by
  apply closeTree state3007 [] cert3007
  · simp
  · decide
def state3017 := stateFrom [8, 22, 2, 1, 0] 17718853698 8997872004
def cert3017 : SearchTree := .node []
theorem tree3017 : Closed state3017 := by
  apply closeTree state3017 [] cert3017
  · simp
  · decide
def state3022 := stateFrom [10, 22, 2, 1, 0] 17324593410 8695883268
def cert3022 : SearchTree := .node []
theorem tree3022 : Closed state3022 := by
  apply closeTree state3022 [] cert3022
  · simp
  · decide
def state3028 := stateFrom [12, 22, 2, 1, 0] 17215538178 8620390404
def cert3028 : SearchTree := .node []
theorem tree3028 : Closed state3028 := by
  apply closeTree state3028 [] cert3028
  · simp
  · decide
def state3035 := stateFrom [13, 22, 2, 1, 0] 17265871362 8603611140
def cert3035 : SearchTree := .node []
theorem tree3035 : Closed state3035 := by
  apply closeTree state3035 [] cert3035
  · simp
  · decide
def state3065 := stateFrom [27, 23, 16, 22, 2, 1, 0] 18121507266 11942870580
def cert3065 : SearchTree := .node [(13, .node []), (20, .node [])]
theorem tree3065 : Closed state3065 := by
  apply closeTree state3065 [] cert3065
  · simp
  · decide
def state3077 := stateFrom [34, 23, 16, 22, 2, 1, 0] 17987289282 12916340748
def cert3077 : SearchTree := .node [(13, .node []), (20, .node []), (27, .node [])]
theorem tree3077 : Closed state3077 := by
  apply closeTree state3077 [] cert3077
  · simp
  · decide
def state3078 := stateFrom [23, 16, 22, 2, 1, 0] 17987289282 8604200964
def cert3078 : SearchTree := .node [(6, .node [(13, .node []), (20, .node []), (27, .node [])]), (14, .node [(13, .node []), (20, .node [])]), (27, .hole 0), (34, .hole 1)]
theorem tree3078 : Closed state3078 := by
  apply closeTree state3078 [state3065, state3077] cert3078
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree3065
    · exact tree3077
  · decide
def state3083 := stateFrom [16, 22, 2, 1, 0] 17718853698 8595808260
def cert3083 : SearchTree := .node [(23, .hole 0)]
theorem tree3083 : Closed state3083 := by
  apply closeTree state3083 [state3078] cert3083
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3078
  · decide
def state3089 := stateFrom [18, 22, 2, 1, 0] 19330056210 8595611652
def cert3089 : SearchTree := .node []
theorem tree3089 : Closed state3089 := by
  apply closeTree state3089 [] cert3089
  · simp
  · decide
def state3121 := stateFrom [27, 30, 23, 22, 2, 1, 0] 17584636290 16757339772
def cert3121 : SearchTree := .node [(6, .node []), (13, .node [(19, .node []), (26, .node [])]), (19, .node []), (20, .node [(26, .node [])]), (26, .node [])]
theorem tree3121 : Closed state3121 := by
  apply closeTree state3121 [] cert3121
  · simp
  · decide
def state3137 := stateFrom [30, 23, 22, 2, 1, 0] 17584636290 10214223972
def cert3137 : SearchTree := .node [(7, .node [(6, .node [])]), (27, .hole 0), (34, .node [(6, .node []), (13, .node []), (20, .node [])])]
theorem tree3137 : Closed state3137 := by
  apply closeTree state3137 [state3121] cert3137
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3121
  · decide
def state3141 := stateFrom [23, 22, 2, 1, 0] 17181982722 8603611140
def cert3141 : SearchTree := .node [(30, .hole 0)]
theorem tree3141 : Closed state3141 := by
  apply closeTree state3141 [state3137] cert3141
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3137
  · decide
def state3144 := stateFrom [25, 22, 2, 1, 0] 21485342730 8645553156
def cert3144 : SearchTree := .node []
theorem tree3144 : Closed state3144 := by
  apply closeTree state3144 [] cert3144
  · simp
  · decide
def state3147 := stateFrom [26, 22, 2, 1, 0] 19346245650 8695883268
def cert3147 : SearchTree := .node []
theorem tree3147 : Closed state3147 := by
  apply closeTree state3147 [] cert3147
  · simp
  · decide
def state3150 := stateFrom [27, 22, 2, 1, 0] 18289280034 8796545796
def cert3150 : SearchTree := .node []
theorem tree3150 : Closed state3150 := by
  apply closeTree state3150 [] cert3150
  · simp
  · decide
def state3153 := stateFrom [28, 22, 2, 1, 0] 17785963074 8997872004
def cert3153 : SearchTree := .node []
theorem tree3153 : Closed state3153 := by
  apply closeTree state3153 [] cert3153
  · simp
  · decide
def state3154 := stateFrom [30, 22, 2, 1, 0] 17584636290 10205831268
def cert3154 : SearchTree := .node []
theorem tree3154 : Closed state3154 := by
  apply closeTree state3154 [] cert3154
  · simp
  · decide
def state3156 := stateFrom [32, 22, 2, 1, 0] 18289280034 15037669404
def cert3156 : SearchTree := .node []
theorem tree3156 : Closed state3156 := by
  apply closeTree state3156 [] cert3156
  · simp
  · decide
def state3158 := stateFrom [22, 2, 1, 0] 17181982722 8595218436
def cert3158 : SearchTree := .node [(3, .node []), (5, .node [(23, .node [(17, .node [(31, .node [])]), (32, .node [(11, .node []), (29, .node [])])])]), (6, .hole 0), (8, .hole 1), (10, .hole 2), (12, .hole 3), (13, .hole 4), (16, .hole 5), (18, .hole 6), (23, .hole 7), (25, .hole 8), (26, .hole 9), (27, .hole 10), (28, .hole 11), (30, .hole 12), (32, .hole 13)]
theorem tree3158 : Closed state3158 := by
  apply closeTree state3158 [state3007, state3017, state3022, state3028, state3035, state3083, state3089, state3141, state3144, state3147, state3150, state3153, state3154, state3156] cert3158
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3007
    · exact tree3017
    · exact tree3022
    · exact tree3028
    · exact tree3035
    · exact tree3083
    · exact tree3089
    · exact tree3141
    · exact tree3144
    · exact tree3147
    · exact tree3150
    · exact tree3153
    · exact tree3154
    · exact tree3156
  · decide
def state3238 := stateFrom [10, 23, 2, 1, 0] 17318289666 8701105668
def cert3238 : SearchTree := .node [(15, .node [(8, .node [(21, .node [])]), (27, .node [(19, .node [])]), (30, .node [(17, .node [])])])]
theorem tree3238 : Closed state3238 := by
  apply closeTree state3238 [] cert3238
  · simp
  · decide
def state3270 := stateFrom [34, 24, 15, 23, 2, 1, 0] 17385399042 12947414028
def cert3270 : SearchTree := .node [(12, .node []), (21, .node [])]
theorem tree3270 : Closed state3270 := by
  apply closeTree state3270 [] cert3270
  · simp
  · decide
def state3271 := stateFrom [24, 15, 23, 2, 1, 0] 17385399042 8618301444
def cert3271 : SearchTree := .node [(8, .node [(17, .node []), (21, .node []), (30, .node [])]), (26, .node [(17, .node []), (18, .node [])]), (34, .hole 0)]
theorem tree3271 : Closed state3271 := by
  apply closeTree state3271 [state3270] cert3271
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3270
  · decide
def state3276 := stateFrom [15, 23, 2, 1, 0] 17318289666 8601522180
def cert3276 : SearchTree := .node [(24, .hole 0)]
theorem tree3276 : Closed state3276 := by
  apply closeTree state3276 [state3271] cert3276
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3271
  · decide
def state3286 := stateFrom [18, 23, 2, 1, 0] 18258403362 8600834052
def cert3286 : SearchTree := .node []
theorem tree3286 : Closed state3286 := by
  apply closeTree state3286 [] cert3286
  · simp
  · decide
def state3292 := stateFrom [20, 23, 2, 1, 0] 21479432202 8602112004
def cert3292 : SearchTree := .node []
theorem tree3292 : Closed state3292 := by
  apply closeTree state3292 [] cert3292
  · simp
  · decide
def state3298 := stateFrom [24, 23, 2, 1, 0] 17184071682 8617220100
def cert3298 : SearchTree := .node []
theorem tree3298 : Closed state3298 := by
  apply closeTree state3298 [] cert3298
  · simp
  · decide
def state3300 := stateFrom [26, 23, 2, 1, 0] 21495818250 8701105668
def cert3300 : SearchTree := .node []
theorem tree3300 : Closed state3300 := by
  apply closeTree state3300 [] cert3300
  · simp
  · decide
def state3303 := stateFrom [27, 23, 2, 1, 0] 19365110802 8801768196
def cert3303 : SearchTree := .node []
theorem tree3303 : Closed state3303 := by
  apply closeTree state3303 [] cert3303
  · simp
  · decide
def state3305 := stateFrom [28, 23, 2, 1, 0] 18324922914 9003094404
def cert3305 : SearchTree := .node []
theorem tree3305 : Closed state3305 := by
  apply closeTree state3305 [] cert3305
  · simp
  · decide
def state3306 := stateFrom [30, 23, 2, 1, 0] 17452507266 10211053668
def cert3306 : SearchTree := .node []
theorem tree3306 : Closed state3306 := by
  apply closeTree state3306 [] cert3306
  · simp
  · decide
def state3307 := stateFrom [31, 23, 2, 1, 0] 17855160642 11821666356
def cert3307 : SearchTree := .node []
theorem tree3307 : Closed state3307 := by
  apply closeTree state3307 [] cert3307
  · simp
  · decide
def state3308 := stateFrom [32, 23, 2, 1, 0] 18324922914 15042891804
def cert3308 : SearchTree := .node []
theorem tree3308 : Closed state3308 := by
  apply closeTree state3308 [] cert3308
  · simp
  · decide
def state3309 := stateFrom [33, 23, 2, 1, 0] 19365110802 12895408140
def cert3309 : SearchTree := .node []
theorem tree3309 : Closed state3309 := by
  apply closeTree state3309 [] cert3309
  · simp
  · decide
def state3310 := stateFrom [23, 2, 1, 0] 17184071682 8600440836
def cert3310 : SearchTree := .node [(3, .node []), (5, .node []), (6, .node [(24, .node [(31, .node [(9, .node [])])])]), (8, .node []), (10, .hole 0), (15, .hole 1), (17, .node []), (18, .hole 2), (20, .hole 3), (24, .hole 4), (26, .hole 5), (27, .hole 6), (28, .hole 7), (30, .hole 8), (31, .hole 9), (32, .hole 10), (33, .hole 11)]
theorem tree3310 : Closed state3310 := by
  apply closeTree state3310 [state3238, state3276, state3286, state3292, state3298, state3300, state3303, state3305, state3306, state3307, state3308, state3309] cert3310
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3238
    · exact tree3276
    · exact tree3286
    · exact tree3292
    · exact tree3298
    · exact tree3300
    · exact tree3303
    · exact tree3305
    · exact tree3306
    · exact tree3307
    · exact tree3308
    · exact tree3309
  · decide
def state3390 := stateFrom [7, 24, 2, 1, 0] 18262396962 9416222916
def cert3390 : SearchTree := .node [(25, .node [(5, .node [(22, .node [])]), (17, .node [(22, .node [])]), (34, .node [(11, .node [])])])]
theorem tree3390 : Closed state3390 := by
  apply closeTree state3390 [] cert3390
  · simp
  · decide
def state3402 := stateFrom [8, 24, 2, 1, 0] 17725722690 9013569924
def cert3402 : SearchTree := .node [(25, .node [])]
theorem tree3402 : Closed state3402 := by
  apply closeTree state3402 [] cert3402
  · simp
  · decide
def state3406 := stateFrom [9, 24, 2, 1, 0] 17457778818 8812243716
def cert3406 : SearchTree := .node []
theorem tree3406 : Closed state3406 := by
  apply closeTree state3406 [] cert3406
  · simp
  · decide
def state3413 := stateFrom [10, 24, 2, 1, 0] 17324593410 8711581188
def cert3413 : SearchTree := .node []
theorem tree3413 : Closed state3413 := by
  apply closeTree state3413 [] cert3413
  · simp
  · decide
def state3422 := stateFrom [14, 24, 2, 1, 0] 17221817346 8613029892
def cert3422 : SearchTree := .node []
theorem tree3422 : Closed state3422 := by
  apply closeTree state3422 [] cert3422
  · simp
  · decide
def state3426 := stateFrom [16, 24, 2, 1, 0] 17324593410 8612587524
def cert3426 : SearchTree := .node []
theorem tree3426 : Closed state3426 := by
  apply closeTree state3426 [] cert3426
  · simp
  · decide
def state3433 := stateFrom [18, 24, 2, 1, 0] 17725722690 8611309572
def cert3433 : SearchTree := .node []
theorem tree3433 : Closed state3433 := by
  apply closeTree state3433 [] cert3433
  · simp
  · decide
def state3437 := stateFrom [20, 24, 2, 1, 0] 19336138770 8612587524
def cert3437 : SearchTree := .node []
theorem tree3437 : Closed state3437 := by
  apply closeTree state3437 [] cert3437
  · simp
  · decide
def state3442 := stateFrom [21, 24, 2, 1, 0] 21483819018 8614111236
def cert3442 : SearchTree := .node []
theorem tree3442 : Closed state3442 := by
  apply closeTree state3442 [] cert3442
  · simp
  · decide
def state3469 := stateFrom [25, 24, 2, 1, 0] 17188261890 8644471812
def cert3469 : SearchTree := .node [(31, .node [(6, .node [(5, .node [])]), (28, .node [(22, .node [])])])]
theorem tree3469 : Closed state3469 := by
  apply closeTree state3469 [] cert3469
  · simp
  · decide
def state3470 := stateFrom [27, 24, 2, 1, 0] 21516784650 8812243716
def cert3470 : SearchTree := .node []
theorem tree3470 : Closed state3470 := by
  apply closeTree state3470 [] cert3470
  · simp
  · decide
def state3473 := stateFrom [29, 24, 2, 1, 0] 18396221730 9416222916
def cert3473 : SearchTree := .node []
theorem tree3473 : Closed state3473 := by
  apply closeTree state3473 [] cert3473
  · simp
  · decide
def state3474 := stateFrom [31, 24, 2, 1, 0] 17993568450 11832141876
def cert3474 : SearchTree := .node []
theorem tree3474 : Closed state3474 := by
  apply closeTree state3474 [] cert3474
  · simp
  · decide
end E34C.Sorted35

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state3475 := stateFrom [32, 24, 2, 1, 0] 18396221730 15053367324
def cert3475 : SearchTree := .node []
theorem tree3475 : Closed state3475 := by
  apply closeTree state3475 [] cert3475
  · simp
  · decide
def state3477 := stateFrom [24, 2, 1, 0] 17188261890 8610916356
def cert3477 : SearchTree := .node [(3, .node []), (5, .node [(21, .node [(16, .node [(15, .node [])]), (19, .node []), (32, .node [])])]), (6, .node []), (7, .hole 0), (8, .hole 1), (9, .hole 2), (10, .hole 3), (14, .hole 4), (16, .hole 5), (18, .hole 6), (20, .hole 7), (21, .hole 8), (25, .hole 9), (27, .hole 10), (29, .hole 11), (31, .hole 12), (32, .hole 13)]
theorem tree3477 : Closed state3477 := by
  apply closeTree state3477 [state3390, state3402, state3406, state3413, state3422, state3426, state3433, state3437, state3442, state3469, state3470, state3473, state3474, state3475] cert3477
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3390
    · exact tree3402
    · exact tree3406
    · exact tree3413
    · exact tree3422
    · exact tree3426
    · exact tree3433
    · exact tree3437
    · exact tree3442
    · exact tree3469
    · exact tree3470
    · exact tree3473
    · exact tree3474
    · exact tree3475
  · decide
def state3536 := stateFrom [8, 25, 2, 1, 0] 17733912642 9034536324
def cert3536 : SearchTree := .node [(26, .node [(6, .node [(23, .node [])]), (17, .node []), (29, .node [(23, .node [])])])]
theorem tree3536 : Closed state3536 := by
  apply closeTree state3536 [] cert3536
  · simp
  · decide
def state3563 := stateFrom [26, 25, 2, 1, 0] 17196648450 8698992132
def cert3563 : SearchTree := .node []
theorem tree3563 : Closed state3563 := by
  apply closeTree state3563 [] cert3563
  · simp
  · decide
def state3565 := stateFrom [28, 25, 2, 1, 0] 21558725130 9034536324
def cert3565 : SearchTree := .node []
theorem tree3565 : Closed state3565 := by
  apply closeTree state3565 [] cert3565
  · simp
  · decide
def state3567 := stateFrom [31, 25, 2, 1, 0] 17733519426 11853108276
def cert3567 : SearchTree := .node []
theorem tree3567 : Closed state3567 := by
  apply closeTree state3567 [] cert3567
  · simp
  · decide
def state3569 := stateFrom [33, 25, 2, 1, 0] 19478350098 12926850060
def cert3569 : SearchTree := .node []
theorem tree3569 : Closed state3569 := by
  apply closeTree state3569 [] cert3569
  · simp
  · decide
def state3570 := stateFrom [25, 2, 1, 0] 17196648450 8631882756
def cert3570 : SearchTree := .node [(3, .node [(16, .node [])]), (5, .node []), (7, .node []), (8, .hole 0), (16, .node []), (18, .node []), (20, .node []), (22, .node []), (26, .hole 1), (28, .hole 2), (31, .hole 3), (33, .hole 4)]
theorem tree3570 : Closed state3570 := by
  apply closeTree state3570 [state3536, state3563, state3565, state3567, state3569] cert3570
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree3536
    · exact tree3563
    · exact tree3565
    · exact tree3567
    · exact tree3569
  · decide
def state3641 := stateFrom [9, 26, 2, 1, 0] 17482253442 8808041220
def cert3641 : SearchTree := .node [(27, .node [(7, .node [(24, .node [])])])]
theorem tree3641 : Closed state3641 := by
  apply closeTree state3641 [] cert3641
  · simp
  · decide
def state3679 := stateFrom [12, 26, 2, 1, 0] 17215538178 8682215940
def cert3679 : SearchTree := .node [(27, .node [(14, .node [(4, .node []), (24, .node [])]), (20, .node [(30, .node [])]), (34, .node [(24, .node [])])])]
theorem tree3679 : Closed state3679 := by
  apply closeTree state3679 [] cert3679
  · simp
  · decide
def state3694 := stateFrom [16, 26, 2, 1, 0] 17215538178 8675494404
def cert3694 : SearchTree := .node []
theorem tree3694 : Closed state3694 := by
  apply closeTree state3694 [] cert3694
  · simp
  · decide
def state3701 := stateFrom [18, 26, 2, 1, 0] 17348232450 8674216452
def cert3701 : SearchTree := .node []
theorem tree3701 : Closed state3701 := by
  apply closeTree state3701 [] cert3701
  · simp
  · decide
def state3706 := stateFrom [20, 26, 2, 1, 0] 17750688834 8675494404
def cert3706 : SearchTree := .node []
theorem tree3706 : Closed state3706 := by
  apply closeTree state3706 [] cert3706
  · simp
  · decide
def state3710 := stateFrom [21, 26, 2, 1, 0] 18287756322 8677018116
def cert3710 : SearchTree := .node []
theorem tree3710 : Closed state3710 := by
  apply closeTree state3710 [] cert3710
  · simp
  · decide
def state3713 := stateFrom [22, 26, 2, 1, 0] 19361989650 8680139268
def cert3713 : SearchTree := .node []
theorem tree3713 : Closed state3713 := by
  apply closeTree state3713 [] cert3713
  · simp
  · decide
def state3716 := stateFrom [23, 26, 2, 1, 0] 21510505482 8686418436
def cert3716 : SearchTree := .node []
theorem tree3716 : Closed state3716 := by
  apply closeTree state3716 [] cert3716
  · simp
  · decide
def state3737 := stateFrom [10, 32, 27, 26, 2, 1, 0] 18824037474 15255677724
def cert3737 : SearchTree := .node [(4, .node [(15, .node [])]), (9, .node []), (15, .node [])]
theorem tree3737 : Closed state3737 := by
  apply closeTree state3737 [] cert3737
  · simp
  · decide
def state3754 := stateFrom [32, 27, 26, 2, 1, 0] 18824037474 15250492188
def cert3754 : SearchTree := .node [(5, .node [(4, .node [(15, .node [])]), (15, .node [])]), (10, .hole 0), (15, .node []), (34, .node [(4, .node [])])]
theorem tree3754 : Closed state3754 := by
  apply closeTree state3754 [state3737] cert3754
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3737
  · decide
def state3756 := stateFrom [27, 26, 2, 1, 0] 17213424642 8808041220
def cert3756 : SearchTree := .node [(32, .hole 0)]
theorem tree3756 : Closed state3756 := by
  apply closeTree state3756 [state3754] cert3756
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3754
  · decide
def state3757 := stateFrom [29, 26, 2, 1, 0] 21642609930 9479129796
def cert3757 : SearchTree := .node []
theorem tree3757 : Closed state3757 := by
  apply closeTree state3757 [] cert3757
  · simp
  · decide
def state3759 := stateFrom [32, 26, 2, 1, 0] 18824037474 15116274204
def cert3759 : SearchTree := .node []
theorem tree3759 : Closed state3759 := by
  apply closeTree state3759 [] cert3759
  · simp
  · decide
def state3760 := stateFrom [33, 26, 2, 1, 0] 19629343890 12968790540
def cert3760 : SearchTree := .node []
theorem tree3760 : Closed state3760 := by
  apply closeTree state3760 [] cert3760
  · simp
  · decide
def state3761 := stateFrom [26, 2, 1, 0] 17213424642 8673823236
def cert3761 : SearchTree := .node [(3, .node [(16, .node [(34, .node [])])]), (5, .node []), (6, .node []), (7, .node []), (8, .node []), (9, .hole 0), (12, .hole 1), (14, .node []), (16, .hole 2), (18, .hole 3), (20, .hole 4), (21, .hole 5), (22, .hole 6), (23, .hole 7), (27, .hole 8), (29, .hole 9), (32, .hole 10), (33, .hole 11)]
theorem tree3761 : Closed state3761 := by
  apply closeTree state3761 [state3641, state3679, state3694, state3701, state3706, state3710, state3713, state3716, state3756, state3757, state3759, state3760] cert3761
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3641
    · exact tree3679
    · exact tree3694
    · exact tree3701
    · exact tree3706
    · exact tree3710
    · exact tree3713
    · exact tree3716
    · exact tree3756
    · exact tree3757
    · exact tree3759
    · exact tree3760
  · decide
def state3873 := stateFrom [34, 28, 11, 27, 2, 1, 0] 17247961602 13883153868
def cert3873 : SearchTree := .node [(15, .node [(25, .node [])]), (25, .node [(33, .node [(7, .node [])])]), (33, .node [])]
theorem tree3873 : Closed state3873 := by
  apply closeTree state3873 [] cert3873
  · simp
  · decide
def state3874 := stateFrom [28, 11, 27, 2, 1, 0] 17247961602 9042922884
def cert3874 : SearchTree := .node [(16, .node [(7, .node []), (15, .node [(25, .node [])]), (25, .node [(33, .node [])]), (33, .node [])]), (34, .hole 0)]
theorem tree3874 : Closed state3874 := by
  apply closeTree state3874 [state3873] cert3874
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3873
  · decide
def state3878 := stateFrom [11, 27, 2, 1, 0] 17247568386 8774487300
def cert3878 : SearchTree := .node [(18, .node [(7, .node []), (16, .node [(23, .node [])])]), (28, .hole 0)]
theorem tree3878 : Closed state3878 := by
  apply closeTree state3878 [state3874] cert3878
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3874
  · decide
def state3886 := stateFrom [13, 27, 2, 1, 0] 17265871362 8770303236
def cert3886 : SearchTree := .node []
theorem tree3886 : Closed state3886 := by
  apply closeTree state3886 [] cert3886
  · simp
  · decide
def state3912 := stateFrom [15, 27, 2, 1, 0] 17259573762 8760902916
def cert3912 : SearchTree := .node [(28, .node [(12, .node []), (22, .node [(31, .node [])]), (34, .node [])])]
theorem tree3912 : Closed state3912 := by
  apply closeTree state3912 [] cert3912
  · simp
  · decide
def state3918 := stateFrom [16, 27, 2, 1, 0] 17265871362 8759379204
def cert3918 : SearchTree := .node []
theorem tree3918 : Closed state3918 := by
  apply closeTree state3918 [] cert3918
  · simp
  · decide
def state3926 := stateFrom [18, 27, 2, 1, 0] 17247568386 8758101252
def cert3926 : SearchTree := .node []
theorem tree3926 : Closed state3926 := by
  apply closeTree state3926 [] cert3926
  · simp
  · decide
def state3931 := stateFrom [20, 27, 2, 1, 0] 17515807362 8759379204
def cert3931 : SearchTree := .node []
theorem tree3931 : Closed state3931 := by
  apply closeTree state3931 [] cert3931
  · simp
  · decide
def state3935 := stateFrom [22, 27, 2, 1, 0] 18321801762 8764024068
def cert3935 : SearchTree := .node []
theorem tree3935 : Closed state3935 := by
  apply closeTree state3935 [] cert3935
  · simp
  · decide
def state3938 := stateFrom [23, 27, 2, 1, 0] 19396575762 8770303236
def cert3938 : SearchTree := .node []
theorem tree3938 : Closed state3938 := by
  apply closeTree state3938 [] cert3938
  · simp
  · decide
def state3940 := stateFrom [24, 27, 2, 1, 0] 21546148362 8782880004
def cert3940 : SearchTree := .node []
theorem tree3940 : Closed state3940 := by
  apply closeTree state3940 [] cert3940
  · simp
  · decide
def state3942 := stateFrom [28, 27, 2, 1, 0] 17246978562 9026143620
def cert3942 : SearchTree := .node []
theorem tree3942 : Closed state3942 := by
  apply closeTree state3942 [] cert3942
  · simp
  · decide
def state3943 := stateFrom [30, 27, 2, 1, 0] 21810381450 10368320868
def cert3943 : SearchTree := .node []
theorem tree3943 : Closed state3943 := by
  apply closeTree state3943 [] cert3943
  · simp
  · decide
def state3944 := stateFrom [32, 27, 2, 1, 0] 18320720418 15200159004
def cert3944 : SearchTree := .node []
theorem tree3944 : Closed state3944 := by
  apply closeTree state3944 [] cert3944
  · simp
  · decide
def state3945 := stateFrom [33, 27, 2, 1, 0] 19931333202 13052675340
def cert3945 : SearchTree := .node []
theorem tree3945 : Closed state3945 := by
  apply closeTree state3945 [] cert3945
  · simp
  · decide
def state3946 := stateFrom [27, 2, 1, 0] 17246978562 8757708036
def cert3946 : SearchTree := .node [(3, .node [(15, .node [(22, .node []), (34, .node [])])]), (5, .node []), (6, .node []), (7, .node []), (8, .node []), (11, .hole 0), (13, .hole 1), (15, .hole 2), (16, .hole 3), (18, .hole 4), (20, .hole 5), (22, .hole 6), (23, .hole 7), (24, .hole 8), (28, .hole 9), (30, .hole 10), (32, .hole 11), (33, .hole 12)]
theorem tree3946 : Closed state3946 := by
  apply closeTree state3946 [state3878, state3886, state3912, state3918, state3926, state3931, state3935, state3938, state3940, state3942, state3943, state3944, state3945] cert3946
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3878
    · exact tree3886
    · exact tree3912
    · exact tree3918
    · exact tree3926
    · exact tree3931
    · exact tree3935
    · exact tree3938
    · exact tree3940
    · exact tree3942
    · exact tree3943
    · exact tree3944
    · exact tree3945
  · decide
def state3976 := stateFrom [17, 20, 3, 28, 2, 1, 0] 17348035842 13241010828
def cert3976 : SearchTree := .node [(7, .node [(16, .node [])]), (16, .node [])]
theorem tree3976 : Closed state3976 := by
  apply closeTree state3976 [] cert3976
  · simp
  · decide
end E34C.Sorted35
