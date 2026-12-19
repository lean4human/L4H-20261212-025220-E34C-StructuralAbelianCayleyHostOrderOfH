import Sorted8x4Compact2Bundle

namespace E34C.Sorted8x4
set_option maxRecDepth 10000
def state2800 := stateFrom [26, 22, 19, 1, 4, 0] 840992912 72238090
def cert2800 : SearchTree := .node [(7, .node [(3, .node []), (10, .node []), (14, .node [(24, .node [])]), (24, .node [])]), (21, .hole 0), (28, .hole 1)]
theorem tree2800 : Closed state2800 := by
  apply closeTree state2800 [state2792, state2799] cert2800
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree2792
    · exact tree2799
  · decide
def state2803 := stateFrom [22, 19, 1, 4, 0] 807436432 5128202
def cert2803 : SearchTree := .node [(26, .hole 0)]
theorem tree2803 : Closed state2803 := by
  apply closeTree state2803 [state2800] cert2803
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2800
  · decide
def state2844 := stateFrom [30, 26, 19, 1, 4, 0] 840992912 1145979978
def cert2844 : SearchTree := .node [(7, .node [(14, .node []), (18, .node [])]), (21, .node [(14, .node []), (18, .node [])]), (28, .node [(24, .node [])])]
theorem tree2844 : Closed state2844 := by
  apply closeTree state2844 [] cert2844
  · simp
  · decide
def state2845 := stateFrom [26, 19, 1, 4, 0] 840992912 72238090
def cert2845 : SearchTree := .node [(30, .hole 0)]
theorem tree2845 : Closed state2845 := by
  apply closeTree state2845 [state2844] cert2845
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2844
  · decide
def state2847 := stateFrom [30, 19, 1, 4, 0] 807436432 1141769290
def cert2847 : SearchTree := .node []
theorem tree2847 : Closed state2847 := by
  apply closeTree state2847 [] cert2847
  · simp
  · decide
def state2849 := stateFrom [19, 1, 4, 0] 807436432 917514
def cert2849 : SearchTree := .node [(5, .node [(12, .node []), (30, .node [])]), (12, .node [(23, .node [])]), (22, .hole 0), (23, .node [(30, .node [])]), (24, .node []), (26, .hole 1), (30, .hole 2)]
theorem tree2849 : Closed state2849 := by
  apply closeTree state2849 [state2803, state2845, state2847] cert2849
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree2803
    · exact tree2845
    · exact tree2847
  · decide
def state2895 := stateFrom [24, 20, 1, 4, 0] 939590288 26226954
def cert2895 : SearchTree := .node []
theorem tree2895 : Closed state2895 := by
  apply closeTree state2895 [] cert2895
  · simp
  · decide
def state2897 := stateFrom [25, 20, 1, 4, 0] 2969633200 45135882
def cert2897 : SearchTree := .node []
theorem tree2897 : Closed state2897 := by
  apply closeTree state2897 [] cert2897
  · simp
  · decide
def state2900 := stateFrom [27, 20, 1, 4, 0] 872481936 143667722
def cert2900 : SearchTree := .node []
theorem tree2900 : Closed state2900 := by
  apply closeTree state2900 [] cert2900
  · simp
  · decide
def state2902 := stateFrom [20, 1, 4, 0] 805372048 9449482
def cert2902 : SearchTree := .node [(5, .node []), (17, .node [(27, .node [(7, .node [(3, .node [])]), (10, .node []), (26, .node [(22, .node [])])])]), (24, .hole 0), (25, .hole 1), (27, .hole 2)]
theorem tree2902 : Closed state2902 := by
  apply closeTree state2902 [state2895, state2897, state2900] cert2902
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree2895
    · exact tree2897
    · exact tree2900
  · decide
def state2929 := stateFrom [21, 1, 4, 0] 805961872 3182602
def cert2929 : SearchTree := .node [(5, .node []), (18, .node []), (25, .node [])]
theorem tree2929 : Closed state2929 := by
  apply closeTree state2929 [] cert2929
  · simp
  · decide
def state2965 := stateFrom [21, 7, 26, 19, 22, 1, 4, 0] 839125136 3304780906
def cert2965 : SearchTree := .node []
theorem tree2965 : Closed state2965 := by
  apply closeTree state2965 [] cert2965
  · simp
  · decide
def state2967 := stateFrom [7, 26, 19, 22, 1, 4, 0] 839125136 1157297226
def cert2967 : SearchTree := .node [(3, .node [(14, .node []), (21, .node [(24, .node [])])]), (10, .node [(21, .node [(17, .node [])])]), (14, .node []), (21, .hole 0)]
theorem tree2967 : Closed state2967 := by
  apply closeTree state2967 [state2965] cert2967
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2965
  · decide
def state2985 := stateFrom [24, 28, 26, 19, 22, 1, 4, 0] 839125136 3455776622
def cert2985 : SearchTree := .node []
theorem tree2985 : Closed state2985 := by
  apply closeTree state2985 [] cert2985
  · simp
  · decide
def state2986 := stateFrom [28, 26, 19, 22, 1, 4, 0] 839125136 3320505706
def cert2986 : SearchTree := .node [(3, .node [(14, .node [(10, .node [])]), (21, .node [])]), (14, .node [(24, .node [(17, .node [])])]), (21, .node []), (24, .hole 0)]
theorem tree2986 : Closed state2986 := by
  apply closeTree state2986 [state2985] cert2986
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2985
  · decide
def state2987 := stateFrom [26, 19, 22, 1, 4, 0] 839125136 74105866
def cert2987 : SearchTree := .node [(7, .hole 0), (28, .hole 1)]
theorem tree2987 : Closed state2987 := by
  apply closeTree state2987 [state2967, state2986] cert2987
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree2967
    · exact tree2986
  · decide
def state2989 := stateFrom [19, 22, 1, 4, 0] 805568656 6995978
def cert2989 : SearchTree := .node [(26, .hole 0)]
theorem tree2989 : Closed state2989 := by
  apply closeTree state2989 [state2987] cert2989
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2987
  · decide
def state3004 := stateFrom [22, 1, 4, 0] 805568656 6340618
def cert3004 : SearchTree := .node [(5, .node []), (19, .hole 0), (25, .node []), (26, .node [(30, .node [])]), (30, .node [])]
theorem tree3004 : Closed state3004 := by
  apply closeTree state3004 [state2989] cert3004
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2989
  · decide
def state3031 := stateFrom [23, 1, 4, 0] 805961872 12607498
def cert3031 : SearchTree := .node [(5, .node []), (16, .node []), (26, .node []), (27, .node []), (30, .node [])]
theorem tree3031 : Closed state3031 := by
  apply closeTree state3031 [] cert3031
  · simp
  · decide
def state3051 := stateFrom [24, 1, 4, 0] 806359184 150995722
def cert3051 : SearchTree := .node [(17, .node []), (21, .node [])]
theorem tree3051 : Closed state3051 := by
  apply closeTree state3051 [] cert3051
  · simp
  · decide
def state3067 := stateFrom [25, 1, 4, 0] 807436432 50333962
def cert3067 : SearchTree := .node [(22, .node [])]
theorem tree3067 : Closed state3067 := by
  apply closeTree state3067 [] cert3067
  · simp
  · decide
def state3100 := stateFrom [26, 1, 4, 0] 809517200 100666378
def cert3100 : SearchTree := .node [(5, .node [(23, .node [])]), (12, .node [(30, .node [])]), (23, .node []), (30, .node [])]
theorem tree3100 : Closed state3100 := by
  apply closeTree state3100 [] cert3100
  · simp
  · decide
def state3146 := stateFrom [20, 27, 1, 4, 0] 813703312 202446346
def cert3146 : SearchTree := .node []
theorem tree3146 : Closed state3146 := by
  apply closeTree state3146 [] cert3146
  · simp
  · decide
def state3150 := stateFrom [30, 27, 1, 4, 0] 813703312 1275070026
def cert3150 : SearchTree := .node []
theorem tree3150 : Closed state3150 := by
  apply closeTree state3150 [] cert3150
  · simp
  · decide
def state3152 := stateFrom [27, 1, 4, 0] 813703312 201328138
def cert3152 : SearchTree := .node [(14, .node [(30, .node [(7, .node [(3, .node [])]), (13, .node [(9, .node [])]), (16, .node [(12, .node [])])])]), (20, .hole 0), (30, .hole 1)]
theorem tree3152 : Closed state3152 := by
  apply closeTree state3152 [state3146, state3150] cert3152
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree3146
    · exact tree3150
  · decide
def state3192 := stateFrom [31, 1, 4, 0] 939524752 3221225578
def cert3192 : SearchTree := .node [(3, .node []), (5, .node []), (24, .node [])]
theorem tree3192 : Closed state3192 := by
  apply closeTree state3192 [] cert3192
  · simp
  · decide
def state3193 := stateFrom [1, 4, 0] 805306512 10
def cert3193 : SearchTree := .node [(2, .node [(5, .node [(31, .node [])]), (31, .node [])]), (3, .hole 0), (6, .hole 1), (8, .hole 2), (9, .node [(6, .node [])]), (10, .hole 3), (11, .hole 4), (12, .hole 5), (13, .hole 6), (14, .hole 7), (15, .hole 8), (16, .node [(13, .node [])]), (17, .hole 9), (18, .hole 10), (19, .hole 11), (20, .hole 12), (21, .hole 13), (22, .hole 14), (23, .hole 15), (24, .hole 16), (25, .hole 17), (26, .hole 18), (27, .hole 19), (31, .hole 20)]
theorem tree3193 : Closed state3193 := by
  apply closeTree state3193 [state2241, state2296, state2357, state2405, state2514, state2557, state2585, state2605, state2639, state2705, state2723, state2849, state2902, state2929, state3004, state3031, state3051, state3067, state3100, state3152, state3192] cert3193
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2241
    · exact tree2296
    · exact tree2357
    · exact tree2405
    · exact tree2514
    · exact tree2557
    · exact tree2585
    · exact tree2605
    · exact tree2639
    · exact tree2705
    · exact tree2723
    · exact tree2849
    · exact tree2902
    · exact tree2929
    · exact tree3004
    · exact tree3031
    · exact tree3051
    · exact tree3067
    · exact tree3100
    · exact tree3152
    · exact tree3192
  · decide
def state3268 := stateFrom [9, 2, 4, 0] 3489661040 167774724
def cert3268 : SearchTree := .node [(7, .node [])]
theorem tree3268 : Closed state3268 := by
  apply closeTree state3268 [] cert3268
  · simp
  · decide
def state3282 := stateFrom [10, 2, 4, 0] 1342177360 83887364
def cert3282 : SearchTree := .node [(9, .node []), (12, .node []), (14, .node []), (20, .node []), (22, .node [])]
theorem tree3282 : Closed state3282 := by
  apply closeTree state3282 [] cert3282
  · simp
  · decide
def state3288 := stateFrom [12, 2, 4, 0] 1358954832 5263364
def cert3288 : SearchTree := .node [(16, .node []), (18, .node [])]
theorem tree3288 : Closed state3288 := by
  apply closeTree state3288 [] cert3288
  · simp
  · decide
def state3303 := stateFrom [13, 2, 4, 0] 1476395600 10526724
def cert3303 : SearchTree := .node [(11, .node [])]
theorem tree3303 : Closed state3303 := by
  apply closeTree state3303 [] cert3303
  · simp
  · decide
end E34C.Sorted8x4

namespace E34C.Sorted8x4
set_option maxRecDepth 10000
def state3308 := stateFrom [14, 2, 4, 0] 1409287248 5263364
def cert3308 : SearchTree := .node [(16, .node []), (18, .node [])]
theorem tree3308 : Closed state3308 := by
  apply closeTree state3308 [] cert3308
  · simp
  · decide
def state3331 := stateFrom [16, 2, 4, 0] 1343230032 327684
def cert3331 : SearchTree := .node [(9, .node []), (14, .node [(22, .node [])]), (22, .node [])]
theorem tree3331 : Closed state3331 := by
  apply closeTree state3331 [] cert3331
  · simp
  · decide
def state3347 := stateFrom [18, 2, 4, 0] 1346388048 327684
def cert3347 : SearchTree := .node [(12, .node []), (20, .node [(24, .node [])]), (24, .node [])]
theorem tree3347 : Closed state3347 := by
  apply closeTree state3347 [] cert3347
  · simp
  · decide
def state3368 := stateFrom [20, 2, 4, 0] 1342242896 5263364
def cert3368 : SearchTree := .node [(18, .node [(24, .node []), (26, .node [])]), (24, .node []), (26, .node [])]
theorem tree3368 : Closed state3368 := by
  apply closeTree state3368 [] cert3368
  · simp
  · decide
def state3374 := stateFrom [22, 2, 4, 0] 1342439504 5263364
def cert3374 : SearchTree := .node [(16, .node []), (24, .node []), (26, .node [])]
theorem tree3374 : Closed state3374 := by
  apply closeTree state3374 [] cert3374
  · simp
  · decide
def state3379 := stateFrom [24, 2, 4, 0] 1343230032 83887364
def cert3379 : SearchTree := .node [(22, .node [])]
theorem tree3379 : Closed state3379 := by
  apply closeTree state3379 [] cert3379
  · simp
  · decide
def state3384 := stateFrom [26, 2, 4, 0] 1346388048 83887364
def cert3384 : SearchTree := .node [(12, .node []), (20, .node [])]
theorem tree3384 : Closed state3384 := by
  apply closeTree state3384 [] cert3384
  · simp
  · decide
def state3385 := stateFrom [2, 4, 0] 1342177360 4
def cert3385 : SearchTree := .node [(5, .node [(9, .node []), (11, .node [])]), (8, .node [(5, .node []), (9, .node []), (12, .node []), (14, .node [])]), (9, .hole 0), (10, .hole 1), (12, .hole 2), (13, .hole 3), (14, .hole 4), (16, .hole 5), (18, .hole 6), (20, .hole 7), (22, .hole 8), (24, .hole 9), (26, .hole 10)]
theorem tree3385 : Closed state3385 := by
  apply closeTree state3385 [state3268, state3282, state3288, state3303, state3308, state3331, state3347, state3368, state3374, state3379, state3384] cert3385
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3268
    · exact tree3282
    · exact tree3288
    · exact tree3303
    · exact tree3308
    · exact tree3331
    · exact tree3347
    · exact tree3368
    · exact tree3374
    · exact tree3379
    · exact tree3384
  · decide
def state3436 := stateFrom [22, 6, 7, 5, 4, 0] 269156378 3762569444
def cert3436 : SearchTree := .node [(16, .node [(12, .node [])]), (17, .node [(13, .node [])]), (19, .node [(15, .node [])])]
theorem tree3436 : Closed state3436 := by
  apply closeTree state3436 [] cert3436
  · simp
  · decide
def state3444 := stateFrom [6, 7, 5, 4, 0] 268435482 3758096612
def cert3444 : SearchTree := .node [(20, .node [(17, .node [(13, .node [])]), (18, .node [(14, .node [])]), (19, .node [(15, .node [])])]), (22, .hole 0)]
theorem tree3444 : Closed state3444 := by
  apply closeTree state3444 [state3436] cert3444
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3436
  · decide
def state3530 := stateFrom [22, 7, 5, 4, 0] 269090842 2688827556
def cert3530 : SearchTree := .node []
theorem tree3530 : Closed state3530 := by
  apply closeTree state3530 [] cert3530
  · simp
  · decide
def state3536 := stateFrom [23, 7, 5, 4, 0] 268763162 2693406884
def cert3536 : SearchTree := .node []
theorem tree3536 : Closed state3536 := by
  apply closeTree state3536 [] cert3536
  · simp
  · decide
def state3537 := stateFrom [24, 7, 5, 4, 0] 278962202 2702184868
def cert3537 : SearchTree := .node []
theorem tree3537 : Closed state3537 := by
  apply closeTree state3537 [] cert3537
  · simp
  · decide
def state3541 := stateFrom [29, 7, 5, 4, 0] 352322842 2717911204
def cert3541 : SearchTree := .node []
theorem tree3541 : Closed state3541 := by
  apply closeTree state3541 [] cert3541
  · simp
  · decide
def state3542 := stateFrom [30, 7, 5, 4, 0] 436210202 3825206500
def cert3542 : SearchTree := .node []
theorem tree3542 : Closed state3542 := by
  apply closeTree state3542 [] cert3542
  · simp
  · decide
def state3543 := stateFrom [31, 7, 5, 4, 0] 352322842 2818572964
def cert3543 : SearchTree := .node []
theorem tree3543 : Closed state3543 := by
  apply closeTree state3543 [] cert3543
  · simp
  · decide
def state3544 := stateFrom [7, 5, 4, 0] 268435482 2684354724
def cert3544 : SearchTree := .node [(6, .hole 0), (9, .node []), (11, .node []), (12, .node []), (13, .node []), (14, .node []), (15, .node []), (20, .node []), (21, .node []), (22, .hole 1), (23, .hole 2), (24, .hole 3), (29, .hole 4), (30, .hole 5), (31, .hole 6)]
theorem tree3544 : Closed state3544 := by
  apply closeTree state3544 [state3444, state3530, state3536, state3537, state3541, state3542, state3543] cert3544
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3444
    · exact tree3530
    · exact tree3536
    · exact tree3537
    · exact tree3541
    · exact tree3542
    · exact tree3543
  · decide
def state3569 := stateFrom [28, 11, 9, 8, 5, 4, 0] 1342177374 2880486304
def cert3569 : SearchTree := .node [(24, .node [(29, .node []), (31, .node [])]), (26, .node [(29, .node []), (31, .node [])]), (29, .node []), (31, .node [])]
theorem tree3569 : Closed state3569 := by
  apply closeTree state3569 [] cert3569
  · simp
  · decide
def state3587 := stateFrom [30, 11, 9, 8, 5, 4, 0] 1342177374 2950754208
def cert3587 : SearchTree := .node [(24, .node [(29, .node []), (31, .node [])]), (26, .node [(29, .node []), (31, .node [])]), (29, .node []), (31, .node [])]
theorem tree3587 : Closed state3587 := by
  apply closeTree state3587 [] cert3587
  · simp
  · decide
def state3588 := stateFrom [11, 9, 8, 5, 4, 0] 1342177374 2868906912
def cert3588 : SearchTree := .node [(28, .hole 0), (30, .hole 1)]
theorem tree3588 : Closed state3588 := by
  apply closeTree state3588 [state3569, state3587] cert3588
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree3569
    · exact tree3587
  · decide
def state3598 := stateFrom [9, 8, 5, 4, 0] 268435482 2835350432
def cert3598 : SearchTree := .node [(11, .hole 0)]
theorem tree3598 : Closed state3598 := by
  apply closeTree state3598 [state3588] cert3598
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3588
  · decide
def state3635 := stateFrom [8, 5, 4, 0] 268435482 2701132192
def cert3635 : SearchTree := .node [(9, .hole 0), (11, .node []), (12, .node []), (14, .node []), (19, .node []), (24, .node []), (26, .node [])]
theorem tree3635 : Closed state3635 := by
  apply closeTree state3635 [state3598] cert3635
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3598
  · decide
def state3659 := stateFrom [28, 11, 9, 10, 5, 4, 0] 1342177374 2950754208
def cert3659 : SearchTree := .node [(24, .node [(29, .node []), (31, .node [])]), (26, .node [(29, .node []), (31, .node [])]), (29, .node []), (31, .node [])]
theorem tree3659 : Closed state3659 := by
  apply closeTree state3659 [] cert3659
  · simp
  · decide
def state3678 := stateFrom [30, 11, 9, 10, 5, 4, 0] 1342177374 2930818720
def cert3678 : SearchTree := .node [(24, .node [(29, .node []), (31, .node [])]), (26, .node [(29, .node []), (31, .node [])]), (29, .node []), (31, .node [])]
theorem tree3678 : Closed state3678 := by
  apply closeTree state3678 [] cert3678
  · simp
  · decide
def state3679 := stateFrom [11, 9, 10, 5, 4, 0] 1342177374 2919239328
def cert3679 : SearchTree := .node [(28, .hole 0), (30, .hole 1)]
theorem tree3679 : Closed state3679 := by
  apply closeTree state3679 [state3659, state3678] cert3679
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree3659
    · exact tree3678
  · decide
def state3690 := stateFrom [9, 10, 5, 4, 0] 1342177370 2348811808
def cert3690 : SearchTree := .node [(11, .hole 0)]
theorem tree3690 : Closed state3690 := by
  apply closeTree state3690 [state3679] cert3690
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3679
  · decide
def state3725 := stateFrom [10, 5, 4, 0] 1342177370 2214593568
def cert3725 : SearchTree := .node [(9, .hole 0), (11, .node []), (12, .node []), (13, .node []), (14, .node [])]
theorem tree3725 : Closed state3725 := by
  apply closeTree state3725 [state3690] cert3725
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3690
  · decide
def state3828 := stateFrom [12, 5, 4, 0] 285212954 2182092832
def cert3828 : SearchTree := .node [(6, .node []), (9, .node [(13, .node [(3, .node [])])]), (13, .node []), (16, .node []), (20, .node [])]
theorem tree3828 : Closed state3828 := by
  apply closeTree state3828 [] cert3828
  · simp
  · decide
end E34C.Sorted8x4
