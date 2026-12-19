import Mixed26Compact4Bundle

namespace E34C.Mixed26
set_option maxRecDepth 10000
def state3116 := stateFrom [23, 4, 2, 0] 18874404 13107352
def cert3116 : SearchTree := .node [(9, .node []), (18, .node []), (25, .node [])]
theorem tree3116 : Closed state3116 := by
  apply closeTree state3116 [] cert3116
  · simp
  · decide
def state3131 := stateFrom [25, 4, 2, 0] 25165836 39845938
def cert3131 : SearchTree := .node [(1, .node [])]
theorem tree3131 : Closed state3131 := by
  apply closeTree state3131 [] cert3131
  · simp
  · decide
def state3132 := stateFrom [4, 2, 0] 16777220 4194320
def cert3132 : SearchTree := .node [(5, .node [(7, .node [])]), (7, .node [(6, .node []), (9, .node [])]), (8, .hole 0), (9, .hole 1), (10, .node [(12, .node []), (22, .node [])]), (11, .hole 2), (12, .hole 3), (13, .hole 4), (15, .hole 5), (17, .hole 6), (18, .hole 7), (19, .hole 8), (20, .hole 9), (21, .hole 10), (22, .hole 11), (23, .hole 12), (25, .hole 13)]
theorem tree3132 : Closed state3132 := by
  apply closeTree state3132 [state2904, state2941, state2969, state2982, state2995, state3011, state3030, state3043, state3061, state3078, state3091, state3102, state3116, state3131] cert3132
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2904
    · exact tree2941
    · exact tree2969
    · exact tree2982
    · exact tree2995
    · exact tree3011
    · exact tree3030
    · exact tree3043
    · exact tree3061
    · exact tree3078
    · exact tree3091
    · exact tree3102
    · exact tree3116
    · exact tree3131
  · decide
def state3166 := stateFrom [11, 5, 2, 0] 25297420 3180640
def cert3166 : SearchTree := .node []
theorem tree3166 : Closed state3166 := by
  apply closeTree state3166 [] cert3166
  · simp
  · decide
def state3173 := stateFrom [13, 5, 2, 0] 25200652 2367776
def cert3173 : SearchTree := .node []
theorem tree3173 : Closed state3173 := by
  apply closeTree state3173 [] cert3173
  · simp
  · decide
def state3179 := stateFrom [15, 5, 2, 0] 25174028 2198560
def cert3179 : SearchTree := .node [(18, .node [])]
theorem tree3179 : Closed state3179 := by
  apply closeTree state3179 [] cert3179
  · simp
  · decide
def state3185 := stateFrom [16, 5, 2, 0] 25186316 2198560
def cert3185 : SearchTree := .node []
theorem tree3185 : Closed state3185 := by
  apply closeTree state3185 [] cert3185
  · simp
  · decide
def state3192 := stateFrom [18, 5, 2, 0] 25232396 2367776
def cert3192 : SearchTree := .node []
theorem tree3192 : Closed state3192 := by
  apply closeTree state3192 [] cert3192
  · simp
  · decide
def state3199 := stateFrom [20, 5, 2, 0] 25428236 3180640
def cert3199 : SearchTree := .node []
theorem tree3199 : Closed state3199 := by
  apply closeTree state3199 [] cert3199
  · simp
  · decide
def state3205 := stateFrom [21, 5, 2, 0] 25690252 2163744
def cert3205 : SearchTree := .node []
theorem tree3205 : Closed state3205 := by
  apply closeTree state3205 [] cert3205
  · simp
  · decide
def state3209 := stateFrom [22, 5, 2, 0] 26214476 6423088
def cert3209 : SearchTree := .node []
theorem tree3209 : Closed state3209 := by
  apply closeTree state3209 [] cert3209
  · simp
  · decide
def state3223 := stateFrom [25, 5, 2, 0] 25165836 36700258
def cert3223 : SearchTree := .node [(1, .node [])]
theorem tree3223 : Closed state3223 := by
  apply closeTree state3223 [] cert3223
  · simp
  · decide
def state3224 := stateFrom [5, 2, 0] 25165836 2097184
def cert3224 : SearchTree := .node [(4, .node [(7, .node [])]), (6, .node [(8, .node []), (9, .node [])]), (9, .node []), (10, .node [(7, .node [])]), (11, .hole 0), (13, .hole 1), (15, .hole 2), (16, .hole 3), (18, .hole 4), (20, .hole 5), (21, .hole 6), (22, .hole 7), (25, .hole 8)]
theorem tree3224 : Closed state3224 := by
  apply closeTree state3224 [state3166, state3173, state3179, state3185, state3192, state3199, state3205, state3209, state3223] cert3224
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3166
    · exact tree3173
    · exact tree3179
    · exact tree3185
    · exact tree3192
    · exact tree3199
    · exact tree3205
    · exact tree3209
    · exact tree3223
  · decide
def state3260 := stateFrom [7, 3, 6, 2, 0] 54525974 12058856
def cert3260 : SearchTree := .node [(5, .node [(22, .node [(20, .node [(23, .node [])]), (21, .node []), (23, .node [(20, .node [])])])])]
theorem tree3260 : Closed state3260 := by
  apply closeTree state3260 [] cert3260
  · simp
  · decide
def state3263 := stateFrom [3, 6, 2, 0] 54525974 9437256
def cert3263 : SearchTree := .node [(5, .node [(7, .node [(22, .node [(20, .node [(23, .node [])]), (21, .node []), (23, .node [(20, .node [])])])])]), (7, .hole 0)]
theorem tree3263 : Closed state3263 := by
  apply closeTree state3263 [state3260] cert3263
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3260
  · decide
def state3290 := stateFrom [12, 6, 2, 0] 21038100 1069120
def cert3290 : SearchTree := .node [(8, .node []), (14, .node [])]
theorem tree3290 : Closed state3290 := by
  apply closeTree state3290 [] cert3290
  · simp
  · decide
def state3300 := stateFrom [15, 6, 2, 0] 20979732 1215040
def cert3300 : SearchTree := .node [(19, .node [])]
theorem tree3300 : Closed state3300 := by
  apply closeTree state3300 [] cert3300
  · simp
  · decide
def state3322 := stateFrom [16, 6, 2, 0] 20992020 1115200
def cert3322 : SearchTree := .node [(18, .node [(20, .node [])]), (20, .node [(18, .node [])])]
theorem tree3322 : Closed state3322 := by
  apply closeTree state3322 [] cert3322
  · simp
  · decide
def state3325 := stateFrom [18, 6, 2, 0] 21038100 1331520
def cert3325 : SearchTree := .node [(8, .node [])]
theorem tree3325 : Closed state3325 := by
  apply closeTree state3325 [] cert3325
  · simp
  · decide
def state3343 := stateFrom [19, 6, 2, 0] 21103124 1581248
def cert3343 : SearchTree := .node [(8, .node []), (10, .node []), (15, .node []), (21, .node []), (23, .node [])]
theorem tree3343 : Closed state3343 := by
  apply closeTree state3343 [] cert3343
  · simp
  · decide
def state3345 := stateFrom [20, 6, 2, 0] 21233940 1069120
def cert3345 : SearchTree := .node []
theorem tree3345 : Closed state3345 := by
  apply closeTree state3345 [] cert3345
  · simp
  · decide
def state3351 := stateFrom [21, 6, 2, 0] 21495956 3180640
def cert3351 : SearchTree := .node []
theorem tree3351 : Closed state3351 := by
  apply closeTree state3351 [] cert3351
  · simp
  · decide
def state3359 := stateFrom [23, 6, 2, 0] 23068724 9568840
def cert3359 : SearchTree := .node []
theorem tree3359 : Closed state3359 := by
  apply closeTree state3359 [] cert3359
  · simp
  · decide
def state3365 := stateFrom [25, 6, 2, 0] 29360156 35127490
def cert3365 : SearchTree := .node []
theorem tree3365 : Closed state3365 := by
  apply closeTree state3365 [] cert3365
  · simp
  · decide
def state3366 := stateFrom [6, 2, 0] 20971540 1048640
def cert3366 : SearchTree := .node [(3, .hole 0), (5, .node [(8, .node []), (9, .node [])]), (7, .node []), (9, .node []), (11, .node [(15, .node [])]), (12, .hole 1), (13, .node []), (15, .hole 2), (16, .hole 3), (18, .hole 4), (19, .hole 5), (20, .hole 6), (21, .hole 7), (23, .hole 8), (25, .hole 9)]
theorem tree3366 : Closed state3366 := by
  apply closeTree state3366 [state3263, state3290, state3300, state3322, state3325, state3343, state3345, state3351, state3359, state3365] cert3366
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3263
    · exact tree3290
    · exact tree3300
    · exact tree3322
    · exact tree3325
    · exact tree3343
    · exact tree3345
    · exact tree3351
    · exact tree3359
    · exact tree3365
  · decide
def state3393 := stateFrom [10, 7, 2, 0] 19136804 8979592
def cert3393 : SearchTree := .node [(12, .node []), (15, .node [])]
theorem tree3393 : Closed state3393 := by
  apply closeTree state3393 [] cert3393
  · simp
  · decide
def state3413 := stateFrom [15, 7, 2, 0] 18882596 821632
def cert3413 : SearchTree := .node [(20, .node [])]
theorem tree3413 : Closed state3413 := by
  apply closeTree state3413 [] cert3413
  · simp
  · decide
def state3417 := stateFrom [16, 7, 2, 0] 18894884 722560
def cert3417 : SearchTree := .node []
theorem tree3417 : Closed state3417 := by
  apply closeTree state3417 [] cert3417
  · simp
  · decide
def state3425 := stateFrom [17, 7, 2, 0] 18909220 722560
def cert3425 : SearchTree := .node []
theorem tree3425 : Closed state3425 := by
  apply closeTree state3425 [] cert3425
  · simp
  · decide
def state3430 := stateFrom [18, 7, 2, 0] 18940964 821632
def cert3430 : SearchTree := .node []
theorem tree3430 : Closed state3430 := by
  apply closeTree state3430 [] cert3430
  · simp
  · decide
def state3434 := stateFrom [19, 7, 2, 0] 19005988 544896
def cert3434 : SearchTree := .node []
theorem tree3434 : Closed state3434 := by
  apply closeTree state3434 [] cert3434
  · simp
  · decide
def state3440 := stateFrom [20, 7, 2, 0] 19136804 1581248
def cert3440 : SearchTree := .node []
theorem tree3440 : Closed state3440 := by
  apply closeTree state3440 [] cert3440
  · simp
  · decide
def state3446 := stateFrom [22, 7, 2, 0] 19923044 4753552
def cert3446 : SearchTree := .node []
theorem tree3446 : Closed state3446 := by
  apply closeTree state3446 [] cert3446
  · simp
  · decide
def state3460 := stateFrom [23, 7, 2, 0] 18874404 8979592
def cert3460 : SearchTree := .node [(9, .node []), (15, .node []), (25, .node [])]
theorem tree3460 : Closed state3460 := by
  apply closeTree state3460 [] cert3460
  · simp
  · decide
def state3468 := stateFrom [25, 7, 2, 0] 27263020 34341250
def cert3468 : SearchTree := .node []
theorem tree3468 : Closed state3468 := by
  apply closeTree state3468 [] cert3468
  · simp
  · decide
def state3469 := stateFrom [7, 2, 0] 18874404 524416
def cert3469 : SearchTree := .node [(3, .node [(8, .node [])]), (4, .node [(6, .node []), (9, .node [])]), (6, .node []), (10, .hole 0), (11, .node []), (13, .node []), (15, .hole 1), (16, .hole 2), (17, .hole 3), (18, .hole 4), (19, .hole 5), (20, .hole 6), (22, .hole 7), (23, .hole 8), (25, .hole 9)]
theorem tree3469 : Closed state3469 := by
  apply closeTree state3469 [state3393, state3413, state3417, state3425, state3430, state3434, state3440, state3446, state3460, state3468] cert3469
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3393
    · exact tree3413
    · exact tree3417
    · exact tree3425
    · exact tree3430
    · exact tree3434
    · exact tree3440
    · exact tree3446
    · exact tree3460
    · exact tree3468
  · decide
def state3504 := stateFrom [13, 8, 2, 0] 17860676 2367776
def cert3504 : SearchTree := .node []
theorem tree3504 : Closed state3504 := by
  apply closeTree state3504 [] cert3504
  · simp
  · decide
def state3509 := stateFrom [15, 8, 2, 0] 17834052 821632
def cert3509 : SearchTree := .node [(21, .node [])]
theorem tree3509 : Closed state3509 := by
  apply closeTree state3509 [] cert3509
  · simp
  · decide
def state3512 := stateFrom [16, 8, 2, 0] 17846340 328960
def cert3512 : SearchTree := .node [(10, .node [])]
theorem tree3512 : Closed state3512 := by
  apply closeTree state3512 [] cert3512
  · simp
  · decide
def state3518 := stateFrom [17, 8, 2, 0] 17860676 393984
def cert3518 : SearchTree := .node [(19, .node [])]
theorem tree3518 : Closed state3518 := by
  apply closeTree state3518 [] cert3518
  · simp
  · decide
def state3524 := stateFrom [19, 8, 2, 0] 17957444 821632
def cert3524 : SearchTree := .node []
theorem tree3524 : Closed state3524 := by
  apply closeTree state3524 [] cert3524
  · simp
  · decide
def state3530 := stateFrom [21, 8, 2, 0] 18350276 2367776
def cert3530 : SearchTree := .node []
theorem tree3530 : Closed state3530 := by
  apply closeTree state3530 [] cert3530
  · simp
  · decide
def state3540 := stateFrom [22, 8, 2, 0] 17825860 4477200
def cert3540 : SearchTree := .node []
theorem tree3540 : Closed state3540 := by
  apply closeTree state3540 [] cert3540
  · simp
  · decide
def state3547 := stateFrom [25, 8, 2, 0] 26214476 33948418
def cert3547 : SearchTree := .node []
theorem tree3547 : Closed state3547 := by
  apply closeTree state3547 [] cert3547
  · simp
  · decide
def state3548 := stateFrom [8, 2, 0] 17825860 262400
def cert3548 : SearchTree := .node [(3, .node []), (4, .node [(10, .node []), (14, .node []), (19, .node [])]), (11, .node []), (12, .node [(14, .node [])]), (13, .hole 0), (15, .hole 1), (16, .hole 2), (17, .hole 3), (19, .hole 4), (21, .hole 5), (22, .hole 6), (25, .hole 7)]
theorem tree3548 : Closed state3548 := by
  apply closeTree state3548 [state3504, state3509, state3512, state3518, state3524, state3530, state3540, state3547] cert3548
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3504
    · exact tree3509
    · exact tree3512
    · exact tree3518
    · exact tree3524
    · exact tree3530
    · exact tree3540
    · exact tree3547
  · decide
end E34C.Mixed26

namespace E34C.Mixed26
set_option maxRecDepth 10000
def state3591 := stateFrom [23, 4, 9, 2, 0] 17322116 14811704
def cert3591 : SearchTree := .node [(11, .node [(12, .node [(5, .node [])]), (19, .node [(5, .node [])])])]
theorem tree3591 : Closed state3591 := by
  apply closeTree state3591 [] cert3591
  · simp
  · decide
def state3592 := stateFrom [4, 9, 2, 0] 17301636 6423088
def cert3592 : SearchTree := .node [(11, .node [(23, .node [(12, .node [(5, .node [])]), (19, .node [(5, .node [])])])]), (23, .hole 0)]
theorem tree3592 : Closed state3592 := by
  apply closeTree state3592 [state3591] cert3592
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3591
  · decide
def state3635 := stateFrom [17, 9, 2, 0] 17336452 393984
def cert3635 : SearchTree := .node []
theorem tree3635 : Closed state3635 := by
  apply closeTree state3635 [] cert3635
  · simp
  · decide
def state3641 := stateFrom [18, 9, 2, 0] 17368196 393984
def cert3641 : SearchTree := .node [(11, .node [])]
theorem tree3641 : Closed state3641 := by
  apply closeTree state3641 [] cert3641
  · simp
  · decide
def state3656 := stateFrom [21, 9, 2, 0] 17301636 2249248
def cert3656 : SearchTree := .node []
theorem tree3656 : Closed state3656 := by
  apply closeTree state3656 [] cert3656
  · simp
  · decide
def state3662 := stateFrom [22, 9, 2, 0] 18350276 4334096
def cert3662 : SearchTree := .node [(15, .node [])]
theorem tree3662 : Closed state3662 := by
  apply closeTree state3662 [] cert3662
  · simp
  · decide
def state3666 := stateFrom [23, 9, 2, 0] 19398820 8540680
def cert3666 : SearchTree := .node [(16, .node [])]
theorem tree3666 : Closed state3666 := by
  apply closeTree state3666 [] cert3666
  · simp
  · decide
def state3668 := stateFrom [9, 2, 0] 17301636 131584
def cert3668 : SearchTree := .node [(3, .node []), (4, .hole 0), (5, .node []), (6, .node []), (10, .node []), (12, .node []), (13, .node []), (15, .node [(22, .node [])]), (17, .hole 1), (18, .hole 2), (21, .hole 3), (22, .hole 4), (23, .hole 5)]
theorem tree3668 : Closed state3668 := by
  apply closeTree state3668 [state3592, state3635, state3641, state3656, state3662, state3666] cert3668
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3592
    · exact tree3635
    · exact tree3641
    · exact tree3656
    · exact tree3662
    · exact tree3666
  · decide
def state3698 := stateFrom [7, 10, 2, 0] 19136804 8979592
def cert3698 : SearchTree := .node [(12, .node []), (15, .node [])]
theorem tree3698 : Closed state3698 := by
  apply closeTree state3698 [] cert3698
  · simp
  · decide
def state3706 := stateFrom [11, 10, 2, 0] 17171204 33655810
def cert3706 : SearchTree := .node []
theorem tree3706 : Closed state3706 := by
  apply closeTree state3706 [] cert3706
  · simp
  · decide
def state3710 := stateFrom [13, 10, 2, 0] 17074436 8463368
def cert3710 : SearchTree := .node []
theorem tree3710 : Closed state3710 := by
  apply closeTree state3710 [] cert3710
  · simp
  · decide
def state3715 := stateFrom [15, 10, 2, 0] 17047812 2198560
def cert3715 : SearchTree := .node [(7, .node []), (23, .node [])]
theorem tree3715 : Closed state3715 := by
  apply closeTree state3715 [] cert3715
  · simp
  · decide
def state3717 := stateFrom [16, 10, 2, 0] 17060100 1115200
def cert3717 : SearchTree := .node []
theorem tree3717 : Closed state3717 := by
  apply closeTree state3717 [] cert3717
  · simp
  · decide
def state3722 := stateFrom [17, 10, 2, 0] 17074436 722560
def cert3722 : SearchTree := .node []
theorem tree3722 : Closed state3722 := by
  apply closeTree state3722 [] cert3722
  · simp
  · decide
def state3737 := stateFrom [20, 10, 2, 0] 17039620 1115200
def cert3737 : SearchTree := .node [(12, .node []), (15, .node []), (22, .node [])]
theorem tree3737 : Closed state3737 := by
  apply closeTree state3737 [] cert3737
  · simp
  · decide
def state3744 := stateFrom [21, 10, 2, 0] 17564036 2198560
def cert3744 : SearchTree := .node []
theorem tree3744 : Closed state3744 := by
  apply closeTree state3744 [] cert3744
  · simp
  · decide
def state3747 := stateFrom [22, 10, 2, 0] 18088260 4281360
def cert3747 : SearchTree := .node [(16, .node [])]
theorem tree3747 : Closed state3747 := by
  apply closeTree state3747 [] cert3747
  · simp
  · decide
def state3751 := stateFrom [23, 10, 2, 0] 19136804 8463368
def cert3751 : SearchTree := .node [(15, .node [])]
theorem tree3751 : Closed state3751 := by
  apply closeTree state3751 [] cert3751
  · simp
  · decide
def state3758 := stateFrom [25, 10, 2, 0] 25428236 33655810
def cert3758 : SearchTree := .node []
theorem tree3758 : Closed state3758 := by
  apply closeTree state3758 [] cert3758
  · simp
  · decide
def state3759 := stateFrom [10, 2, 0] 17039620 66560
def cert3759 : SearchTree := .node [(3, .node [(11, .node [])]), (4, .node [(12, .node []), (22, .node [])]), (5, .node [(7, .node [])]), (7, .hole 0), (9, .node []), (11, .hole 1), (13, .hole 2), (15, .hole 3), (16, .hole 4), (17, .hole 5), (20, .hole 6), (21, .hole 7), (22, .hole 8), (23, .hole 9), (25, .hole 10)]
theorem tree3759 : Closed state3759 := by
  apply closeTree state3759 [state3698, state3706, state3710, state3715, state3717, state3722, state3737, state3744, state3747, state3751, state3758] cert3759
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3698
    · exact tree3706
    · exact tree3710
    · exact tree3715
    · exact tree3717
    · exact tree3722
    · exact tree3737
    · exact tree3744
    · exact tree3747
    · exact tree3751
    · exact tree3758
  · decide
def state3806 := stateFrom [8, 11, 2, 0] 17957444 8685832
def cert3806 : SearchTree := .node []
theorem tree3806 : Closed state3806 := by
  apply closeTree state3806 [] cert3806
  · simp
  · decide
def state3809 := stateFrom [10, 11, 2, 0] 17171204 33655810
def cert3809 : SearchTree := .node []
theorem tree3809 : Closed state3809 := by
  apply closeTree state3809 [] cert3809
  · simp
  · decide
def state3813 := stateFrom [15, 11, 2, 0] 16916996 4229136
def cert3813 : SearchTree := .node []
theorem tree3813 : Closed state3813 := by
  apply closeTree state3813 [] cert3813
  · simp
  · decide
def state3820 := stateFrom [16, 11, 2, 0] 16929284 2198560
def cert3820 : SearchTree := .node []
theorem tree3820 : Closed state3820 := by
  apply closeTree state3820 [] cert3820
  · simp
  · decide
def state3826 := stateFrom [18, 11, 2, 0] 16975364 821632
def cert3826 : SearchTree := .node []
theorem tree3826 : Closed state3826 := by
  apply closeTree state3826 [] cert3826
  · simp
  · decide
def state3841 := stateFrom [19, 11, 2, 0] 16908804 821632
def cert3841 : SearchTree := .node [(10, .node []), (15, .node []), (20, .node [])]
theorem tree3841 : Closed state3841 := by
  apply closeTree state3841 [] cert3841
  · simp
  · decide
def state3849 := stateFrom [21, 11, 2, 0] 17433220 2198560
def cert3849 : SearchTree := .node []
theorem tree3849 : Closed state3849 := by
  apply closeTree state3849 [] cert3849
  · simp
  · decide
def state3854 := stateFrom [22, 11, 2, 0] 17957444 4229136
def cert3854 : SearchTree := .node [(13, .node [])]
theorem tree3854 : Closed state3854 := by
  apply closeTree state3854 [] cert3854
  · simp
  · decide
def state3857 := stateFrom [11, 2, 0] 16908804 34816
def cert3857 : SearchTree := .node [(3, .node [(12, .node [])]), (4, .node [(13, .node [])]), (5, .node []), (6, .node [(15, .node [])]), (7, .node []), (8, .hole 0), (10, .hole 1), (15, .hole 2), (16, .hole 3), (18, .hole 4), (19, .hole 5), (21, .hole 6), (22, .hole 7)]
theorem tree3857 : Closed state3857 := by
  apply closeTree state3857 [state3806, state3809, state3813, state3820, state3826, state3841, state3849, state3854] cert3857
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3806
    · exact tree3809
    · exact tree3813
    · exact tree3820
    · exact tree3826
    · exact tree3841
    · exact tree3849
    · exact tree3854
  · decide
def state3890 := stateFrom [9, 12, 2, 0] 17368196 8540680
def cert3890 : SearchTree := .node []
theorem tree3890 : Closed state3890 := by
  apply closeTree state3890 [] cert3890
  · simp
  · decide
def state3895 := stateFrom [13, 12, 2, 0] 16878596 33583106
def cert3895 : SearchTree := .node []
theorem tree3895 : Closed state3895 := by
  apply closeTree state3895 [] cert3895
  · simp
  · decide
def state3901 := stateFrom [15, 12, 2, 0] 16851972 8443912
def cert3901 : SearchTree := .node [(25, .node [])]
theorem tree3901 : Closed state3901 := by
  apply closeTree state3901 [] cert3901
  · simp
  · decide
def state3914 := stateFrom [18, 12, 2, 0] 16843780 1331520
def cert3914 : SearchTree := .node [(8, .node []), (14, .node [])]
theorem tree3914 : Closed state3914 := by
  apply closeTree state3914 [] cert3914
  · simp
  · decide
def state3920 := stateFrom [19, 12, 2, 0] 16975364 544896
def cert3920 : SearchTree := .node [(21, .node [])]
theorem tree3920 : Closed state3920 := by
  apply closeTree state3920 [] cert3920
  · simp
  · decide
def state3926 := stateFrom [21, 12, 2, 0] 17368196 2249248
def cert3926 : SearchTree := .node []
theorem tree3926 : Closed state3926 := by
  apply closeTree state3926 [] cert3926
  · simp
  · decide
def state3932 := stateFrom [23, 12, 2, 0] 18940964 8443912
def cert3932 : SearchTree := .node []
theorem tree3932 : Closed state3932 := by
  apply closeTree state3932 [] cert3932
  · simp
  · decide
def state3938 := stateFrom [25, 12, 2, 0] 25232396 33583106
def cert3938 : SearchTree := .node []
theorem tree3938 : Closed state3938 := by
  apply closeTree state3938 [] cert3938
  · simp
  · decide
def state3939 := stateFrom [12, 2, 0] 16843780 20480
def cert3939 : SearchTree := .node [(3, .node []), (4, .node [(14, .node [])]), (6, .node [(8, .node []), (14, .node [])]), (8, .node [(14, .node [])]), (9, .hole 0), (13, .hole 1), (15, .hole 2), (18, .hole 3), (19, .hole 4), (21, .hole 5), (23, .hole 6), (25, .hole 7)]
theorem tree3939 : Closed state3939 := by
  apply closeTree state3939 [state3890, state3895, state3901, state3914, state3920, state3926, state3932, state3938] cert3939
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3890
    · exact tree3895
    · exact tree3901
    · exact tree3914
    · exact tree3920
    · exact tree3926
    · exact tree3932
    · exact tree3938
  · decide
def state3984 := stateFrom [8, 13, 2, 0] 17860676 2367776
def cert3984 : SearchTree := .node []
theorem tree3984 : Closed state3984 := by
  apply closeTree state3984 [] cert3984
  · simp
  · decide
def state3988 := stateFrom [9, 13, 2, 0] 17336452 4334096
def cert3988 : SearchTree := .node []
theorem tree3988 : Closed state3988 := by
  apply closeTree state3988 [] cert3988
  · simp
  · decide
def state3992 := stateFrom [10, 13, 2, 0] 17074436 8463368
def cert3992 : SearchTree := .node []
theorem tree3992 : Closed state3992 := by
  apply closeTree state3992 [] cert3992
  · simp
  · decide
def state3996 := stateFrom [12, 13, 2, 0] 16878596 33583106
def cert3996 : SearchTree := .node []
theorem tree3996 : Closed state3996 := by
  apply closeTree state3996 [] cert3996
  · simp
  · decide
def state4002 := stateFrom [16, 13, 2, 0] 16832516 8463368
def cert4002 : SearchTree := .node [(1, .node [])]
theorem tree4002 : Closed state4002 := by
  apply closeTree state4002 [] cert4002
  · simp
  · decide
def state4017 := stateFrom [17, 13, 2, 0] 16812036 4334096
def cert4017 : SearchTree := .node [(6, .node []), (19, .node [])]
theorem tree4017 : Closed state4017 := by
  apply closeTree state4017 [] cert4017
  · simp
  · decide
def state4021 := stateFrom [18, 13, 2, 0] 16878596 2367776
def cert4021 : SearchTree := .node []
theorem tree4021 : Closed state4021 := by
  apply closeTree state4021 [] cert4021
  · simp
  · decide
def state4028 := stateFrom [19, 13, 2, 0] 16943620 1581248
def cert4028 : SearchTree := .node []
theorem tree4028 : Closed state4028 := by
  apply closeTree state4028 [] cert4028
  · simp
  · decide
def state4034 := stateFrom [20, 13, 2, 0] 17074436 1581248
def cert4034 : SearchTree := .node []
theorem tree4034 : Closed state4034 := by
  apply closeTree state4034 [] cert4034
  · simp
  · decide
def state4040 := stateFrom [21, 13, 2, 0] 17336452 2367776
def cert4040 : SearchTree := .node []
theorem tree4040 : Closed state4040 := by
  apply closeTree state4040 [] cert4040
  · simp
  · decide
def state4044 := stateFrom [22, 13, 2, 0] 17860676 4334096
def cert4044 : SearchTree := .node []
theorem tree4044 : Closed state4044 := by
  apply closeTree state4044 [] cert4044
  · simp
  · decide
def state4049 := stateFrom [23, 13, 2, 0] 18909220 8463368
def cert4049 : SearchTree := .node []
theorem tree4049 : Closed state4049 := by
  apply closeTree state4049 [] cert4049
  · simp
  · decide
def state4055 := stateFrom [25, 13, 2, 0] 25200652 33583106
def cert4055 : SearchTree := .node []
theorem tree4055 : Closed state4055 := by
  apply closeTree state4055 [] cert4055
  · simp
  · decide
def state4056 := stateFrom [13, 2, 0] 16812036 8192
def cert4056 : SearchTree := .node [(3, .node [(14, .node [])]), (4, .node [(6, .node []), (19, .node [])]), (5, .node []), (6, .node []), (7, .node []), (8, .hole 0), (9, .hole 1), (10, .hole 2), (12, .hole 3), (16, .hole 4), (17, .hole 5), (18, .hole 6), (19, .hole 7), (20, .hole 8), (21, .hole 9), (22, .hole 10), (23, .hole 11), (25, .hole 12)]
theorem tree4056 : Closed state4056 := by
  apply closeTree state4056 [state3984, state3988, state3992, state3996, state4002, state4017, state4021, state4028, state4034, state4040, state4044, state4049, state4055] cert4056
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3984
    · exact tree3988
    · exact tree3992
    · exact tree3996
    · exact tree4002
    · exact tree4017
    · exact tree4021
    · exact tree4028
    · exact tree4034
    · exact tree4040
    · exact tree4044
    · exact tree4049
    · exact tree4055
  · decide
def state4088 := stateFrom [6, 15, 2, 0] 20979732 1215040
def cert4088 : SearchTree := .node [(19, .node [])]
theorem tree4088 : Closed state4088 := by
  apply closeTree state4088 [] cert4088
  · simp
  · decide
end E34C.Mixed26
