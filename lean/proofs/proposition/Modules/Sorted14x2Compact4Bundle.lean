import Sorted14x2Compact2Bundle

namespace E34C.Sorted14x2
set_option maxRecDepth 10000
def state3095 := stateFrom [22, 10, 2, 0] 68157700 4527168
def cert3095 : SearchTree := .node [(14, .node [(18, .node [])]), (18, .node []), (24, .node [])]
theorem tree3095 : Closed state3095 := by
  apply closeTree state3095 [] cert3095
  · simp
  · decide
def state3123 := stateFrom [24, 10, 2, 0] 72352068 17056784
def cert3123 : SearchTree := .node [(16, .node [(18, .node [(6, .node [])])]), (18, .node [])]
theorem tree3123 : Closed state3123 := by
  apply closeTree state3123 [] cert3123
  · simp
  · decide
def state3124 := stateFrom [10, 2, 0] 68157700 263168
def cert3124 : SearchTree := .node [(11, .node [(3, .node []), (18, .node []), (19, .node [])]), (13, .node [(12, .node [])]), (14, .node []), (16, .hole 0), (22, .hole 1), (24, .hole 2)]
theorem tree3124 : Closed state3124 := by
  apply closeTree state3124 [state3071, state3095, state3123] cert3124
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree3071
    · exact tree3095
    · exact tree3123
  · decide
def state3176 := stateFrom [16, 11, 2, 0] 69222916 8984704
def cert3176 : SearchTree := .node [(13, .node []), (18, .node []), (25, .node [])]
theorem tree3176 : Closed state3176 := by
  apply closeTree state3176 [] cert3176
  · simp
  · decide
def state3210 := stateFrom [19, 11, 2, 0] 69345796 1575168
def cert3210 : SearchTree := .node []
theorem tree3210 : Closed state3210 := by
  apply closeTree state3210 [] cert3210
  · simp
  · decide
def state3238 := stateFrom [20, 11, 2, 0] 69469700 1575168
def cert3238 : SearchTree := .node [(1, .node []), (13, .node [])]
theorem tree3238 : Closed state3238 := by
  apply closeTree state3238 [] cert3238
  · simp
  · decide
def state3248 := stateFrom [22, 11, 2, 0] 70255364 4859968
def cert3248 : SearchTree := .node []
theorem tree3248 : Closed state3248 := by
  apply closeTree state3248 [] cert3248
  · simp
  · decide
def state3275 := stateFrom [23, 11, 2, 0] 69206532 8984704
def cert3275 : SearchTree := .node [(13, .node []), (14, .node []), (18, .node []), (25, .node [])]
theorem tree3275 : Closed state3275 := by
  apply closeTree state3275 [] cert3275
  · simp
  · decide
def state3295 := stateFrom [24, 11, 2, 0] 73400900 17336336
def cert3295 : SearchTree := .node [(5, .node []), (17, .node []), (18, .node [])]
theorem tree3295 : Closed state3295 := by
  apply closeTree state3295 [] cert3295
  · simp
  · decide
def state3333 := stateFrom [26, 18, 16, 25, 11, 2, 0] 77595268 186613048
def cert3333 : SearchTree := .node [(5, .node [(19, .node [(12, .node [])])]), (19, .node []), (24, .node [])]
theorem tree3333 : Closed state3333 := by
  apply closeTree state3333 [] cert3333
  · simp
  · decide
def state3334 := stateFrom [18, 16, 25, 11, 2, 0] 77595268 34429984
def cert3334 : SearchTree := .node [(7, .node [(5, .node []), (12, .node [])]), (21, .node [(12, .node []), (19, .node [])]), (26, .hole 0)]
theorem tree3334 : Closed state3334 := by
  apply closeTree state3334 [state3333] cert3334
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3333
  · decide
def state3337 := stateFrom [16, 25, 11, 2, 0] 77595268 34166816
def cert3337 : SearchTree := .node [(18, .hole 0)]
theorem tree3337 : Closed state3337 := by
  apply closeTree state3337 [state3334] cert3337
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3334
  · decide
def state3346 := stateFrom [25, 11, 2, 0] 77595268 34097184
def cert3346 : SearchTree := .node [(13, .node []), (16, .hole 0), (18, .node []), (27, .node [])]
theorem tree3346 : Closed state3346 := by
  apply closeTree state3346 [state3337] cert3346
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3337
  · decide
def state3357 := stateFrom [27, 11, 2, 0] 102760996 134813704
def cert3357 : SearchTree := .node []
theorem tree3357 : Closed state3357 := by
  apply closeTree state3357 [] cert3357
  · simp
  · decide
def state3358 := stateFrom [11, 2, 0] 69206532 526336
def cert3358 : SearchTree := .node [(12, .node [(13, .node [])]), (14, .node []), (15, .node [(22, .node [])]), (16, .hole 0), (17, .node [(13, .node []), (24, .node [])]), (19, .hole 1), (20, .hole 2), (22, .hole 3), (23, .hole 4), (24, .hole 5), (25, .hole 6), (27, .hole 7)]
theorem tree3358 : Closed state3358 := by
  apply closeTree state3358 [state3176, state3210, state3238, state3248, state3275, state3295, state3346, state3357] cert3358
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3176
    · exact tree3210
    · exact tree3238
    · exact tree3248
    · exact tree3275
    · exact tree3295
    · exact tree3346
    · exact tree3357
  · decide
def state3415 := stateFrom [20, 12, 2, 0] 67372036 1118464
def cert3415 : SearchTree := .node [(3, .node []), (13, .node []), (14, .node [(16, .node [])]), (16, .node []), (22, .node [])]
theorem tree3415 : Closed state3415 := by
  apply closeTree state3415 [] cert3415
  · simp
  · decide
def state3423 := stateFrom [12, 2, 0] 67372036 69632
def cert3423 : SearchTree := .node [(13, .node [(3, .node []), (22, .node []), (23, .node [])]), (16, .node []), (20, .hole 0), (24, .node [(14, .node [])])]
theorem tree3423 : Closed state3423 := by
  apply closeTree state3423 [state3415] cert3423
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3415
  · decide
def state3494 := stateFrom [20, 13, 2, 0] 67898372 3285760
def cert3494 : SearchTree := .node [(3, .node []), (22, .node [])]
theorem tree3494 : Closed state3494 := by
  apply closeTree state3494 [] cert3494
  · simp
  · decide
def state3528 := stateFrom [21, 13, 2, 0] 67635204 3285760
def cert3528 : SearchTree := .node [(3, .node []), (15, .node []), (17, .node []), (23, .node [])]
theorem tree3528 : Closed state3528 := by
  apply closeTree state3528 [] cert3528
  · simp
  · decide
def state3544 := stateFrom [23, 13, 2, 0] 69732868 8791168
def cert3544 : SearchTree := .node [(12, .node []), (22, .node [])]
theorem tree3544 : Closed state3544 := by
  apply closeTree state3544 [] cert3544
  · simp
  · decide
def state3564 := stateFrom [24, 13, 2, 0] 71829572 16916496
def cert3564 : SearchTree := .node [(7, .node []), (15, .node [])]
theorem tree3564 : Closed state3564 := by
  apply closeTree state3564 [] cert3564
  · simp
  · decide
def state3599 := stateFrom [27, 13, 2, 0] 101189668 134373384
def cert3599 : SearchTree := .node [(8, .node []), (16, .node []), (22, .node [])]
theorem tree3599 : Closed state3599 := by
  apply closeTree state3599 [] cert3599
  · simp
  · decide
def state3600 := stateFrom [13, 2, 0] 67635204 139264
def cert3600 : SearchTree := .node [(14, .node []), (16, .node [(27, .node [])]), (17, .node [(6, .node [])]), (18, .node []), (20, .hole 0), (21, .hole 1), (23, .hole 2), (24, .hole 3), (25, .node []), (27, .hole 4)]
theorem tree3600 : Closed state3600 := by
  apply closeTree state3600 [state3494, state3528, state3544, state3564, state3599] cert3600
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree3494
    · exact tree3528
    · exact tree3544
    · exact tree3564
    · exact tree3599
  · decide
def state3653 := stateFrom [16, 2, 0] 67125252 69632
def cert3653 : SearchTree := .node [(20, .node [(6, .node [])]), (22, .node [(18, .node []), (24, .node [])]), (24, .node [(10, .node []), (18, .node [])])]
theorem tree3653 : Closed state3653 := by
  apply closeTree state3653 [] cert3653
  · simp
  · decide
def state3663 := stateFrom [18, 2, 0] 67178500 263168
def cert3663 : SearchTree := .node [(22, .node [(6, .node [])])]
theorem tree3663 : Closed state3663 := by
  apply closeTree state3663 [] cert3663
  · simp
  · decide
def state3671 := stateFrom [20, 2, 0] 67372036 1048832
def cert3671 : SearchTree := .node [(24, .node [(14, .node [])])]
theorem tree3671 : Closed state3671 := by
  apply closeTree state3671 [] cert3671
  · simp
  · decide
def state3673 := stateFrom [24, 2, 0] 71303236 16777232
def cert3673 : SearchTree := .node []
theorem tree3673 : Closed state3673 := by
  apply closeTree state3673 [] cert3673
  · simp
  · decide
end E34C.Sorted14x2

namespace E34C.Sorted14x2
set_option maxRecDepth 10000
def state3674 := stateFrom [2, 0] 67108868 0
def cert3674 : SearchTree := .node [(1, .hole 0), (3, .hole 1), (4, .hole 2), (5, .hole 3), (6, .hole 4), (7, .hole 5), (8, .hole 6), (9, .hole 7), (10, .hole 8), (11, .hole 9), (12, .hole 10), (13, .hole 11), (14, .node [(18, .node [(3, .node []), (6, .node []), (20, .node [])]), (20, .node []), (24, .node [])]), (16, .hole 12), (18, .hole 13), (20, .hole 14), (22, .node []), (24, .hole 15)]
theorem tree3674 : Closed state3674 := by
  apply closeTree state3674 [state1194, state1739, state2034, state2308, state2464, state2718, state2812, state3019, state3124, state3358, state3423, state3600, state3653, state3663, state3671, state3673] cert3674
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1194
    · exact tree1739
    · exact tree2034
    · exact tree2308
    · exact tree2464
    · exact tree2718
    · exact tree2812
    · exact tree3019
    · exact tree3124
    · exact tree3358
    · exact tree3423
    · exact tree3600
    · exact tree3653
    · exact tree3663
    · exact tree3671
    · exact tree3673
  · decide
def state3729 := stateFrom [9, 1, 4, 0] 50331696 3146498
def cert3729 : SearchTree := .node [(12, .node []), (13, .node []), (18, .node [])]
theorem tree3729 : Closed state3729 := by
  apply closeTree state3729 [] cert3729
  · simp
  · decide
def state3757 := stateFrom [13, 1, 4, 0] 52429360 208898
def cert3757 : SearchTree := .node [(20, .node [])]
theorem tree3757 : Closed state3757 := by
  apply closeTree state3757 [] cert3757
  · simp
  · decide
def state3785 := stateFrom [14, 1, 4, 0] 50594864 49154
def cert3785 : SearchTree := .node [(11, .node []), (19, .node [])]
theorem tree3785 : Closed state3785 := by
  apply closeTree state3785 [] cert3785
  · simp
  · decide
def state3809 := stateFrom [18, 1, 4, 0] 50348080 789506
def cert3809 : SearchTree := .node [(15, .node [])]
theorem tree3809 : Closed state3809 := by
  apply closeTree state3809 [] cert3809
  · simp
  · decide
def state3818 := stateFrom [20, 1, 4, 0] 50401328 3146498
def cert3818 : SearchTree := .node [(17, .node [])]
theorem tree3818 : Closed state3818 := by
  apply closeTree state3818 [] cert3818
  · simp
  · decide
def state3829 := stateFrom [21, 1, 4, 0] 50470960 3146498
def cert3829 : SearchTree := .node [(16, .node [])]
theorem tree3829 : Closed state3829 := by
  apply closeTree state3829 [] cert3829
  · simp
  · decide
def state3845 := stateFrom [22, 1, 4, 0] 50594864 12583106
def cert3845 : SearchTree := .node [(19, .node [])]
theorem tree3845 : Closed state3845 := by
  apply closeTree state3845 [] cert3845
  · simp
  · decide
def state3860 := stateFrom [1, 4, 0] 50331696 2
def cert3860 : SearchTree := .node [(6, .node [(3, .node [])]), (8, .node [(12, .node []), (13, .node [])]), (9, .hole 0), (10, .node []), (12, .node []), (13, .hole 1), (14, .hole 2), (18, .hole 3), (20, .hole 4), (21, .hole 5), (22, .hole 6), (26, .node [])]
theorem tree3860 : Closed state3860 := by
  apply closeTree state3860 [state3729, state3757, state3785, state3809, state3818, state3829, state3845] cert3860
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3729
    · exact tree3757
    · exact tree3785
    · exact tree3809
    · exact tree3818
    · exact tree3829
    · exact tree3845
  · decide
def state3921 := stateFrom [8, 5, 4, 0] 16777234 34603296
def cert3921 : SearchTree := .node [(2, .node []), (9, .node [(22, .node [])]), (10, .node []), (12, .node []), (17, .node []), (22, .node [])]
theorem tree3921 : Closed state3921 := by
  apply closeTree state3921 [] cert3921
  · simp
  · decide
def state3961 := stateFrom [12, 5, 4, 0] 17826066 35721760
def cert3961 : SearchTree := .node [(13, .node []), (16, .node []), (25, .node [])]
theorem tree3961 : Closed state3961 := by
  apply closeTree state3961 [] cert3961
  · simp
  · decide
def state3977 := stateFrom [13, 5, 4, 0] 18874898 34742560
def cert3977 : SearchTree := .node [(12, .node []), (17, .node [])]
theorem tree3977 : Closed state3977 := by
  apply closeTree state3977 [] cert3977
  · simp
  · decide
def state4033 := stateFrom [18, 5, 4, 0] 16793618 33850400
def cert4033 : SearchTree := .node [(9, .node []), (19, .node []), (22, .node [])]
theorem tree4033 : Closed state4033 := by
  apply closeTree state4033 [] cert4033
  · simp
  · decide
def state4041 := stateFrom [20, 5, 4, 0] 16846866 34742560
def cert4041 : SearchTree := .node [(21, .node [])]
theorem tree4041 : Closed state4041 := by
  apply closeTree state4041 [] cert4041
  · simp
  · decide
def state4053 := stateFrom [21, 5, 4, 0] 16916498 35721760
def cert4053 : SearchTree := .node [(20, .node []), (25, .node [])]
theorem tree4053 : Closed state4053 := by
  apply closeTree state4053 [] cert4053
  · simp
  · decide
def state4076 := stateFrom [22, 5, 4, 0] 17040402 38275168
def cert4076 : SearchTree := .node [(9, .node [(23, .node [])]), (23, .node [])]
theorem tree4076 : Closed state4076 := by
  apply closeTree state4076 [] cert4076
  · simp
  · decide
def state4099 := stateFrom [25, 5, 4, 0] 18874898 34603296
def cert4099 : SearchTree := .node [(12, .node [(16, .node [])]), (16, .node [])]
theorem tree4099 : Closed state4099 := by
  apply closeTree state4099 [] cert4099
  · simp
  · decide
def state4124 := stateFrom [26, 5, 4, 0] 20971602 109052068
def cert4124 : SearchTree := .node [(2, .node []), (27, .node [])]
theorem tree4124 : Closed state4124 := by
  apply closeTree state4124 [] cert4124
  · simp
  · decide
def state4125 := stateFrom [5, 4, 0] 16777234 33554464
def cert4125 : SearchTree := .node [(6, .node [(7, .node []), (10, .node [])]), (8, .hole 0), (10, .node [(9, .node []), (11, .node [])]), (12, .hole 1), (13, .hole 2), (14, .node [(15, .node [])]), (18, .hole 3), (20, .hole 4), (21, .hole 5), (22, .hole 6), (25, .hole 7), (26, .hole 8)]
theorem tree4125 : Closed state4125 := by
  apply closeTree state4125 [state3921, state3961, state3977, state4033, state4041, state4053, state4076, state4099, state4124] cert4125
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3921
    · exact tree3961
    · exact tree3977
    · exact tree4033
    · exact tree4041
    · exact tree4053
    · exact tree4076
    · exact tree4099
    · exact tree4124
  · decide
def state4144 := stateFrom [26, 9, 5, 7, 6, 4, 0] 218103836 49810402
def cert4144 : SearchTree := .node [(22, .node []), (25, .node [])]
theorem tree4144 : Closed state4144 := by
  apply closeTree state4144 [] cert4144
  · simp
  · decide
def state4150 := stateFrom [27, 9, 5, 7, 6, 4, 0] 218103836 49547234
def cert4150 : SearchTree := .node [(23, .node []), (25, .node [])]
theorem tree4150 : Closed state4150 := by
  apply closeTree state4150 [] cert4150
  · simp
  · decide
def state4151 := stateFrom [9, 5, 7, 6, 4, 0] 218103836 48235234
def cert4151 : SearchTree := .node [(24, .node [(20, .node []), (22, .node [(23, .node [(25, .node [])])]), (23, .node [])]), (26, .hole 0), (27, .hole 1)]
theorem tree4151 : Closed state4151 := by
  apply closeTree state4151 [state4144, state4150] cert4151
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree4144
    · exact tree4150
  · decide
def state4163 := stateFrom [5, 7, 6, 4, 0] 218103836 46137570
def cert4163 : SearchTree := .node [(9, .hole 0)]
theorem tree4163 : Closed state4163 := by
  apply closeTree state4163 [state4151] cert4163
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4151
  · decide
def state4196 := stateFrom [7, 6, 4, 0] 218103836 12583106
def cert4196 : SearchTree := .node [(5, .hole 0), (9, .node []), (10, .node []), (11, .node [])]
theorem tree4196 : Closed state4196 := by
  apply closeTree state4196 [state4163] cert4196
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4163
  · decide
def state4259 := stateFrom [12, 6, 4, 0] 84934932 4264000
def cert4259 : SearchTree := .node [(10, .node [(14, .node [])]), (14, .node []), (16, .node [])]
theorem tree4259 : Closed state4259 := by
  apply closeTree state4259 [] cert4259
  · simp
  · decide
def state4273 := stateFrom [13, 6, 4, 0] 85983764 12722368
def cert4273 : SearchTree := .node [(15, .node [])]
theorem tree4273 : Closed state4273 := by
  apply closeTree state4273 [] cert4273
  · simp
  · decide
def state4282 := stateFrom [14, 6, 4, 0] 84149268 5259584
def cert4282 : SearchTree := .node [(16, .node [])]
theorem tree4282 : Closed state4282 := by
  apply closeTree state4282 [] cert4282
  · simp
  · decide
def state4294 := stateFrom [18, 6, 4, 0] 83902484 4527168
def cert4294 : SearchTree := .node [(10, .node []), (20, .node [])]
theorem tree4294 : Closed state4294 := by
  apply closeTree state4294 [] cert4294
  · simp
  · decide
def state4322 := stateFrom [20, 6, 4, 0] 83955732 5259584
def cert4322 : SearchTree := .node [(18, .node [(22, .node [(12, .node [])])]), (22, .node [])]
theorem tree4322 : Closed state4322 := by
  apply closeTree state4322 [] cert4322
  · simp
  · decide
def state4331 := stateFrom [22, 6, 4, 0] 84149268 4264000
def cert4331 : SearchTree := .node [(20, .node [])]
theorem tree4331 : Closed state4331 := by
  apply closeTree state4331 [] cert4331
  · simp
  · decide
def state4332 := stateFrom [6, 4, 0] 83886100 4194368
def cert4332 : SearchTree := .node [(7, .hole 0), (9, .node [(7, .node [(11, .node [(26, .node [(27, .node [])])])]), (11, .node [])]), (11, .node [(13, .node [])]), (12, .hole 1), (13, .hole 2), (14, .hole 3), (18, .hole 4), (20, .hole 5), (22, .hole 6)]
theorem tree4332 : Closed state4332 := by
  apply closeTree state4332 [state4196, state4259, state4273, state4282, state4294, state4322, state4331] cert4332
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree4196
    · exact tree4259
    · exact tree4273
    · exact tree4282
    · exact tree4294
    · exact tree4322
    · exact tree4331
  · decide
end E34C.Sorted14x2
