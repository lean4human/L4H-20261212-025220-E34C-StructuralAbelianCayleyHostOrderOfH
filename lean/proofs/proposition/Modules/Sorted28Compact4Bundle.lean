import Sorted28Compact2Bundle

namespace E34C.Sorted28
set_option maxRecDepth 10000
def state3156 := stateFrom [14, 1, 0] 134258690 16384
def cert3156 : SearchTree := .node [(16, .node [(3, .node []), (17, .node [])]), (17, .node []), (18, .node [(3, .node [])]), (19, .node []), (20, .node []), (21, .hole 0), (22, .hole 1), (23, .hole 2), (24, .hole 3), (25, .hole 4), (26, .hole 5)]
theorem tree3156 : Closed state3156 := by
  apply closeTree state3156 [state3092, state3105, state3119, state3130, state3140, state3155] cert3156
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3092
    · exact tree3105
    · exact tree3119
    · exact tree3130
    · exact tree3140
    · exact tree3155
  · decide
def state3228 := stateFrom [20, 15, 1, 0] 134758914 9478432
def cert3228 : SearchTree := .node [(6, .node []), (11, .node [])]
theorem tree3228 : Closed state3228 := by
  apply closeTree state3228 [] cert3228
  · simp
  · decide
def state3251 := stateFrom [21, 15, 1, 0] 135282946 6332608
def cert3251 : SearchTree := .node [(7, .node [])]
theorem tree3251 : Closed state3251 := by
  apply closeTree state3251 [] cert3251
  · simp
  · decide
def state3277 := stateFrom [23, 15, 1, 0] 138428482 9478432
def cert3277 : SearchTree := .node [(9, .node [(16, .node [])]), (16, .node [])]
theorem tree3277 : Closed state3277 := by
  apply closeTree state3277 [] cert3277
  · simp
  · decide
def state3293 := stateFrom [24, 15, 1, 0] 142622754 17342992
def cert3293 : SearchTree := .node [(10, .node []), (25, .node [])]
theorem tree3293 : Closed state3293 := by
  apply closeTree state3293 [] cert3293
  · simp
  · decide
def state3312 := stateFrom [25, 15, 1, 0] 151011346 33858568
def cert3312 : SearchTree := .node [(6, .node []), (11, .node []), (20, .node [])]
theorem tree3312 : Closed state3312 := by
  apply closeTree state3312 [] cert3312
  · simp
  · decide
def state3328 := stateFrom [26, 15, 1, 0] 167788554 67282948
def cert3328 : SearchTree := .node [(12, .node [])]
theorem tree3328 : Closed state3328 := by
  apply closeTree state3328 [] cert3328
  · simp
  · decide
def state3329 := stateFrom [15, 1, 0] 134234114 40960
def cert3329 : SearchTree := .node [(17, .node [(3, .node [])]), (18, .node [(4, .node []), (16, .node [])]), (19, .node [(5, .node []), (20, .node [])]), (20, .hole 0), (21, .hole 1), (23, .hole 2), (24, .hole 3), (25, .hole 4), (26, .hole 5)]
theorem tree3329 : Closed state3329 := by
  apply closeTree state3329 [state3228, state3251, state3277, state3293, state3312, state3328] cert3329
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3228
    · exact tree3251
    · exact tree3277
    · exact tree3293
    · exact tree3312
    · exact tree3328
  · decide
def state3399 := stateFrom [22, 16, 1, 0] 136355970 4264000
def cert3399 : SearchTree := .node [(9, .node [(23, .node [])]), (23, .node [])]
theorem tree3399 : Closed state3399 := by
  apply closeTree state3399 [] cert3399
  · simp
  · decide
def state3422 := stateFrom [24, 16, 1, 0] 142647330 17895696
def cert3422 : SearchTree := .node []
theorem tree3422 : Closed state3422 := by
  apply closeTree state3422 [] cert3422
  · simp
  · decide
def state3433 := stateFrom [25, 16, 1, 0] 151035922 34148872
def cert3433 : SearchTree := .node []
theorem tree3433 : Closed state3433 := by
  apply closeTree state3433 [] cert3433
  · simp
  · decide
def state3444 := stateFrom [26, 16, 1, 0] 167813130 67441668
def cert3444 : SearchTree := .node []
theorem tree3444 : Closed state3444 := by
  apply closeTree state3444 [] cert3444
  · simp
  · decide
def state3445 := stateFrom [16, 1, 0] 134258690 69632
def cert3445 : SearchTree := .node [(18, .node [(3, .node []), (5, .node [])]), (19, .node []), (20, .node []), (21, .node []), (22, .hole 0), (23, .node [(17, .node [])]), (24, .hole 1), (25, .hole 2), (26, .hole 3)]
theorem tree3445 : Closed state3445 := by
  apply closeTree state3445 [state3399, state3422, state3433, state3444] cert3445
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree3399
    · exact tree3422
    · exact tree3433
    · exact tree3444
  · decide
def state3511 := stateFrom [25, 17, 1, 0] 151064594 34736392
def cert3511 : SearchTree := .node [(21, .node [])]
theorem tree3511 : Closed state3511 := by
  apply closeTree state3511 [] cert3511
  · simp
  · decide
def state3523 := stateFrom [26, 17, 1, 0] 167841802 67766788
def cert3523 : SearchTree := .node [(14, .node [])]
theorem tree3523 : Closed state3523 := by
  apply closeTree state3523 [] cert3523
  · simp
  · decide
def state3524 := stateFrom [17, 1, 0] 134287362 133120
def cert3524 : SearchTree := .node [(19, .node []), (20, .node []), (21, .node [(5, .node [])]), (22, .node []), (24, .node [(18, .node [])]), (25, .hole 0), (26, .hole 1)]
theorem tree3524 : Closed state3524 := by
  apply closeTree state3524 [state3511, state3523] cert3524
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree3511
    · exact tree3523
  · decide
def state3590 := stateFrom [24, 18, 1, 0] 142739490 21234768
def cert3590 : SearchTree := .node [(7, .node []), (13, .node []), (19, .node [])]
theorem tree3590 : Closed state3590 := by
  apply closeTree state3590 [] cert3590
  · simp
  · decide
def state3609 := stateFrom [26, 18, 1, 0] 167905290 68420868
def cert3609 : SearchTree := .node [(15, .node [])]
theorem tree3609 : Closed state3609 := by
  apply closeTree state3609 [] cert3609
  · simp
  · decide
def state3610 := stateFrom [18, 1, 0] 134350850 263168
def cert3610 : SearchTree := .node [(20, .node []), (21, .node [(10, .node [])]), (22, .node []), (23, .node [(24, .node [])]), (24, .hole 0), (25, .node []), (26, .hole 1)]
theorem tree3610 : Closed state3610 := by
  apply closeTree state3610 [state3590, state3609] cert3610
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree3590
    · exact tree3609
  · decide
def state3725 := stateFrom [26, 20, 1, 0] 168296970 72352068
def cert3725 : SearchTree := .node [(23, .node [])]
theorem tree3725 : Closed state3725 := by
  apply closeTree state3725 [] cert3725
  · simp
  · decide
def state3726 := stateFrom [20, 1, 0] 134742530 1048832
def cert3726 : SearchTree := .node [(22, .node []), (23, .node []), (24, .node [(15, .node []), (25, .node [])]), (25, .node [(6, .node []), (21, .node [])]), (26, .hole 0)]
theorem tree3726 : Closed state3726 := by
  apply closeTree state3726 [state3725] cert3726
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3725
  · decide
def state3755 := stateFrom [21, 1, 0] 135266562 2097280
def cert3755 : SearchTree := .node [(23, .node [(15, .node [])]), (24, .node []), (26, .node [])]
theorem tree3755 : Closed state3755 := by
  apply closeTree state3755 [] cert3755
  · simp
  · decide
def state3791 := stateFrom [22, 1, 0] 136315010 4194368
def cert3791 : SearchTree := .node [(24, .node []), (25, .node [(18, .node []), (26, .node [])]), (26, .node [(19, .node []), (23, .node [])])]
theorem tree3791 : Closed state3791 := by
  apply closeTree state3791 [] cert3791
  · simp
  · decide
def state3817 := stateFrom [24, 1, 0] 142606370 16777232
def cert3817 : SearchTree := .node [(26, .node [(21, .node [])])]
theorem tree3817 : Closed state3817 := by
  apply closeTree state3817 [] cert3817
  · simp
  · decide
def state3818 := stateFrom [25, 1, 0] 150994962 33554440
def cert3818 : SearchTree := .node []
theorem tree3818 : Closed state3818 := by
  apply closeTree state3818 [] cert3818
  · simp
  · decide
def state3819 := stateFrom [26, 1, 0] 167772170 67108868
def cert3819 : SearchTree := .node []
theorem tree3819 : Closed state3819 := by
  apply closeTree state3819 [] cert3819
  · simp
  · decide
def state3820 := stateFrom [1, 0] 134217730 0
def cert3820 : SearchTree := .node [(2, .hole 0), (3, .hole 1), (4, .hole 2), (5, .hole 3), (6, .hole 4), (7, .hole 5), (8, .hole 6), (9, .hole 7), (10, .hole 8), (11, .hole 9), (12, .hole 10), (13, .hole 11), (14, .hole 12), (15, .hole 13), (16, .hole 14), (17, .hole 15), (18, .hole 16), (19, .node [(21, .node []), (22, .node []), (23, .node []), (25, .node []), (26, .node [])]), (20, .hole 17), (21, .hole 18), (22, .hole 19), (23, .node [(25, .node [])]), (24, .hole 20), (25, .hole 21), (26, .hole 22)]
theorem tree3820 : Closed state3820 := by
  apply closeTree state3820 [state690, state1018, state1283, state1527, state1757, state1956, state2159, state2357, state2549, state2698, state2865, state3008, state3156, state3329, state3445, state3524, state3610, state3726, state3755, state3791, state3817, state3818, state3819] cert3820
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree690
    · exact tree1018
    · exact tree1283
    · exact tree1527
    · exact tree1757
    · exact tree1956
    · exact tree2159
    · exact tree2357
    · exact tree2549
    · exact tree2698
    · exact tree2865
    · exact tree3008
    · exact tree3156
    · exact tree3329
    · exact tree3445
    · exact tree3524
    · exact tree3610
    · exact tree3726
    · exact tree3755
    · exact tree3791
    · exact tree3817
    · exact tree3818
    · exact tree3819
  · decide
def state3840 := stateFrom [24, 7, 5, 6, 3, 2, 0] 218103830 49155816
def cert3840 : SearchTree := .node [(20, .node [(23, .node []), (25, .node [])]), (22, .node [(25, .node [(21, .node [])])]), (23, .node []), (25, .node [])]
theorem tree3840 : Closed state3840 := by
  apply closeTree state3840 [] cert3840
  · simp
  · decide
def state3841 := stateFrom [7, 5, 6, 3, 2, 0] 218103830 48234728
def cert3841 : SearchTree := .node [(24, .hole 0)]
theorem tree3841 : Closed state3841 := by
  apply closeTree state3841 [state3840] cert3841
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3840
  · decide
def state3851 := stateFrom [5, 6, 3, 2, 0] 218103830 46137448
def cert3851 : SearchTree := .node [(7, .hole 0)]
theorem tree3851 : Closed state3851 := by
  apply closeTree state3851 [state3841] cert3851
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3841
  · decide
end E34C.Sorted28

namespace E34C.Sorted28
set_option maxRecDepth 10000
def state3875 := stateFrom [6, 3, 2, 0] 218103830 37748808
def cert3875 : SearchTree := .node [(5, .hole 0), (7, .node []), (8, .node [])]
theorem tree3875 : Closed state3875 := by
  apply closeTree state3875 [state3851] cert3875
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3851
  · decide
def state3950 := stateFrom [11, 3, 2, 0] 201851398 34736392
def cert3950 : SearchTree := .node [(12, .node [])]
theorem tree3950 : Closed state3950 := by
  apply closeTree state3950 [] cert3950
  · simp
  · decide
def state3961 := stateFrom [12, 3, 2, 0] 201589766 34148872
def cert3961 : SearchTree := .node [(13, .node [])]
theorem tree3961 : Closed state3961 := by
  apply closeTree state3961 [] cert3961
  · simp
  · decide
def state3974 := stateFrom [13, 3, 2, 0] 201459718 33858568
def cert3974 : SearchTree := .node [(14, .node [])]
theorem tree3974 : Closed state3974 := by
  apply closeTree state3974 [] cert3974
  · simp
  · decide
def state3986 := stateFrom [14, 3, 2, 0] 201396230 33703944
def cert3986 : SearchTree := .node [(15, .node [])]
theorem tree3986 : Closed state3986 := by
  apply closeTree state3986 [] cert3986
  · simp
  · decide
def state4001 := stateFrom [16, 3, 2, 0] 201342982 33665032
def cert4001 : SearchTree := .node [(5, .node []), (17, .node [])]
theorem tree4001 : Closed state4001 := by
  apply closeTree state4001 [] cert4001
  · simp
  · decide
def state4031 := stateFrom [26, 18, 16, 17, 3, 2, 0] 201367558 60776248
def cert4031 : SearchTree := .node [(11, .node [(25, .node [(12, .node [])])]), (24, .node []), (25, .node [])]
theorem tree4031 : Closed state4031 := by
  apply closeTree state4031 [] cert4031
  · simp
  · decide
def state4038 := stateFrom [18, 16, 17, 3, 2, 0] 201367558 34036744
def cert4038 : SearchTree := .node [(13, .node [(11, .node []), (12, .node [])]), (26, .hole 0), (27, .node [(12, .node []), (25, .node [])])]
theorem tree4038 : Closed state4038 := by
  apply closeTree state4038 [state4031] cert4038
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4031
  · decide
def state4042 := stateFrom [16, 17, 3, 2, 0] 201367558 33773576
def cert4042 : SearchTree := .node [(18, .hole 0)]
theorem tree4042 : Closed state4042 := by
  apply closeTree state4042 [state4038] cert4042
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4038
  · decide
def state4055 := stateFrom [17, 3, 2, 0] 201367558 33703944
def cert4055 : SearchTree := .node [(5, .node []), (16, .hole 0), (18, .node []), (19, .node [])]
theorem tree4055 : Closed state4055 := by
  apply closeTree state4055 [state4042] cert4055
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4042
  · decide
def state4074 := stateFrom [18, 3, 2, 0] 201396230 33858568
def cert4074 : SearchTree := .node [(17, .node [(19, .node [(27, .node [(13, .node [])])])]), (19, .node [])]
theorem tree4074 : Closed state4074 := by
  apply closeTree state4074 [] cert4074
  · simp
  · decide
def state4085 := stateFrom [19, 3, 2, 0] 201459718 34148872
def cert4085 : SearchTree := .node [(20, .node [])]
theorem tree4085 : Closed state4085 := by
  apply closeTree state4085 [] cert4085
  · simp
  · decide
def state4095 := stateFrom [20, 3, 2, 0] 201589766 34736392
def cert4095 : SearchTree := .node [(21, .node []), (22, .node [])]
theorem tree4095 : Closed state4095 := by
  apply closeTree state4095 [] cert4095
  · simp
  · decide
def state4111 := stateFrom [21, 3, 2, 0] 201851398 35914888
def cert4111 : SearchTree := .node [(12, .node []), (22, .node [])]
theorem tree4111 : Closed state4111 := by
  apply closeTree state4111 [] cert4111
  · simp
  · decide
def state4121 := stateFrom [22, 3, 2, 0] 202375430 38273608
def cert4121 : SearchTree := .node [(23, .node [])]
theorem tree4121 : Closed state4121 := by
  apply closeTree state4121 [] cert4121
  · simp
  · decide
def state4133 := stateFrom [23, 3, 2, 0] 203423878 42991912
def cert4133 : SearchTree := .node [(24, .node [])]
theorem tree4133 : Closed state4133 := by
  apply closeTree state4133 [] cert4133
  · simp
  · decide
def state4144 := stateFrom [24, 3, 2, 0] 205520966 52428952
def cert4144 : SearchTree := .node [(25, .node [])]
theorem tree4144 : Closed state4144 := by
  apply closeTree state4144 [] cert4144
  · simp
  · decide
def state4158 := stateFrom [25, 3, 2, 0] 209715238 37748808
def cert4158 : SearchTree := .node []
theorem tree4158 : Closed state4158 := by
  apply closeTree state4158 [] cert4158
  · simp
  · decide
def state4159 := stateFrom [3, 2, 0] 201326598 33554440
def cert4159 : SearchTree := .node [(6, .hole 0), (7, .node [(8, .node [])]), (8, .node [(9, .node [])]), (9, .node [(10, .node [])]), (10, .node [(11, .node [])]), (11, .hole 1), (12, .hole 2), (13, .hole 3), (14, .hole 4), (16, .hole 5), (17, .hole 6), (18, .hole 7), (19, .hole 8), (20, .hole 9), (21, .hole 10), (22, .hole 11), (23, .hole 12), (24, .hole 13), (25, .hole 14)]
theorem tree4159 : Closed state4159 := by
  apply closeTree state4159 [state3875, state3950, state3961, state3974, state3986, state4001, state4055, state4074, state4085, state4095, state4111, state4121, state4133, state4144, state4158] cert4159
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3875
    · exact tree3950
    · exact tree3961
    · exact tree3974
    · exact tree3986
    · exact tree4001
    · exact tree4055
    · exact tree4074
    · exact tree4085
    · exact tree4095
    · exact tree4111
    · exact tree4121
    · exact tree4133
    · exact tree4144
    · exact tree4158
  · decide
def state4224 := stateFrom [8, 4, 2, 0] 71303236 17826064
def cert4224 : SearchTree := .node [(7, .node []), (10, .node []), (14, .node []), (20, .node [])]
theorem tree4224 : Closed state4224 := by
  apply closeTree state4224 [] cert4224
  · simp
  · decide
def state4249 := stateFrom [9, 4, 2, 0] 69206148 25690672
def cert4249 : SearchTree := .node [(6, .node []), (11, .node [(25, .node [])]), (25, .node [])]
theorem tree4249 : Closed state4249 := by
  apply closeTree state4249 [] cert4249
  · simp
  · decide
def state4259 := stateFrom [10, 4, 2, 0] 68157700 21234768
def cert4259 : SearchTree := .node [(12, .node []), (18, .node []), (24, .node [])]
theorem tree4259 : Closed state4259 := by
  apply closeTree state4259 [] cert4259
  · simp
  · decide
def state4279 := stateFrom [11, 4, 2, 0] 67633668 19007632
def cert4279 : SearchTree := .node [(6, .node []), (13, .node []), (20, .node []), (23, .node [])]
theorem tree4279 : Closed state4279 := by
  apply closeTree state4279 [] cert4279
  · simp
  · decide
def state4287 := stateFrom [12, 4, 2, 0] 67372036 17895696
def cert4287 : SearchTree := .node [(14, .node []), (22, .node [])]
theorem tree4287 : Closed state4287 := by
  apply closeTree state4287 [] cert4287
  · simp
  · decide
def state4314 := stateFrom [13, 4, 2, 0] 67241988 17342992
def cert4314 : SearchTree := .node [(6, .node []), (15, .node []), (21, .node []), (24, .node [])]
theorem tree4314 : Closed state4314 := by
  apply closeTree state4314 [] cert4314
  · simp
  · decide
def state4327 := stateFrom [14, 4, 2, 0] 67178500 17056784
def cert4327 : SearchTree := .node [(6, .node []), (9, .node []), (20, .node [])]
theorem tree4327 : Closed state4327 := by
  apply closeTree state4327 [] cert4327
  · simp
  · decide
def state4367 := stateFrom [24, 16, 4, 2, 0] 68174084 21041232
def cert4367 : SearchTree := .node []
theorem tree4367 : Closed state4367 := by
  apply closeTree state4367 [] cert4367
  · simp
  · decide
def state4368 := stateFrom [16, 4, 2, 0] 67125252 16846864
def cert4368 : SearchTree := .node [(1, .node []), (5, .node []), (6, .node [(24, .node [])]), (10, .node []), (11, .node [(18, .node [])]), (18, .node []), (24, .hole 0)]
theorem tree4368 : Closed state4368 := by
  apply closeTree state4368 [state4367] cert4368
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4367
  · decide
def state4384 := stateFrom [18, 4, 2, 0] 67178500 17056784
def cert4384 : SearchTree := .node [(5, .node []), (6, .node []), (11, .node []), (20, .node [])]
theorem tree4384 : Closed state4384 := by
  apply closeTree state4384 [] cert4384
  · simp
  · decide
def state4396 := stateFrom [20, 4, 2, 0] 67372036 17895696
def cert4396 : SearchTree := .node [(6, .node []), (14, .node []), (22, .node [])]
theorem tree4396 : Closed state4396 := by
  apply closeTree state4396 [] cert4396
  · simp
  · decide
def state4407 := stateFrom [22, 4, 2, 0] 68157700 21234768
def cert4407 : SearchTree := .node [(6, .node []), (24, .node [])]
theorem tree4407 : Closed state4407 := by
  apply closeTree state4407 [] cert4407
  · simp
  · decide
def state4417 := stateFrom [24, 4, 2, 0] 71303236 17826064
def cert4417 : SearchTree := .node [(10, .node []), (14, .node []), (18, .node [])]
theorem tree4417 : Closed state4417 := by
  apply closeTree state4417 [] cert4417
  · simp
  · decide
def state4418 := stateFrom [4, 2, 0] 67108868 16777232
def cert4418 : SearchTree := .node [(5, .node [(7, .node [])]), (7, .node [(6, .node []), (9, .node []), (12, .node []), (27, .node [])]), (8, .hole 0), (9, .hole 1), (10, .hole 2), (11, .hole 3), (12, .hole 4), (13, .hole 5), (14, .hole 6), (16, .hole 7), (18, .hole 8), (20, .hole 9), (22, .hole 10), (24, .hole 11)]
theorem tree4418 : Closed state4418 := by
  apply closeTree state4418 [state4224, state4249, state4259, state4279, state4287, state4314, state4327, state4368, state4384, state4396, state4407, state4417] cert4418
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree4224
    · exact tree4249
    · exact tree4259
    · exact tree4279
    · exact tree4287
    · exact tree4314
    · exact tree4327
    · exact tree4368
    · exact tree4384
    · exact tree4396
    · exact tree4407
    · exact tree4417
  · decide
end E34C.Sorted28
