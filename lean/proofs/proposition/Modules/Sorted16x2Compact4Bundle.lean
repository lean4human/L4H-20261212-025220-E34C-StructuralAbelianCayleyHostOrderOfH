import Sorted16x2Compact2Bundle

namespace E34C.Sorted16x2
set_option maxRecDepth 10000
def state2496 := stateFrom [11, 1, 2, 0] 3254780428 12585986
def cert2496 : SearchTree := .node [(8, .node [])]
theorem tree2496 : Closed state2496 := by
  apply closeTree state2496 [] cert2496
  · simp
  · decide
def state2519 := stateFrom [12, 1, 2, 0] 3225420812 3158018
def cert2519 : SearchTree := .node [(11, .node [])]
theorem tree2519 : Closed state2519 := by
  apply closeTree state2519 [] cert2519
  · simp
  · decide
def state2551 := stateFrom [13, 1, 2, 0] 3229616140 3158018
def cert2551 : SearchTree := .node [(10, .node []), (14, .node []), (22, .node [])]
theorem tree2551 : Closed state2551 := by
  apply closeTree state2551 [] cert2551
  · simp
  · decide
def state2575 := stateFrom [14, 1, 2, 0] 3222278156 835586
def cert2575 : SearchTree := .node [(13, .node []), (16, .node []), (17, .node [])]
theorem tree2575 : Closed state2575 := by
  apply closeTree state2575 [] cert2575
  · simp
  · decide
def state2604 := stateFrom [15, 1, 2, 0] 3223330828 835586
def cert2604 : SearchTree := .node [(12, .node []), (16, .node []), (17, .node [])]
theorem tree2604 : Closed state2604 := by
  apply closeTree state2604 [] cert2604
  · simp
  · decide
def state2642 := stateFrom [16, 1, 2, 0] 3221504012 196610
def cert2642 : SearchTree := .node [(15, .node [(19, .node [])]), (19, .node []), (21, .node [])]
theorem tree2642 : Closed state2642 := by
  apply closeTree state2642 [] cert2642
  · simp
  · decide
def state2709 := stateFrom [17, 1, 2, 0] 3221782540 196610
def cert2709 : SearchTree := .node [(8, .node []), (9, .node []), (14, .node [(18, .node [])]), (18, .node []), (20, .node []), (24, .node []), (25, .node [])]
theorem tree2709 : Closed state2709 := by
  apply closeTree state2709 [] cert2709
  · simp
  · decide
def state2743 := stateFrom [18, 1, 2, 0] 3221291020 835586
def cert2743 : SearchTree := .node [(17, .node []), (20, .node []), (21, .node [])]
theorem tree2743 : Closed state2743 := by
  apply closeTree state2743 [] cert2743
  · simp
  · decide
def state2783 := stateFrom [19, 1, 2, 0] 3221356556 835586
def cert2783 : SearchTree := .node [(16, .node []), (20, .node []), (21, .node [])]
theorem tree2783 : Closed state2783 := by
  apply closeTree state2783 [] cert2783
  · simp
  · decide
def state2806 := stateFrom [20, 1, 2, 0] 3221504012 3158018
def cert2806 : SearchTree := .node [(17, .node []), (19, .node [])]
theorem tree2806 : Closed state2806 := by
  apply closeTree state2806 [] cert2806
  · simp
  · decide
def state2836 := stateFrom [21, 1, 2, 0] 3221782540 3158018
def cert2836 : SearchTree := .node [(16, .node []), (18, .node []), (22, .node [])]
theorem tree2836 : Closed state2836 := by
  apply closeTree state2836 [] cert2836
  · simp
  · decide
def state2856 := stateFrom [22, 1, 2, 0] 3222278156 12585986
def cert2856 : SearchTree := .node [(21, .node []), (25, .node [])]
theorem tree2856 : Closed state2856 := by
  apply closeTree state2856 [] cert2856
  · simp
  · decide
def state2880 := stateFrom [23, 1, 2, 0] 3223330828 12585986
def cert2880 : SearchTree := .node [(20, .node []), (25, .node [])]
theorem tree2880 : Closed state2880 := by
  apply closeTree state2880 [] cert2880
  · simp
  · decide
def state2895 := stateFrom [24, 1, 2, 0] 3225420812 50332418
def cert2895 : SearchTree := .node [(23, .node [])]
theorem tree2895 : Closed state2895 := by
  apply closeTree state2895 [] cert2895
  · simp
  · decide
def state2920 := stateFrom [25, 1, 2, 0] 3229616140 50332418
def cert2920 : SearchTree := .node [(12, .node []), (22, .node []), (28, .node []), (29, .node [])]
theorem tree2920 : Closed state2920 := by
  apply closeTree state2920 [] cert2920
  · simp
  · decide
def state2950 := stateFrom [26, 1, 2, 0] 3238002956 201326786
def cert2950 : SearchTree := .node [(25, .node [(28, .node []), (29, .node [])]), (28, .node []), (29, .node [])]
theorem tree2950 : Closed state2950 := by
  apply closeTree state2950 [] cert2950
  · simp
  · decide
def state2966 := stateFrom [27, 1, 2, 0] 3254780428 201326786
def cert2966 : SearchTree := .node [(24, .node []), (28, .node []), (29, .node [])]
theorem tree2966 : Closed state2966 := by
  apply closeTree state2966 [] cert2966
  · simp
  · decide
def state2991 := stateFrom [28, 1, 2, 0] 3288334412 805306418
def cert2991 : SearchTree := .node [(7, .node []), (27, .node [])]
theorem tree2991 : Closed state2991 := by
  apply closeTree state2991 [] cert2991
  · simp
  · decide
def state3018 := stateFrom [29, 1, 2, 0] 3355443340 805306418
def cert3018 : SearchTree := .node [(6, .node []), (26, .node [])]
theorem tree3018 : Closed state3018 := by
  apply closeTree state3018 [] cert3018
  · simp
  · decide
def state3019 := stateFrom [1, 2, 0] 3221225484 2
def cert3019 : SearchTree := .node [(4, .node [(6, .node []), (7, .node []), (16, .node []), (17, .node []), (20, .node []), (21, .node [])]), (5, .hole 0), (6, .hole 1), (7, .hole 2), (8, .hole 3), (9, .hole 4), (10, .hole 5), (11, .hole 6), (12, .hole 7), (13, .hole 8), (14, .hole 9), (15, .hole 10), (16, .hole 11), (17, .hole 12), (18, .hole 13), (19, .hole 14), (20, .hole 15), (21, .hole 16), (22, .hole 17), (23, .hole 18), (24, .hole 19), (25, .hole 20), (26, .hole 21), (27, .hole 22), (28, .hole 23), (29, .hole 24)]
theorem tree3019 : Closed state3019 := by
  apply closeTree state3019 [state2313, state2349, state2390, state2411, state2434, state2473, state2496, state2519, state2551, state2575, state2604, state2642, state2709, state2743, state2783, state2806, state2836, state2856, state2880, state2895, state2920, state2950, state2966, state2991, state3018] cert3019
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2313
    · exact tree2349
    · exact tree2390
    · exact tree2411
    · exact tree2434
    · exact tree2473
    · exact tree2496
    · exact tree2519
    · exact tree2551
    · exact tree2575
    · exact tree2604
    · exact tree2642
    · exact tree2709
    · exact tree2743
    · exact tree2783
    · exact tree2806
    · exact tree2836
    · exact tree2856
    · exact tree2880
    · exact tree2895
    · exact tree2920
    · exact tree2950
    · exact tree2966
    · exact tree2991
    · exact tree3018
  · decide
def state3059 := stateFrom [15, 20, 5, 4, 3, 2, 0] 1074495494 3103030456
def cert3059 : SearchTree := .node [(13, .node [(14, .node []), (31, .node [])]), (14, .node [(28, .node [])]), (28, .node [(31, .node [])]), (31, .node [])]
theorem tree3059 : Closed state3059 := by
  apply closeTree state3059 [] cert3059
  · simp
  · decide
def state3080 := stateFrom [30, 20, 5, 4, 3, 2, 0] 1074495494 3159643384
def cert3080 : SearchTree := .node [(13, .node [(14, .node []), (31, .node [])]), (14, .node [(28, .node [])]), (28, .node [(31, .node [])]), (31, .node [])]
theorem tree3080 : Closed state3080 := by
  apply closeTree state3080 [] cert3080
  · simp
  · decide
def state3081 := stateFrom [20, 5, 4, 3, 2, 0] 1074495494 2954121272
def cert3081 : SearchTree := .node [(15, .hole 0), (30, .hole 1)]
theorem tree3081 : Closed state3081 := by
  apply closeTree state3081 [state3059, state3080] cert3081
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree3059
    · exact tree3080
  · decide
def state3103 := stateFrom [14, 21, 5, 4, 3, 2, 0] 1074216966 3103308984
def cert3103 : SearchTree := .node [(12, .node [(15, .node []), (31, .node [])]), (15, .node [(28, .node [])]), (28, .node [(31, .node [])]), (31, .node [])]
theorem tree3103 : Closed state3103 := by
  apply closeTree state3103 [] cert3103
  · simp
  · decide
def state3126 := stateFrom [30, 21, 5, 4, 3, 2, 0] 1074216966 3165169912
def cert3126 : SearchTree := .node [(12, .node [(15, .node []), (31, .node [])]), (15, .node [(28, .node [])]), (28, .node [(31, .node [])]), (31, .node [])]
theorem tree3126 : Closed state3126 := by
  apply closeTree state3126 [] cert3126
  · simp
  · decide
def state3127 := stateFrom [21, 5, 4, 3, 2, 0] 1074216966 2955452472
def cert3127 : SearchTree := .node [(14, .hole 0), (30, .hole 1)]
theorem tree3127 : Closed state3127 := by
  apply closeTree state3127 [state3103, state3126] cert3127
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree3103
    · exact tree3126
  · decide
def state3146 := stateFrom [5, 4, 3, 2, 0] 1073741830 2952790072
def cert3146 : SearchTree := .node [(14, .node []), (15, .node []), (20, .hole 0), (21, .hole 1), (24, .node []), (25, .node [])]
theorem tree3146 : Closed state3146 := by
  apply closeTree state3146 [state3081, state3127] cert3146
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree3081
    · exact tree3127
  · decide
end E34C.Sorted16x2

namespace E34C.Sorted16x2
set_option maxRecDepth 10000
def state3224 := stateFrom [15, 4, 3, 2, 0] 1083185158 2418581528
def cert3224 : SearchTree := .node [(24, .node [(11, .node [(10, .node [])]), (20, .node [])])]
theorem tree3224 : Closed state3224 := by
  apply closeTree state3224 [] cert3224
  · simp
  · decide
def state3238 := stateFrom [17, 4, 3, 2, 0] 1076125702 2416607256
def cert3238 : SearchTree := .node []
theorem tree3238 : Closed state3238 := by
  apply closeTree state3238 [] cert3238
  · simp
  · decide
def state3242 := stateFrom [20, 4, 3, 2, 0] 1074364422 2417250328
def cert3242 : SearchTree := .node []
theorem tree3242 : Closed state3242 := by
  apply closeTree state3242 [] cert3242
  · simp
  · decide
def state3248 := stateFrom [21, 4, 3, 2, 0] 1074151430 2418581528
def cert3248 : SearchTree := .node []
theorem tree3248 : Closed state3248 := by
  apply closeTree state3248 [] cert3248
  · simp
  · decide
def state3250 := stateFrom [22, 4, 3, 2, 0] 1076125702 2421167128
def cert3250 : SearchTree := .node []
theorem tree3250 : Closed state3250 := by
  apply closeTree state3250 [] cert3250
  · simp
  · decide
def state3254 := stateFrom [23, 4, 3, 2, 0] 1075351558 2426415128
def cert3254 : SearchTree := .node []
theorem tree3254 : Closed state3254 := by
  apply closeTree state3254 [] cert3254
  · simp
  · decide
def state3255 := stateFrom [24, 4, 3, 2, 0] 1083185158 2436891928
def cert3255 : SearchTree := .node []
theorem tree3255 : Closed state3255 := by
  apply closeTree state3255 [] cert3255
  · simp
  · decide
def state3257 := stateFrom [25, 4, 3, 2, 0] 1080042502 2457864728
def cert3257 : SearchTree := .node []
theorem tree3257 : Closed state3257 := by
  apply closeTree state3257 [] cert3257
  · simp
  · decide
def state3258 := stateFrom [26, 4, 3, 2, 0] 1111492102 2499805528
def cert3258 : SearchTree := .node []
theorem tree3258 : Closed state3258 := by
  apply closeTree state3258 [] cert3258
  · simp
  · decide
def state3259 := stateFrom [27, 4, 3, 2, 0] 1098909958 2583691928
def cert3259 : SearchTree := .node []
theorem tree3259 : Closed state3259 := by
  apply closeTree state3259 [] cert3259
  · simp
  · decide
def state3260 := stateFrom [28, 4, 3, 2, 0] 1224737158 2483028056
def cert3260 : SearchTree := .node []
theorem tree3260 : Closed state3260 := by
  apply closeTree state3260 [] cert3260
  · simp
  · decide
def state3261 := stateFrom [29, 4, 3, 2, 0] 1174405702 3087007928
def cert3261 : SearchTree := .node []
theorem tree3261 : Closed state3261 := by
  apply closeTree state3261 [] cert3261
  · simp
  · decide
def state3262 := stateFrom [4, 3, 2, 0] 1073741830 2415919128
def cert3262 : SearchTree := .node [(5, .hole 0), (6, .node []), (9, .node []), (10, .node []), (11, .node []), (12, .node []), (13, .node []), (14, .node []), (15, .hole 1), (16, .node []), (17, .hole 2), (20, .hole 3), (21, .hole 4), (22, .hole 5), (23, .hole 6), (24, .hole 7), (25, .hole 8), (26, .hole 9), (27, .hole 10), (28, .hole 11), (29, .hole 12)]
theorem tree3262 : Closed state3262 := by
  apply closeTree state3262 [state3146, state3224, state3238, state3242, state3248, state3250, state3254, state3255, state3257, state3258, state3259, state3260, state3261] cert3262
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3146
    · exact tree3224
    · exact tree3238
    · exact tree3242
    · exact tree3248
    · exact tree3250
    · exact tree3254
    · exact tree3255
    · exact tree3257
    · exact tree3258
    · exact tree3259
    · exact tree3260
    · exact tree3261
  · decide
def state3332 := stateFrom [6, 3, 2, 0] 1342177302 2751463528
def cert3332 : SearchTree := .node [(7, .node [(31, .node [(28, .node [])])]), (8, .node []), (10, .node []), (18, .node []), (19, .node []), (31, .node [])]
theorem tree3332 : Closed state3332 := by
  apply closeTree state3332 [] cert3332
  · simp
  · decide
def state3418 := stateFrom [8, 3, 2, 0] 1140850758 2298478984
def cert3418 : SearchTree := .node [(9, .node []), (10, .node []), (14, .node []), (29, .node [])]
theorem tree3418 : Closed state3418 := by
  apply closeTree state3418 [] cert3418
  · simp
  · decide
def state3470 := stateFrom [9, 3, 2, 0] 1207959686 2248147528
def cert3470 : SearchTree := .node [(5, .node []), (8, .node []), (11, .node []), (14, .node []), (28, .node [])]
theorem tree3470 : Closed state3470 := by
  apply closeTree state3470 [] cert3470
  · simp
  · decide
def state3508 := stateFrom [11, 10, 3, 2, 0] 1090519302 2193624584
def cert3508 : SearchTree := .node [(27, .node [(16, .node [(14, .node [])]), (17, .node [(15, .node [])]), (24, .node [(22, .node [])])])]
theorem tree3508 : Closed state3508 := by
  apply closeTree state3508 [] cert3508
  · simp
  · decide
def state3532 := stateFrom [10, 3, 2, 0] 1090519302 2185233928
def cert3532 : SearchTree := .node [(5, .node []), (11, .hole 0), (12, .node []), (18, .node []), (27, .node [])]
theorem tree3532 : Closed state3532 := by
  apply closeTree state3532 [state3508] cert3532
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3508
  · decide
def state3592 := stateFrom [10, 11, 3, 2, 0] 1107296774 2176847112
def cert3592 : SearchTree := .node [(26, .node [(16, .node [(14, .node [])]), (17, .node [(15, .node [])]), (25, .node [(23, .node [])])])]
theorem tree3592 : Closed state3592 := by
  apply closeTree state3592 [] cert3592
  · simp
  · decide
def state3624 := stateFrom [11, 3, 2, 0] 1107296774 2172651784
def cert3624 : SearchTree := .node [(5, .node []), (6, .node []), (7, .node []), (10, .hole 0), (13, .node []), (18, .node []), (22, .node []), (23, .node []), (26, .node [])]
theorem tree3624 : Closed state3624 := by
  apply closeTree state3624 [state3592] cert3624
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3592
  · decide
def state3673 := stateFrom [12, 3, 2, 0] 1077937158 2156926984
def cert3673 : SearchTree := .node [(5, .node []), (13, .node []), (14, .node []), (25, .node [])]
theorem tree3673 : Closed state3673 := by
  apply closeTree state3673 [] cert3673
  · simp
  · decide
def state3721 := stateFrom [13, 3, 2, 0] 1082132486 2153784328
def cert3721 : SearchTree := .node [(5, .node []), (12, .node []), (15, .node [])]
theorem tree3721 : Closed state3721 := by
  apply closeTree state3721 [] cert3721
  · simp
  · decide
def state3762 := stateFrom [19, 14, 3, 2, 0] 1611730982 2150555656
def cert3762 : SearchTree := .node []
theorem tree3762 : Closed state3762 := by
  apply closeTree state3762 [] cert3762
  · simp
  · decide
def state3766 := stateFrom [23, 14, 3, 2, 0] 1108349446 2158258184
def cert3766 : SearchTree := .node []
theorem tree3766 : Closed state3766 := by
  apply closeTree state3766 [] cert3766
  · simp
  · decide
def state3770 := stateFrom [14, 3, 2, 0] 1074794502 2149867528
def cert3770 : SearchTree := .node [(5, .node [(15, .node [(10, .node []), (11, .node [(21, .node [])])])]), (15, .node []), (16, .node []), (18, .node []), (19, .hole 0), (23, .hole 1)]
theorem tree3770 : Closed state3770 := by
  apply closeTree state3770 [state3762, state3766] cert3770
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree3762
    · exact tree3766
  · decide
def state3826 := stateFrom [17, 15, 3, 2, 0] 1076125702 2149224456
def cert3826 : SearchTree := .node []
theorem tree3826 : Closed state3826 := by
  apply closeTree state3826 [] cert3826
  · simp
  · decide
def state3830 := stateFrom [18, 15, 3, 2, 0] 1612849190 2149437448
def cert3830 : SearchTree := .node []
theorem tree3830 : Closed state3830 := by
  apply closeTree state3830 [] cert3830
  · simp
  · decide
def state3836 := stateFrom [19, 15, 3, 2, 0] 1344348182 2149224456
def cert3836 : SearchTree := .node []
theorem tree3836 : Closed state3836 := by
  apply closeTree state3836 [] cert3836
  · simp
  · decide
def state3840 := stateFrom [22, 15, 3, 2, 0] 1109402118 2153288712
def cert3840 : SearchTree := .node []
theorem tree3840 : Closed state3840 := by
  apply closeTree state3840 [] cert3840
  · simp
  · decide
def state3843 := stateFrom [24, 15, 3, 2, 0] 1084237830 2170066184
def cert3843 : SearchTree := .node []
theorem tree3843 : Closed state3843 := by
  apply closeTree state3843 [] cert3843
  · simp
  · decide
def state3846 := stateFrom [25, 15, 3, 2, 0] 1080042502 2191038984
def cert3846 : SearchTree := .node []
theorem tree3846 : Closed state3846 := by
  apply closeTree state3846 [] cert3846
  · simp
  · decide
def state3850 := stateFrom [15, 3, 2, 0] 1075847174 2149093384
def cert3850 : SearchTree := .node [(5, .node [(14, .node [(10, .node []), (11, .node [(20, .node [])])])]), (8, .node []), (9, .node []), (14, .node []), (17, .hole 0), (18, .hole 1), (19, .hole 2), (22, .hole 3), (24, .hole 4), (25, .hole 5)]
theorem tree3850 : Closed state3850 := by
  apply closeTree state3850 [state3826, state3830, state3836, state3840, state3843, state3846] cert3850
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3826
    · exact tree3830
    · exact tree3836
    · exact tree3840
    · exact tree3843
    · exact tree3846
  · decide
def state3886 := stateFrom [16, 3, 2, 0] 1074020358 2148106248
def cert3886 : SearchTree := .node [(5, .node []), (17, .node []), (21, .node [])]
theorem tree3886 : Closed state3886 := by
  apply closeTree state3886 [] cert3886
  · simp
  · decide
def state3929 := stateFrom [17, 3, 2, 0] 1074298886 2147893256
def cert3929 : SearchTree := .node [(5, .node []), (16, .node []), (20, .node [])]
theorem tree3929 : Closed state3929 := by
  apply closeTree state3929 [] cert3929
  · simp
  · decide
def state3991 := stateFrom [23, 18, 3, 2, 0] 1611730982 2158389256
def cert3991 : SearchTree := .node []
theorem tree3991 : Closed state3991 := by
  apply closeTree state3991 [] cert3991
  · simp
  · decide
def state3996 := stateFrom [31, 18, 3, 2, 0] 1344348182 2684764200
def cert3996 : SearchTree := .node []
theorem tree3996 : Closed state3996 := by
  apply closeTree state3996 [] cert3996
  · simp
  · decide
end E34C.Sorted16x2
