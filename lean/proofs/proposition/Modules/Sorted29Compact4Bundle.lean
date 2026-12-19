import Sorted29Compact2Bundle

namespace E34C.Sorted29
set_option maxRecDepth 10000
def state3041 := stateFrom [19, 12, 1, 0] 268699650 4854912
def cert3041 : SearchTree := .node [(8, .node []), (13, .node []), (20, .node []), (23, .node [])]
theorem tree3041 : Closed state3041 := by
  apply closeTree state3041 [] cert3041
  · simp
  · decide
def state3076 := stateFrom [22, 12, 1, 0] 270797058 4854912
def cert3076 : SearchTree := .node [(4, .node []), (13, .node []), (20, .node []), (23, .node [])]
theorem tree3076 : Closed state3076 := by
  apply closeTree state3076 [] cert3076
  · simp
  · decide
def state3097 := stateFrom [24, 12, 1, 0] 277088322 16912416
def cert3097 : SearchTree := .node [(13, .node []), (25, .node [])]
theorem tree3097 : Closed state3097 := by
  apply closeTree state3097 [] cert3097
  · simp
  · decide
def state3114 := stateFrom [25, 12, 1, 0] 285476898 33763344
def cert3114 : SearchTree := .node [(7, .node [])]
theorem tree3114 : Closed state3114 := by
  apply closeTree state3114 [] cert3114
  · simp
  · decide
def state3125 := stateFrom [26, 12, 1, 0] 302254098 67293192
def cert3125 : SearchTree := .node [(8, .node [])]
theorem tree3125 : Closed state3125 := by
  apply closeTree state3125 [] cert3125
  · simp
  · decide
def state3136 := stateFrom [12, 1, 0] 268699650 135168
def cert3136 : SearchTree := .node [(14, .node [(25, .node [])]), (16, .node [(27, .node [])]), (17, .node []), (19, .hole 0), (20, .node [(22, .node [])]), (22, .hole 1), (24, .hole 2), (25, .hole 3), (26, .hole 4), (27, .node [])]
theorem tree3136 : Closed state3136 := by
  apply closeTree state3136 [state3041, state3076, state3097, state3114, state3125] cert3136
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree3041
    · exact tree3076
    · exact tree3097
    · exact tree3114
    · exact tree3125
  · decide
def state3188 := stateFrom [19, 13, 1, 0] 268834818 8987712
def cert3188 : SearchTree := .node [(8, .node [])]
theorem tree3188 : Closed state3188 := by
  apply closeTree state3188 [] cert3188
  · simp
  · decide
def state3202 := stateFrom [20, 13, 1, 0] 269095938 5317248
def cert3202 : SearchTree := .node [(3, .node [])]
theorem tree3202 : Closed state3202 := by
  apply closeTree state3202 [] cert3202
  · simp
  · decide
def state3224 := stateFrom [21, 13, 1, 0] 269619714 2171136
def cert3224 : SearchTree := .node [(4, .node []), (22, .node [])]
theorem tree3224 : Closed state3224 := by
  apply closeTree state3224 [] cert3224
  · simp
  · decide
def state3243 := stateFrom [22, 13, 1, 0] 270668034 5317248
def cert3243 : SearchTree := .node [(5, .node []), (14, .node [])]
theorem tree3243 : Closed state3243 := by
  apply closeTree state3243 [] cert3243
  · simp
  · decide
def state3261 := stateFrom [23, 13, 1, 0] 272765058 8987712
def cert3261 : SearchTree := .node [(6, .node [])]
theorem tree3261 : Closed state3261 := by
  apply closeTree state3261 [] cert3261
  · simp
  · decide
def state3273 := stateFrom [24, 13, 1, 0] 276959298 17115168
def cert3273 : SearchTree := .node [(25, .node [])]
theorem tree3273 : Closed state3273 := by
  apply closeTree state3273 [] cert3273
  · simp
  · decide
def state3298 := stateFrom [26, 13, 1, 0] 302125074 67182600
def cert3298 : SearchTree := .node [(9, .node []), (14, .node []), (22, .node [])]
theorem tree3298 : Closed state3298 := by
  apply closeTree state3298 [] cert3298
  · simp
  · decide
def state3311 := stateFrom [13, 1, 0] 268570626 73728
def cert3311 : SearchTree := .node [(16, .node []), (18, .node [(6, .node []), (14, .node []), (19, .node [(25, .node [])]), (25, .node [])]), (19, .hole 0), (20, .hole 1), (21, .hole 2), (22, .hole 3), (23, .hole 4), (24, .hole 5), (26, .hole 6), (27, .node [])]
theorem tree3311 : Closed state3311 := by
  apply closeTree state3311 [state3188, state3202, state3224, state3243, state3261, state3273, state3298] cert3311
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3188
    · exact tree3202
    · exact tree3224
    · exact tree3243
    · exact tree3261
    · exact tree3273
    · exact tree3298
  · decide
def state3378 := stateFrom [20, 14, 1, 0] 269034498 9486912
def cert3378 : SearchTree := .node [(4, .node [])]
theorem tree3378 : Closed state3378 := by
  apply closeTree state3378 [] cert3378
  · simp
  · decide
def state3391 := stateFrom [21, 14, 1, 0] 269558274 6340992
def cert3391 : SearchTree := .node []
theorem tree3391 : Closed state3391 := by
  apply closeTree state3391 [] cert3391
  · simp
  · decide
def state3407 := stateFrom [23, 14, 1, 0] 272703618 9486912
def cert3407 : SearchTree := .node [(15, .node [])]
theorem tree3407 : Closed state3407 := by
  apply closeTree state3407 [] cert3407
  · simp
  · decide
def state3421 := stateFrom [24, 14, 1, 0] 276897858 17351712
def cert3421 : SearchTree := .node [(8, .node [])]
theorem tree3421 : Closed state3421 := by
  apply closeTree state3421 [] cert3421
  · simp
  · decide
def state3431 := stateFrom [25, 14, 1, 0] 285286434 33867792
def cert3431 : SearchTree := .node []
theorem tree3431 : Closed state3431 := by
  apply closeTree state3431 [] cert3431
  · simp
  · decide
def state3446 := stateFrom [26, 14, 1, 0] 302063634 67293192
def cert3446 : SearchTree := .node [(10, .node []), (27, .node [])]
theorem tree3446 : Closed state3446 := by
  apply closeTree state3446 [] cert3446
  · simp
  · decide
def state3447 := stateFrom [14, 1, 0] 268509186 49152
def cert3447 : SearchTree := .node [(17, .node [(4, .node []), (15, .node []), (18, .node []), (27, .node [])]), (18, .node []), (19, .node [(3, .node [])]), (20, .hole 0), (21, .hole 1), (23, .hole 2), (24, .hole 3), (25, .hole 4), (26, .hole 5)]
theorem tree3447 : Closed state3447 := by
  apply closeTree state3447 [state3378, state3391, state3407, state3421, state3431, state3446] cert3447
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3378
    · exact tree3391
    · exact tree3407
    · exact tree3421
    · exact tree3431
    · exact tree3446
  · decide
def state3507 := stateFrom [21, 16, 1, 0] 269533698 18948384
def cert3507 : SearchTree := .node [(6, .node []), (7, .node [])]
theorem tree3507 : Closed state3507 := by
  apply closeTree state3507 [] cert3507
  · simp
  · decide
def state3520 := stateFrom [22, 16, 1, 0] 270582018 12656832
def cert3520 : SearchTree := .node []
theorem tree3520 : Closed state3520 := by
  apply closeTree state3520 [] cert3520
  · simp
  · decide
def state3552 := stateFrom [24, 16, 1, 0] 276873282 18948384
def cert3552 : SearchTree := .node [(9, .node [(10, .node [])]), (10, .node [(17, .node [])]), (17, .node [])]
theorem tree3552 : Closed state3552 := by
  apply closeTree state3552 [] cert3552
  · simp
  · decide
def state3564 := stateFrom [25, 16, 1, 0] 285261858 34677264
def cert3564 : SearchTree := .node [(11, .node []), (26, .node [])]
theorem tree3564 : Closed state3564 := by
  apply closeTree state3564 [] cert3564
  · simp
  · decide
def state3580 := stateFrom [26, 16, 1, 0] 302039058 67707912
def cert3580 : SearchTree := .node [(12, .node []), (21, .node [])]
theorem tree3580 : Closed state3580 := by
  apply closeTree state3580 [] cert3580
  · simp
  · decide
def state3596 := stateFrom [27, 16, 1, 0] 335593482 134555652
def cert3596 : SearchTree := .node [(13, .node [])]
theorem tree3596 : Closed state3596 := by
  apply closeTree state3596 [] cert3596
  · simp
  · decide
def state3597 := stateFrom [16, 1, 0] 268484610 73728
def cert3597 : SearchTree := .node [(18, .node [(4, .node [])]), (19, .node [(5, .node []), (17, .node [])]), (20, .node [(6, .node []), (21, .node [])]), (21, .hole 0), (22, .hole 1), (24, .hole 2), (25, .hole 3), (26, .hole 4), (27, .hole 5)]
theorem tree3597 : Closed state3597 := by
  apply closeTree state3597 [state3507, state3520, state3552, state3564, state3580, state3596] cert3597
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3507
    · exact tree3520
    · exact tree3552
    · exact tree3564
    · exact tree3580
    · exact tree3596
  · decide
def state3652 := stateFrom [21, 17, 1, 0] 269558274 35787024
def cert3652 : SearchTree := .node []
theorem tree3652 : Closed state3652 := by
  apply closeTree state3652 [] cert3652
  · simp
  · decide
def state3663 := stateFrom [22, 17, 1, 0] 270606594 21106848
def cert3663 : SearchTree := .node [(18, .node [])]
theorem tree3663 : Closed state3663 := by
  apply closeTree state3663 [] cert3663
  · simp
  · decide
def state3681 := stateFrom [23, 17, 1, 0] 272703618 8523840
def cert3681 : SearchTree := .node [(10, .node []), (24, .node [])]
theorem tree3681 : Closed state3681 := by
  apply closeTree state3681 [] cert3681
  · simp
  · decide
def state3698 := stateFrom [24, 17, 1, 0] 276897858 21106848
def cert3698 : SearchTree := .node [(11, .node []), (18, .node [])]
theorem tree3698 : Closed state3698 := by
  apply closeTree state3698 [] cert3698
  · simp
  · decide
def state3710 := stateFrom [25, 17, 1, 0] 285286434 35787024
def cert3710 : SearchTree := .node []
theorem tree3710 : Closed state3710 := by
  apply closeTree state3710 [] cert3710
  · simp
  · decide
def state3724 := stateFrom [26, 17, 1, 0] 302063634 68293128
def cert3724 : SearchTree := .node [(18, .node [])]
theorem tree3724 : Closed state3724 := by
  apply closeTree state3724 [] cert3724
  · simp
  · decide
def state3733 := stateFrom [27, 17, 1, 0] 335618058 134878212
def cert3733 : SearchTree := .node []
theorem tree3733 : Closed state3733 := by
  apply closeTree state3733 [] cert3733
  · simp
  · decide
def state3734 := stateFrom [17, 1, 0] 268509186 135168
def cert3734 : SearchTree := .node [(19, .node [(3, .node [(4, .node [])]), (4, .node []), (6, .node [])]), (20, .node [(4, .node []), (7, .node [])]), (21, .hole 0), (22, .hole 1), (23, .hole 2), (24, .hole 3), (25, .hole 4), (26, .hole 5), (27, .hole 6)]
theorem tree3734 : Closed state3734 := by
  apply closeTree state3734 [state3652, state3663, state3681, state3698, state3710, state3724, state3733] cert3734
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3652
    · exact tree3663
    · exact tree3681
    · exact tree3698
    · exact tree3710
    · exact tree3724
    · exact tree3733
  · decide
def state3802 := stateFrom [23, 18, 1, 0] 272765058 25430112
def cert3802 : SearchTree := .node [(6, .node []), (11, .node [])]
theorem tree3802 : Closed state3802 := by
  apply closeTree state3802 [] cert3802
  · simp
  · decide
def state3827 := stateFrom [26, 18, 1, 0] 302125074 69470472
def cert3827 : SearchTree := .node [(14, .node []), (22, .node [])]
theorem tree3827 : Closed state3827 := by
  apply closeTree state3827 [] cert3827
  · simp
  · decide
end E34C.Sorted29

namespace E34C.Sorted29
set_option maxRecDepth 10000
def state3838 := stateFrom [27, 18, 1, 0] 335679498 135531012
def cert3838 : SearchTree := .node []
theorem tree3838 : Closed state3838 := by
  apply closeTree state3838 [] cert3838
  · simp
  · decide
def state3839 := stateFrom [18, 1, 0] 268570626 264192
def cert3839 : SearchTree := .node [(20, .node [(8, .node [])]), (21, .node []), (22, .node [(5, .node []), (10, .node [])]), (23, .hole 0), (25, .node [(19, .node [])]), (26, .hole 1), (27, .hole 2)]
theorem tree3839 : Closed state3839 := by
  apply closeTree state3839 [state3802, state3827, state3838] cert3839
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree3802
    · exact tree3827
    · exact tree3838
  · decide
def state3917 := stateFrom [25, 19, 1, 0] 285476898 42468432
def cert3917 : SearchTree := .node [(7, .node [(8, .node [(17, .node [])])]), (8, .node []), (14, .node []), (20, .node [])]
theorem tree3917 : Closed state3917 := by
  apply closeTree state3917 [] cert3917
  · simp
  · decide
def state3935 := stateFrom [26, 19, 1, 0] 302254098 71828616
def cert3935 : SearchTree := .node [(8, .node []), (15, .node [])]
theorem tree3935 : Closed state3935 := by
  apply closeTree state3935 [] cert3935
  · simp
  · decide
def state3945 := stateFrom [19, 1, 0] 268699650 525312
def cert3945 : SearchTree := .node [(21, .node []), (22, .node []), (23, .node []), (24, .node [(13, .node []), (25, .node [])]), (25, .hole 0), (26, .hole 1), (27, .node [])]
theorem tree3945 : Closed state3945 := by
  apply closeTree state3945 [state3917, state3935] cert3945
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree3917
    · exact tree3935
  · decide
def state4057 := stateFrom [26, 21, 1, 0] 303038994 85983528
def cert4057 : SearchTree := .node [(17, .node []), (22, .node [])]
theorem tree4057 : Closed state4057 := by
  apply closeTree state4057 [] cert4057
  · simp
  · decide
def state4068 := stateFrom [27, 21, 1, 0] 336593418 144703812
def cert4068 : SearchTree := .node [(18, .node []), (24, .node [])]
theorem tree4068 : Closed state4068 := by
  apply closeTree state4068 [] cert4068
  · simp
  · decide
def state4069 := stateFrom [21, 1, 0] 269484546 2097408
def cert4069 : SearchTree := .node [(23, .node [(14, .node [])]), (24, .node []), (25, .node [(16, .node []), (26, .node [])]), (26, .hole 0), (27, .hole 1)]
theorem tree4069 : Closed state4069 := by
  apply closeTree state4069 [state4057, state4068] cert4069
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree4057
    · exact tree4068
  · decide
def state4101 := stateFrom [22, 1, 0] 270532866 4194432
def cert4101 : SearchTree := .node [(24, .node [(16, .node [])]), (25, .node []), (27, .node [])]
theorem tree4101 : Closed state4101 := by
  apply closeTree state4101 [] cert4101
  · simp
  · decide
def state4139 := stateFrom [27, 23, 1, 0] 339738762 176160852
def cert4139 : SearchTree := .node [(20, .node []), (24, .node [])]
theorem tree4139 : Closed state4139 := by
  apply closeTree state4139 [] cert4139
  · simp
  · decide
def state4140 := stateFrom [23, 1, 0] 272629890 8388672
def cert4140 : SearchTree := .node [(25, .node [(18, .node [])]), (26, .node [(19, .node []), (24, .node []), (27, .node [])]), (27, .hole 0)]
theorem tree4140 : Closed state4140 := by
  apply closeTree state4140 [state4139] cert4140
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4139
  · decide
def state4153 := stateFrom [24, 1, 0] 276824130 16777248
def cert4153 : SearchTree := .node [(26, .node [(20, .node [])])]
theorem tree4153 : Closed state4153 := by
  apply closeTree state4153 [] cert4153
  · simp
  · decide
def state4168 := stateFrom [25, 1, 0] 285212706 33554448
def cert4168 : SearchTree := .node [(27, .node [(22, .node [])])]
theorem tree4168 : Closed state4168 := by
  apply closeTree state4168 [] cert4168
  · simp
  · decide
def state4169 := stateFrom [26, 1, 0] 301989906 67108872
def cert4169 : SearchTree := .node []
theorem tree4169 : Closed state4169 := by
  apply closeTree state4169 [] cert4169
  · simp
  · decide
def state4170 := stateFrom [27, 1, 0] 335544330 134217732
def cert4170 : SearchTree := .node []
theorem tree4170 : Closed state4170 := by
  apply closeTree state4170 [] cert4170
  · simp
  · decide
def state4171 := stateFrom [1, 0] 268435458 0
def cert4171 : SearchTree := .node [(2, .hole 0), (3, .hole 1), (4, .hole 2), (5, .hole 3), (6, .hole 4), (7, .hole 5), (8, .hole 6), (9, .hole 7), (10, .hole 8), (11, .hole 9), (12, .hole 10), (13, .hole 11), (14, .hole 12), (16, .hole 13), (17, .hole 14), (18, .hole 15), (19, .hole 16), (20, .node [(22, .node [(12, .node [])]), (23, .node []), (24, .node []), (26, .node [(21, .node [])]), (27, .node [])]), (21, .hole 17), (22, .hole 18), (23, .hole 19), (24, .hole 20), (25, .hole 21), (26, .hole 22), (27, .hole 23)]
theorem tree4171 : Closed state4171 := by
  apply closeTree state4171 [state752, state1162, state1435, state1718, state1960, state2208, state2403, state2609, state2794, state2987, state3136, state3311, state3447, state3597, state3734, state3839, state3945, state4069, state4101, state4140, state4153, state4168, state4169, state4170] cert4171
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree752
    · exact tree1162
    · exact tree1435
    · exact tree1718
    · exact tree1960
    · exact tree2208
    · exact tree2403
    · exact tree2609
    · exact tree2794
    · exact tree2987
    · exact tree3136
    · exact tree3311
    · exact tree3447
    · exact tree3597
    · exact tree3734
    · exact tree3839
    · exact tree3945
    · exact tree4069
    · exact tree4101
    · exact tree4140
    · exact tree4153
    · exact tree4168
    · exact tree4169
    · exact tree4170
  · decide
def state4172 := stateFrom [0] 0 0
def cert4172 : SearchTree := .node [(1, .hole 0)]
theorem tree4172 : Closed state4172 := by
  apply closeTree state4172 [state4171] cert4172
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4171
  · decide
end E34C.Sorted29
