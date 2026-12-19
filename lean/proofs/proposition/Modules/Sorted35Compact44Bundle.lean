import Sorted35Compact42Bundle

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state24948 := stateFrom [27, 21, 1, 0] 17248059906 673202496
def cert24948 : SearchTree := .node [(12, .node []), (18, .node []), (22, .node []), (24, .node []), (30, .node [])]
theorem tree24948 : Closed state24948 := by
  apply closeTree state24948 [] cert24948
  · simp
  · decide
def state24997 := stateFrom [19, 29, 13, 28, 21, 1, 0] 17315758338 9511007940
def cert24997 : SearchTree := .node [(3, .node []), (11, .node [(18, .node [])]), (18, .node [])]
theorem tree24997 : Closed state24997 := by
  apply closeTree state24997 [] cert24997
  · simp
  · decide
def state25012 := stateFrom [34, 29, 13, 28, 21, 1, 0] 17315758338 10483691748
def cert25012 : SearchTree := .node [(7, .node [(18, .node [])]), (18, .node []), (26, .node [])]
theorem tree25012 : Closed state25012 := by
  apply closeTree state25012 [] cert25012
  · simp
  · decide
def state25013 := stateFrom [29, 13, 28, 21, 1, 0] 17315758338 820015296
def cert25013 : SearchTree := .node [(15, .node [(7, .node [(31, .node [])]), (23, .node []), (31, .node [])]), (19, .hole 0), (34, .hole 1)]
theorem tree25013 : Closed state25013 := by
  apply closeTree state25013 [state24997, state25012] cert25013
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree24997
    · exact tree25012
  · decide
def state25016 := stateFrom [13, 28, 21, 1, 0] 17315168514 283144320
def cert25016 : SearchTree := .node [(29, .hole 0)]
theorem tree25016 : Closed state25016 := by
  apply closeTree state25016 [state25013] cert25016
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree25013
  · decide
def state25047 := stateFrom [28, 21, 1, 0] 17315168514 270549120
def cert25047 : SearchTree := .node [(5, .node []), (6, .node []), (13, .hole 0), (17, .node []), (22, .node []), (24, .node []), (29, .node [])]
theorem tree25047 : Closed state25047 := by
  apply closeTree state25047 [state25016] cert25047
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree25016
  · decide
def state25096 := stateFrom [29, 21, 1, 0] 17449386114 673202496
def cert25096 : SearchTree := .node [(6, .node []), (9, .node []), (14, .node []), (22, .node []), (30, .node [])]
theorem tree25096 : Closed state25096 := by
  apply closeTree state25096 [] cert25096
  · simp
  · decide
def state25140 := stateFrom [30, 21, 1, 0] 17717821506 1142964768
def cert25140 : SearchTree := .node [(5, .node []), (8, .node []), (10, .node []), (22, .node []), (24, .node []), (27, .node []), (31, .node [])]
theorem tree25140 : Closed state25140 := by
  apply closeTree state25140 [] cert25140
  · simp
  · decide
def state25173 := stateFrom [31, 21, 1, 0] 18254692386 2183152656
def cert25173 : SearchTree := .node [(12, .node []), (22, .node []), (26, .node [(32, .node [(5, .node [])])]), (32, .node [])]
theorem tree25173 : Closed state25173 := by
  apply closeTree state25173 [] cert25173
  · simp
  · decide
def state25221 := stateFrom [27, 32, 21, 1, 0] 20939047026 4515187464
def cert25221 : SearchTree := .node []
theorem tree25221 : Closed state25221 := by
  apply closeTree state25221 [] cert25221
  · simp
  · decide
def state25223 := stateFrom [33, 32, 21, 1, 0] 19336826898 12903794700
def cert25223 : SearchTree := .node []
theorem tree25223 : Closed state25223 := by
  apply closeTree state25223 [] cert25223
  · simp
  · decide
def state25224 := stateFrom [32, 21, 1, 0] 19328434194 4313860104
def cert25224 : SearchTree := .node [(6, .node []), (9, .node []), (13, .node []), (17, .node []), (22, .node []), (25, .node []), (26, .node [(27, .node [])]), (27, .hole 0), (33, .hole 1)]
theorem tree25224 : Closed state25224 := by
  apply closeTree state25224 [state25221, state25223] cert25224
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree25221
    · exact tree25223
  · decide
def state25248 := stateFrom [33, 21, 1, 0] 21475917834 8600440836
def cert25248 : SearchTree := .node [(18, .node []), (22, .node []), (24, .node []), (27, .node []), (30, .node [])]
theorem tree25248 : Closed state25248 := by
  apply closeTree state25248 [] cert25248
  · simp
  · decide
def state25249 := stateFrom [21, 1, 0] 17180950530 2113536
def cert25249 : SearchTree := .node [(23, .hole 0), (24, .hole 1), (25, .hole 2), (26, .node [(6, .node [(22, .node [(15, .node [])])]), (22, .node []), (27, .node []), (32, .node [])]), (27, .hole 3), (28, .hole 4), (29, .hole 5), (30, .hole 6), (31, .hole 7), (32, .hole 8), (33, .hole 9)]
theorem tree25249 : Closed state25249 := by
  apply closeTree state25249 [state24730, state24785, state24880, state24948, state25047, state25096, state25140, state25173, state25224, state25248] cert25249
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree24730
    · exact tree24785
    · exact tree24880
    · exact tree24948
    · exact tree25047
    · exact tree25096
    · exact tree25140
    · exact tree25173
    · exact tree25224
    · exact tree25248
  · decide
def state25348 := stateFrom [25, 22, 1, 0] 17198761986 4332725256
def cert25348 : SearchTree := .node [(4, .node []), (5, .node []), (8, .node []), (10, .node []), (18, .node []), (23, .node []), (26, .node []), (33, .node [])]
theorem tree25348 : Closed state25348 := by
  apply closeTree state25348 [] cert25348
  · simp
  · decide
def state25407 := stateFrom [27, 26, 22, 1, 0] 18289280034 2353013520
def cert25407 : SearchTree := .node []
theorem tree25407 : Closed state25407 := by
  apply closeTree state25407 [] cert25407
  · simp
  · decide
def state25410 := stateFrom [33, 26, 22, 1, 0] 17500753026 15103697436
def cert25410 : SearchTree := .node []
theorem tree25410 : Closed state25410 := by
  apply closeTree state25410 [] cert25410
  · simp
  · decide
def state25411 := stateFrom [26, 22, 1, 0] 17215538178 2218795536
def cert25411 : SearchTree := .node [(5, .node []), (6, .node [(7, .node [])]), (7, .node []), (8, .node []), (12, .node []), (16, .node []), (24, .node []), (27, .hole 0), (33, .hole 1)]
theorem tree25411 : Closed state25411 := by
  apply closeTree state25411 [state25407, state25410] cert25411
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree25407
    · exact tree25410
  · decide
def state25445 := stateFrom [27, 22, 1, 0] 17249092098 1212162336
def cert25445 : SearchTree := .node [(7, .node []), (13, .node []), (18, .node []), (23, .node []), (28, .node [])]
theorem tree25445 : Closed state25445 := by
  apply closeTree state25445 [] cert25445
  · simp
  · decide
def state25486 := stateFrom [28, 22, 1, 0] 17316200706 809509056
def cert25486 : SearchTree := .node [(7, .node []), (20, .node []), (23, .node []), (30, .node [])]
theorem tree25486 : Closed state25486 := by
  apply closeTree state25486 [] cert25486
  · simp
  · decide
def state25520 := stateFrom [14, 23, 16, 30, 22, 1, 0] 17987289282 9879270180
def cert25520 : SearchTree := .node [(13, .node []), (20, .node [])]
theorem tree25520 : Closed state25520 := by
  apply closeTree state25520 [] cert25520
  · simp
  · decide
def state25536 := stateFrom [34, 23, 16, 30, 22, 1, 0] 17987289282 11976816948
def cert25536 : SearchTree := .node [(5, .node [(27, .node [])]), (13, .node []), (20, .node []), (27, .node []), (33, .node [])]
theorem tree25536 : Closed state25536 := by
  apply closeTree state25536 [] cert25536
  · simp
  · decide
def state25537 := stateFrom [23, 16, 30, 22, 1, 0] 17987289282 1222226208
def cert25537 : SearchTree := .node [(6, .node [(5, .node [(27, .node [])]), (12, .node [(27, .node [])]), (13, .node []), (20, .node []), (27, .node [])]), (14, .hole 0), (34, .hole 1)]
theorem tree25537 : Closed state25537 := by
  apply closeTree state25537 [state25520, state25536] cert25537
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree25520
    · exact tree25536
  · decide
def state25539 := stateFrom [16, 30, 22, 1, 0] 17718853698 1213833504
def cert25539 : SearchTree := .node [(23, .hole 0)]
theorem tree25539 : Closed state25539 := by
  apply closeTree state25539 [state25537] cert25539
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree25537
  · decide
end E34C.Sorted35

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state25556 := stateFrom [30, 22, 1, 0] 17718853698 1212162336
def cert25556 : SearchTree := .node [(16, .hole 0), (23, .node []), (24, .node []), (28, .node [])]
theorem tree25556 : Closed state25556 := by
  apply closeTree state25556 [state25539] cert25556
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree25539
  · decide
def state25583 := stateFrom [31, 22, 1, 0] 18255724578 2218795536
def cert25583 : SearchTree := .node [(10, .node []), (17, .node []), (23, .node []), (32, .node [])]
theorem tree25583 : Closed state25583 := by
  apply closeTree state25583 [] cert25583
  · simp
  · decide
def state25617 := stateFrom [32, 22, 1, 0] 19329466386 4332725256
def cert25617 : SearchTree := .node [(8, .node []), (18, .node []), (23, .node []), (27, .node []), (28, .node []), (30, .node []), (33, .node [])]
theorem tree25617 : Closed state25617 := by
  apply closeTree state25617 [] cert25617
  · simp
  · decide
def state25669 := stateFrom [30, 33, 22, 1, 0] 21611168010 10221529188
def cert25669 : SearchTree := .node []
theorem tree25669 : Closed state25669 := by
  apply closeTree state25669 [] cert25669
  · simp
  · decide
def state25670 := stateFrom [33, 22, 1, 0] 21476950026 8610916356
def cert25670 : SearchTree := .node [(5, .node []), (8, .node []), (10, .node []), (12, .node []), (19, .node []), (23, .node []), (25, .node []), (26, .node []), (30, .hole 0)]
theorem tree25670 : Closed state25670 := by
  apply closeTree state25670 [state25669] cert25670
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree25669
  · decide
def state25671 := stateFrom [22, 1, 0] 17181982722 4202496
def cert25671 : SearchTree := .node [(24, .node [(3, .node []), (4, .node []), (5, .node []), (6, .node []), (8, .node []), (10, .node []), (25, .node [])]), (25, .hole 0), (26, .hole 1), (27, .hole 2), (28, .hole 3), (30, .hole 4), (31, .hole 5), (32, .hole 6), (33, .hole 7)]
theorem tree25671 : Closed state25671 := by
  apply closeTree state25671 [state25348, state25411, state25445, state25486, state25556, state25583, state25617, state25670] cert25671
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree25348
    · exact tree25411
    · exact tree25445
    · exact tree25486
    · exact tree25556
    · exact tree25583
    · exact tree25617
    · exact tree25670
  · decide
def state25743 := stateFrom [26, 23, 1, 0] 17217627138 4370469384
def cert25743 : SearchTree := .node [(4, .node []), (7, .node []), (15, .node []), (24, .node []), (27, .node []), (33, .node [])]
theorem tree25743 : Closed state25743 := by
  apply closeTree state25743 [] cert25743
  · simp
  · decide
def state25799 := stateFrom [32, 27, 23, 1, 0] 18324922914 6585061656
def cert25799 : SearchTree := .node []
theorem tree25799 : Closed state25799 := by
  apply closeTree state25799 [] cert25799
  · simp
  · decide
def state25801 := stateFrom [27, 23, 1, 0] 17251181058 2290094352
def cert25801 : SearchTree := .node [(5, .node [(6, .node [])]), (6, .node []), (18, .node [(32, .node [])]), (24, .node []), (25, .node []), (28, .node []), (32, .hole 0)]
theorem tree25801 : Closed state25801 := by
  apply closeTree state25801 [state25799] cert25801
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree25799
  · decide
def state25841 := stateFrom [28, 23, 1, 0] 17318289666 1350570144
def cert25841 : SearchTree := .node [(6, .node []), (7, .node []), (10, .node []), (15, .node []), (19, .node []), (24, .node []), (31, .node [])]
theorem tree25841 : Closed state25841 := by
  apply closeTree state25841 [] cert25841
  · simp
  · decide
def state25897 := stateFrom [34, 30, 9, 29, 23, 1, 0] 17455702146 12608085876
def cert25897 : SearchTree := .node [(6, .node []), (27, .node [])]
theorem tree25897 : Closed state25897 := by
  apply closeTree state25897 [] cert25897
  · simp
  · decide
def state25898 := stateFrom [30, 9, 29, 23, 1, 0] 17455702146 1820332896
def cert25898 : SearchTree := .node [(13, .node [(6, .node []), (27, .node [])]), (20, .node [(6, .node []), (27, .node [])]), (34, .hole 0)]
theorem tree25898 : Closed state25898 := by
  apply closeTree state25898 [state25897] cert25898
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree25897
  · decide
def state25900 := stateFrom [9, 29, 23, 1, 0] 17455702146 746591040
def cert25900 : SearchTree := .node [(30, .hole 0)]
theorem tree25900 : Closed state25900 := by
  apply closeTree state25900 [state25898] cert25900
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree25898
  · decide
def state25946 := stateFrom [27, 30, 16, 29, 23, 1, 0] 17588838786 16736950908
def cert25946 : SearchTree := .node [(6, .node []), (20, .node [])]
theorem tree25946 : Closed state25946 := by
  apply closeTree state25946 [] cert25946
  · simp
  · decide
def state25959 := stateFrom [34, 30, 16, 29, 23, 1, 0] 17454620802 12375267444
def cert25959 : SearchTree := .node [(6, .node []), (20, .node []), (27, .node [])]
theorem tree25959 : Closed state25959 := by
  apply closeTree state25959 [] cert25959
  · simp
  · decide
def state25960 := stateFrom [30, 16, 29, 23, 1, 0] 17454620802 1620676704
def cert25960 : SearchTree := .node [(13, .node [(6, .node []), (20, .node []), (27, .node [])]), (21, .node [(20, .node [])]), (27, .hole 0), (34, .hole 1)]
theorem tree25960 : Closed state25960 := by
  apply closeTree state25960 [state25946, state25959] cert25960
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree25946
    · exact tree25959
  · decide
def state25962 := stateFrom [16, 29, 23, 1, 0] 17452507266 546934848
def cert25962 : SearchTree := .node [(30, .hole 0)]
theorem tree25962 : Closed state25962 := by
  apply closeTree state25962 [state25960] cert25962
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree25960
  · decide
def state25991 := stateFrom [29, 23, 1, 0] 17452507266 545263680
def cert25991 : SearchTree := .node [(4, .node []), (5, .node []), (9, .hole 0), (10, .node []), (16, .hole 1), (18, .node []), (21, .node []), (24, .node []), (26, .node []), (30, .node [])]
theorem tree25991 : Closed state25991 := by
  apply closeTree state25991 [state25900, state25962] cert25991
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree25900
    · exact tree25962
  · decide
def state26053 := stateFrom [9, 30, 23, 1, 0] 17723056194 1551897504
def cert26053 : SearchTree := .node [(10, .node []), (24, .node [])]
theorem tree26053 : Closed state26053 := by
  apply closeTree state26053 [] cert26053
  · simp
  · decide
def state26058 := stateFrom [10, 30, 23, 1, 0] 17722024002 1451234976
def cert26058 : SearchTree := .node []
theorem tree26058 : Closed state26058 := by
  apply closeTree state26058 [] cert26058
  · simp
  · decide
def state26065 := stateFrom [17, 30, 23, 1, 0] 17720942658 1351553184
def cert26065 : SearchTree := .node []
theorem tree26065 : Closed state26065 := by
  apply closeTree state26065 [] cert26065
  · simp
  · decide
def state26072 := stateFrom [24, 30, 23, 1, 0] 17720942658 1367349408
def cert26072 : SearchTree := .node []
theorem tree26072 : Closed state26072 := by
  apply closeTree state26072 [] cert26072
  · simp
  · decide
def state26074 := stateFrom [26, 30, 23, 1, 0] 24163393626 1451234976
def cert26074 : SearchTree := .node []
theorem tree26074 : Closed state26074 := by
  apply closeTree state26074 [] cert26074
  · simp
  · decide
def state26077 := stateFrom [31, 30, 23, 1, 0] 17855160642 3498053808
def cert26077 : SearchTree := .node []
theorem tree26077 : Closed state26077 := by
  apply closeTree state26077 [] cert26077
  · simp
  · decide
def state26079 := stateFrom [30, 23, 1, 0] 17720942658 1350570144
def cert26079 : SearchTree := .node [(8, .node [(9, .node [(6, .node [(27, .node [])]), (13, .node [(27, .node [])]), (20, .node []), (34, .node [])])]), (9, .hole 0), (10, .hole 1), (17, .hole 2), (24, .hole 3), (26, .hole 4), (31, .hole 5)]
theorem tree26079 : Closed state26079 := by
  apply closeTree state26079 [state26053, state26058, state26065, state26072, state26074, state26077] cert26079
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree26053
    · exact tree26058
    · exact tree26065
    · exact tree26072
    · exact tree26074
    · exact tree26077
  · decide
def state26107 := stateFrom [21, 10, 9, 31, 23, 1, 0] 18259927074 10998554388
def cert26107 : SearchTree := .node [(7, .node [(16, .node [(29, .node [])])]), (16, .node []), (20, .node [])]
theorem tree26107 : Closed state26107 := by
  apply closeTree state26107 [] cert26107
  · simp
  · decide
def state26109 := stateFrom [10, 9, 31, 23, 1, 0] 18259927074 2390759184
def cert26109 : SearchTree := .node [(13, .node [(12, .node [(27, .node [])]), (27, .node [])]), (21, .hole 0)]
theorem tree26109 : Closed state26109 := by
  apply closeTree state26109 [state26107] cert26109
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree26107
  · decide
def state26115 := stateFrom [9, 31, 23, 1, 0] 18259927074 2357203728
def cert26115 : SearchTree := .node [(10, .hole 0)]
theorem tree26115 : Closed state26115 := by
  apply closeTree state26115 [state26109] cert26115
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree26109
  · decide
end E34C.Sorted35
