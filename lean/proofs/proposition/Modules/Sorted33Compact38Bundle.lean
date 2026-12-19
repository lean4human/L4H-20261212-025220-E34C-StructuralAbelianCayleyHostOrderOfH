import Sorted33Compact36Bundle

namespace E34C.Sorted33
set_option maxRecDepth 10000
def state23414 := stateFrom [29, 17, 3, 0] 1141391496 539168784
def cert23414 : SearchTree := .node [(15, .node []), (23, .node []), (24, .node []), (32, .node [])]
theorem tree23414 : Closed state23414 := by
  apply closeTree state23414 [] cert23414
  · simp
  · decide
def state23443 := stateFrom [32, 17, 3, 0] 1611153432 4295458818
def cert23443 : SearchTree := .node [(13, .node []), (21, .node [(28, .node [(11, .node [])])]), (28, .node [])]
theorem tree23443 : Closed state23443 := by
  apply closeTree state23443 [] cert23443
  · simp
  · decide
def state23444 := stateFrom [17, 3, 0] 1074282504 196608
def cert23444 : SearchTree := .node [(21, .hole 0), (22, .hole 1), (23, .node [(4, .node []), (9, .node []), (26, .node []), (31, .node [])]), (24, .hole 2), (25, .hole 3), (26, .hole 4), (27, .node [(8, .node []), (20, .node [])]), (28, .hole 5), (29, .hole 6), (32, .hole 7)]
theorem tree23444 : Closed state23444 := by
  apply closeTree state23444 [state23149, state23207, state23258, state23322, state23347, state23393, state23414, state23443] cert23444
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree23149
    · exact tree23207
    · exact tree23258
    · exact tree23322
    · exact tree23347
    · exact tree23393
    · exact tree23414
    · exact tree23443
  · decide
def state23469 := stateFrom [5, 2, 21, 20, 3, 0] 1074774024 6714044454
def cert23469 : SearchTree := .node [(14, .node [(11, .node []), (31, .node [])]), (15, .node [(12, .node []), (31, .node [])]), (30, .node [(27, .node [])])]
theorem tree23469 : Closed state23469 := by
  apply closeTree state23469 [] cert23469
  · simp
  · decide
def state23477 := stateFrom [2, 21, 20, 3, 0] 1074774024 6445608966
def cert23477 : SearchTree := .node [(5, .hole 0)]
theorem tree23477 : Closed state23477 := by
  apply closeTree state23477 [state23469] cert23477
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree23469
  · decide
def state23516 := stateFrom [21, 20, 3, 0] 1074233352 4298125314
def cert23516 : SearchTree := .node [(2, .hole 0), (4, .node [(23, .node [(16, .node [(32, .node [])])])]), (5, .node []), (23, .node []), (24, .node [])]
theorem tree23516 : Closed state23516 := by
  apply closeTree state23516 [state23477] cert23516
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree23477
  · decide
def state23564 := stateFrom [25, 22, 20, 3, 0] 1342914600 2186291460
def cert23564 : SearchTree := .node []
theorem tree23564 : Closed state23564 := by
  apply closeTree state23564 [] cert23564
  · simp
  · decide
def state23568 := stateFrom [22, 20, 3, 0] 1074479112 2152736772
def cert23568 : SearchTree := .node [(1, .node []), (4, .node []), (5, .node [(23, .node [(16, .node [])])]), (8, .node []), (21, .node []), (23, .node []), (25, .hole 0)]
theorem tree23568 : Closed state23568 := by
  apply closeTree state23568 [state23564] cert23568
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree23564
  · decide
def state23638 := stateFrom [26, 20, 3, 0] 1082328072 202383552
def cert23638 : SearchTree := .node [(4, .node []), (9, .node []), (29, .node [])]
theorem tree23638 : Closed state23638 := by
  apply closeTree state23638 [] cert23638
  · simp
  · decide
def state23662 := stateFrom [27, 20, 3, 0] 1090716168 202383552
def cert23662 : SearchTree := .node [(4, .node []), (11, .node []), (23, .node [])]
theorem tree23662 : Closed state23662 := by
  apply closeTree state23662 [] cert23662
  · simp
  · decide
def state23691 := stateFrom [29, 20, 3, 0] 1141047432 554705424
def cert23691 : SearchTree := .node [(4, .node []), (13, .node []), (23, .node [])]
theorem tree23691 : Closed state23691 := by
  apply closeTree state23691 [] cert23691
  · simp
  · decide
def state23742 := stateFrom [25, 31, 20, 3, 0] 1476591720 2186291460
def cert23742 : SearchTree := .node []
theorem tree23742 : Closed state23742 := by
  apply closeTree state23742 [] cert23742
  · simp
  · decide
def state23743 := stateFrom [26, 31, 20, 3, 0] 1476591720 2228235396
def cert23743 : SearchTree := .node []
theorem tree23743 : Closed state23743 := by
  apply closeTree state23743 [] cert23743
  · simp
  · decide
def state23745 := stateFrom [31, 20, 3, 0] 1342373928 2152736772
def cert23745 : SearchTree := .node [(1, .node [(15, .node [])]), (4, .node []), (12, .node []), (14, .node []), (15, .node [(23, .node [])]), (23, .node []), (25, .hole 0), (26, .hole 1)]
theorem tree23745 : Closed state23745 := by
  apply closeTree state23745 [state23742, state23743] cert23745
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree23742
    · exact tree23743
  · decide
def state23770 := stateFrom [32, 20, 3, 0] 1610809368 4298125314
def cert23770 : SearchTree := .node [(2, .node []), (23, .node []), (24, .node []), (26, .node [])]
theorem tree23770 : Closed state23770 := by
  apply closeTree state23770 [] cert23770
  · simp
  · decide
def state23771 := stateFrom [20, 3, 0] 1073938440 1056768
def cert23771 : SearchTree := .node [(21, .hole 0), (22, .hole 1), (24, .node [(8, .node []), (23, .node []), (27, .node []), (32, .node [])]), (25, .node [(9, .node []), (31, .node [])]), (26, .hole 2), (27, .hole 3), (29, .hole 4), (31, .hole 5), (32, .hole 6)]
theorem tree23771 : Closed state23771 := by
  apply closeTree state23771 [state23516, state23568, state23638, state23662, state23691, state23745, state23770] cert23771
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree23516
    · exact tree23568
    · exact tree23638
    · exact tree23662
    · exact tree23691
    · exact tree23745
    · exact tree23770
  · decide
def state23787 := stateFrom [3, 0] 1073741832 0
def cert23787 : SearchTree := .node [(1, .hole 0), (2, .hole 1), (4, .hole 2), (5, .hole 3), (6, .hole 4), (7, .hole 5), (8, .hole 6), (9, .hole 7), (10, .hole 8), (11, .hole 9), (12, .hole 10), (14, .hole 11), (15, .hole 12), (17, .hole 13), (20, .hole 14), (21, .node [(27, .node [])]), (24, .node []), (27, .node [])]
theorem tree23787 : Closed state23787 := by
  apply closeTree state23787 [state15893, state16971, state17872, state18734, state19564, state20286, state20921, state21267, state21930, state22457, state22549, state22974, state23108, state23444, state23771] cert23787
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree15893
    · exact tree16971
    · exact tree17872
    · exact tree18734
    · exact tree19564
    · exact tree20286
    · exact tree20921
    · exact tree21267
    · exact tree21930
    · exact tree22457
    · exact tree22549
    · exact tree22974
    · exact tree23108
    · exact tree23444
    · exact tree23771
  · decide
def state23839 := stateFrom [13, 2, 1, 11, 0] 31464960 6443507718
def cert23839 : SearchTree := .node [(25, .node [(9, .node [(30, .node [(31, .node [])]), (31, .node [])])])]
theorem tree23839 : Closed state23839 := by
  apply closeTree state23839 [] cert23839
  · simp
  · decide
def state23865 := stateFrom [26, 2, 1, 11, 0] 62918400 6509854854
def cert23865 : SearchTree := .node []
theorem tree23865 : Closed state23865 := by
  apply closeTree state23865 [] cert23865
  · simp
  · decide
def state23871 := stateFrom [2, 1, 11, 0] 29363712 6442450950
def cert23871 : SearchTree := .node [(12, .node [(25, .node [(9, .node [(29, .node [])])])]), (13, .hole 0), (14, .node [(25, .node [])]), (18, .node []), (25, .node []), (26, .hole 1)]
theorem tree23871 : Closed state23871 := by
  apply closeTree state23871 [state23839, state23865] cert23871
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree23839
    · exact tree23865
  · decide
def state23910 := stateFrom [26, 3, 1, 11, 0] 46140672 7583596686
def cert23910 : SearchTree := .node []
theorem tree23910 : Closed state23910 := by
  apply closeTree state23910 [] cert23910
  · simp
  · decide
def state23915 := stateFrom [3, 1, 11, 0] 46140672 7516192782
def cert23915 : SearchTree := .node [(12, .node []), (13, .node [(24, .node [(10, .node [(20, .node []), (31, .node [])])])]), (14, .node []), (24, .node []), (26, .hole 0)]
theorem tree23915 : Closed state23915 := by
  apply closeTree state23915 [state23910] cert23915
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree23910
  · decide
def state23971 := stateFrom [5, 1, 11, 0] 146803776 5100273714
def cert23971 : SearchTree := .node [(12, .node []), (16, .node []), (28, .node []), (32, .node [])]
theorem tree23971 : Closed state23971 := by
  apply closeTree state23971 [] cert23971
  · simp
  · decide
def state23993 := stateFrom [7, 1, 11, 0] 549456912 4496294082
def cert23993 : SearchTree := .node [(12, .node []), (18, .node []), (30, .node [])]
theorem tree23993 : Closed state23993 := by
  apply closeTree state23993 [] cert23993
  · simp
  · decide
end E34C.Sorted33

namespace E34C.Sorted33
set_option maxRecDepth 10000
def state24015 := stateFrom [8, 1, 11, 0] 1086327816 4395630978
def cert24015 : SearchTree := .node [(12, .node []), (19, .node []), (31, .node [])]
theorem tree24015 : Closed state24015 := by
  apply closeTree state24015 [] cert24015
  · simp
  · decide
def state24040 := stateFrom [9, 1, 11, 0] 2160069636 4345299714
def cert24040 : SearchTree := .node [(12, .node []), (20, .node []), (32, .node [])]
theorem tree24040 : Closed state24040 := by
  apply closeTree state24040 [] cert24040
  · simp
  · decide
def state24069 := stateFrom [13, 1, 11, 0] 2160069636 4298125314
def cert24069 : SearchTree := .node [(3, .node []), (24, .node []), (32, .node [])]
theorem tree24069 : Closed state24069 := by
  apply closeTree state24069 [] cert24069
  · simp
  · decide
def state24098 := stateFrom [14, 1, 11, 0] 1086327816 4296564738
def cert24098 : SearchTree := .node [(4, .node []), (12, .node []), (24, .node []), (25, .node []), (31, .node [])]
theorem tree24098 : Closed state24098 := by
  apply closeTree state24098 [] cert24098
  · simp
  · decide
def state24123 := stateFrom [15, 1, 11, 0] 549456912 4295802882
def cert24123 : SearchTree := .node [(5, .node []), (8, .node []), (26, .node [])]
theorem tree24123 : Closed state24123 := by
  apply closeTree state24123 [] cert24123
  · simp
  · decide
def state24146 := stateFrom [16, 1, 11, 0] 281021472 4295458818
def cert24146 : SearchTree := .node [(12, .node []), (24, .node []), (25, .node []), (26, .node []), (27, .node []), (29, .node [])]
theorem tree24146 : Closed state24146 := by
  apply closeTree state24146 [] cert24146
  · simp
  · decide
def state24194 := stateFrom [29, 7, 17, 1, 11, 0] 417340512 4899438738
def cert24194 : SearchTree := .node []
theorem tree24194 : Closed state24194 := by
  apply closeTree state24194 [] cert24194
  · simp
  · decide
def state24197 := stateFrom [7, 17, 1, 11, 0] 146803776 4899143826
def cert24197 : SearchTree := .node [(12, .node [(10, .node [(15, .node [(32, .node [])]), (32, .node [])])]), (28, .node [(10, .node [(31, .node [])])]), (29, .hole 0)]
theorem tree24197 : Closed state24197 := by
  apply closeTree state24197 [state24194] cert24197
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree24194
  · decide
def state24234 := stateFrom [17, 1, 11, 0] 146803776 4295163906
def cert24234 : SearchTree := .node [(4, .node []), (7, .hole 0), (9, .node []), (12, .node []), (24, .node []), (28, .node []), (29, .node [])]
theorem tree24234 : Closed state24234 := by
  apply closeTree state24234 [state24197] cert24234
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree24197
  · decide
def state24266 := stateFrom [18, 1, 11, 0] 79694976 4295458818
def cert24266 : SearchTree := .node [(8, .node []), (12, .node []), (28, .node []), (29, .node [])]
theorem tree24266 : Closed state24266 := by
  apply closeTree state24266 [] cert24266
  · simp
  · decide
def state24289 := stateFrom [19, 1, 11, 0] 46140672 4295802882
def cert24289 : SearchTree := .node [(9, .node []), (12, .node []), (30, .node [])]
theorem tree24289 : Closed state24289 := by
  apply closeTree state24289 [] cert24289
  · simp
  · decide
def state24313 := stateFrom [20, 1, 11, 0] 29363712 4296564738
def cert24313 : SearchTree := .node [(12, .node []), (25, .node []), (29, .node []), (31, .node [])]
theorem tree24313 : Closed state24313 := by
  apply closeTree state24313 [] cert24313
  · simp
  · decide
def state24359 := stateFrom [21, 1, 11, 0] 12585984 4298125314
def cert24359 : SearchTree := .node [(3, .node []), (5, .node []), (12, .node []), (24, .node []), (25, .node []), (28, .node []), (31, .node []), (32, .node [])]
theorem tree24359 : Closed state24359 := by
  apply closeTree state24359 [] cert24359
  · simp
  · decide
def state24386 := stateFrom [25, 1, 11, 0] 13126656 4345299714
def cert24386 : SearchTree := .node [(12, .node []), (13, .node []), (15, .node []), (20, .node [])]
theorem tree24386 : Closed state24386 := by
  apply closeTree state24386 [] cert24386
  · simp
  · decide
def state24409 := stateFrom [26, 1, 11, 0] 12880896 4395630978
def cert24409 : SearchTree := .node [(4, .node []), (16, .node []), (30, .node [])]
theorem tree24409 : Closed state24409 := by
  apply closeTree state24409 [] cert24409
  · simp
  · decide
def state24439 := stateFrom [27, 1, 11, 0] 12782592 4496294082
def cert24439 : SearchTree := .node [(5, .node []), (12, .node []), (14, .node []), (24, .node [])]
theorem tree24439 : Closed state24439 := by
  apply closeTree state24439 [] cert24439
  · simp
  · decide
def state24478 := stateFrom [28, 1, 11, 0] 12782592 4697620578
def cert24478 : SearchTree := .node [(5, .node []), (12, .node []), (18, .node [])]
theorem tree24478 : Closed state24478 := by
  apply closeTree state24478 [] cert24478
  · simp
  · decide
def state24497 := stateFrom [29, 1, 11, 0] 12880896 5100273714
def cert24497 : SearchTree := .node [(12, .node []), (16, .node []), (19, .node [])]
theorem tree24497 : Closed state24497 := by
  apply closeTree state24497 [] cert24497
  · simp
  · decide
def state24518 := stateFrom [30, 1, 11, 0] 13126656 5905580058
def cert24518 : SearchTree := .node [(8, .node []), (12, .node []), (20, .node [])]
theorem tree24518 : Closed state24518 := by
  apply closeTree state24518 [] cert24518
  · simp
  · decide
def state24554 := stateFrom [31, 1, 11, 0] 13642752 7516192782
def cert24554 : SearchTree := .node [(8, .node []), (9, .node []), (12, .node []), (14, .node []), (16, .node []), (18, .node [])]
theorem tree24554 : Closed state24554 := by
  apply closeTree state24554 [] cert24554
  · simp
  · decide
def state24593 := stateFrom [32, 1, 11, 0] 14687232 6442450950
def cert24593 : SearchTree := .node [(9, .node []), (13, .node []), (20, .node []), (24, .node [])]
theorem tree24593 : Closed state24593 := by
  apply closeTree state24593 [] cert24593
  · simp
  · decide
def state24594 := stateFrom [1, 11, 0] 12585984 4294967298
def cert24594 : SearchTree := .node [(2, .hole 0), (3, .hole 1), (4, .node [(14, .node []), (15, .node []), (19, .node []), (27, .node [])]), (5, .hole 2), (7, .hole 3), (8, .hole 4), (9, .hole 5), (13, .hole 6), (14, .hole 7), (15, .hole 8), (16, .hole 9), (17, .hole 10), (18, .hole 11), (19, .hole 12), (20, .hole 13), (21, .hole 14), (25, .hole 15), (26, .hole 16), (27, .hole 17), (28, .hole 18), (29, .hole 19), (30, .hole 20), (31, .hole 21), (32, .hole 22)]
theorem tree24594 : Closed state24594 := by
  apply closeTree state24594 [state23871, state23915, state23971, state23993, state24015, state24040, state24069, state24098, state24123, state24146, state24234, state24266, state24289, state24313, state24359, state24386, state24409, state24439, state24478, state24497, state24518, state24554, state24593] cert24594
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree23871
    · exact tree23915
    · exact tree23971
    · exact tree23993
    · exact tree24015
    · exact tree24040
    · exact tree24069
    · exact tree24098
    · exact tree24123
    · exact tree24146
    · exact tree24234
    · exact tree24266
    · exact tree24289
    · exact tree24313
    · exact tree24359
    · exact tree24386
    · exact tree24409
    · exact tree24439
    · exact tree24478
    · exact tree24497
    · exact tree24518
    · exact tree24554
    · exact tree24593
  · decide
def state24687 := stateFrom [15, 4, 2, 11, 0] 89139840 2684649492
def cert24687 : SearchTree := .node [(28, .node [(7, .node [(27, .node [(29, .node [])]), (29, .node [])])])]
theorem tree24687 : Closed state24687 := by
  apply closeTree state24687 [] cert24687
  · simp
  · decide
def state24707 := stateFrom [28, 4, 2, 11, 0] 88083072 2952986676
def cert24707 : SearchTree := .node []
theorem tree24707 : Closed state24707 := by
  apply closeTree state24707 [] cert24707
  · simp
  · decide
def state24709 := stateFrom [30, 4, 2, 11, 0] 356518560 3758637084
def cert24709 : SearchTree := .node []
theorem tree24709 : Closed state24709 := by
  apply closeTree state24709 [] cert24709
  · simp
  · decide
end E34C.Sorted33
