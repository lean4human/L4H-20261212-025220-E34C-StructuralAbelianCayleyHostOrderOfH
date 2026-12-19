import Sorted34Compact6Bundle

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state4003 := stateFrom [25, 29, 2, 1, 0] 9940502610 5016389284
def cert4003 : SearchTree := .node []
theorem tree4003 : Closed state4003 := by
  apply closeTree state4003 [] cert4003
  · simp
  · decide
def state4004 := stateFrom [26, 29, 2, 1, 0] 11022632010 5066720164
def cert4004 : SearchTree := .node []
theorem tree4004 : Closed state4004 := by
  apply closeTree state4004 [] cert4004
  · simp
  · decide
def state4005 := stateFrom [30, 29, 2, 1, 0] 8858370114 6039797940
def cert4005 : SearchTree := .node []
theorem tree4005 : Closed state4005 := by
  apply closeTree state4005 [] cert4005
  · simp
  · decide
def state4006 := stateFrom [29, 2, 1, 0] 8858370114 4966056100
def cert4006 : SearchTree := .node [(3, .node []), (5, .node []), (8, .hole 0), (12, .node []), (13, .node [(30, .node [])]), (14, .node []), (16, .hole 1), (19, .hole 2), (21, .node []), (23, .node []), (25, .hole 3), (26, .hole 4), (30, .hole 5)]
theorem tree4006 : Closed state4006 := by
  apply closeTree state4006 [state3942, state3983, state3996, state4003, state4004, state4005] cert4006
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3942
    · exact tree3983
    · exact tree3996
    · exact tree4003
    · exact tree4004
    · exact tree4005
  · decide
def state4074 := stateFrom [31, 7, 30, 2, 1, 0] 9151974434 7918846172
def cert4074 : SearchTree := .node [(10, .node [(9, .node [])]), (23, .node [(22, .node [(28, .node [])]), (28, .node [])])]
theorem tree4074 : Closed state4074 := by
  apply closeTree state4074 [] cert4074
  · simp
  · decide
def state4075 := stateFrom [7, 30, 2, 1, 0] 9135196194 5771362516
def cert4075 : SearchTree := .node [(19, .node [(11, .node [(28, .node [])]), (17, .node [(28, .node [])]), (22, .node [])]), (25, .node []), (31, .hole 0)]
theorem tree4075 : Closed state4075 := by
  apply closeTree state4075 [state4074] cert4075
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4074
  · decide
def state4115 := stateFrom [21, 30, 2, 1, 0] 9160917538 5640314964
def cert4115 : SearchTree := .node []
theorem tree4115 : Closed state4115 := by
  apply closeTree state4115 [] cert4115
  · simp
  · decide
def state4118 := stateFrom [25, 30, 2, 1, 0] 9135196194 5687477844
def cert4118 : SearchTree := .node []
theorem tree4118 : Closed state4118 := by
  apply closeTree state4118 [] cert4118
  · simp
  · decide
def state4119 := stateFrom [27, 30, 2, 1, 0] 11307844138 5838471636
def cert4119 : SearchTree := .node []
theorem tree4119 : Closed state4119 := by
  apply closeTree state4119 [] cert4119
  · simp
  · decide
def state4120 := stateFrom [31, 30, 2, 1, 0] 9126805538 7784628316
def cert4120 : SearchTree := .node []
theorem tree4120 : Closed state4120 := by
  apply closeTree state4120 [] cert4120
  · simp
  · decide
def state4121 := stateFrom [30, 2, 1, 0] 9126805538 5637144660
def cert4121 : SearchTree := .node [(3, .node []), (7, .hole 0), (9, .node []), (11, .node []), (12, .node []), (13, .node []), (16, .node []), (19, .node []), (20, .node []), (21, .hole 1), (25, .hole 2), (27, .hole 3), (31, .hole 4)]
theorem tree4121 : Closed state4121 := by
  apply closeTree state4121 [state4075, state4115, state4118, state4119, state4120] cert4121
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree4075
    · exact tree4115
    · exact tree4118
    · exact tree4119
    · exact tree4120
  · decide
def state4184 := stateFrom [10, 31, 2, 1, 0] 9732890898 7029655084
def cert4184 : SearchTree := .node []
theorem tree4184 : Closed state4184 := by
  apply closeTree state4184 [] cert4184
  · simp
  · decide
def state4190 := stateFrom [11, 31, 2, 1, 0] 9698296338 7004490796
def cert4190 : SearchTree := .node []
theorem tree4190 : Closed state4190 := by
  apply closeTree state4190 [] cert4190
  · simp
  · decide
def state4197 := stateFrom [14, 31, 2, 1, 0] 9668005906 6982492204
def cert4197 : SearchTree := .node []
theorem tree4197 : Closed state4197 := by
  apply closeTree state4197 [] cert4197
  · simp
  · decide
def state4211 := stateFrom [15, 31, 2, 1, 0] 9666109458 6980943916
def cert4211 : SearchTree := .node [(32, .node [])]
theorem tree4211 : Closed state4211 := by
  apply closeTree state4211 [] cert4211
  · simp
  · decide
def state4242 := stateFrom [32, 17, 31, 2, 1, 0] 9665298450 6979780652
def cert4242 : SearchTree := .node [(4, .node [(8, .node []), (23, .node [])]), (14, .node [(10, .node []), (29, .node [])]), (19, .node [(23, .node [])])]
theorem tree4242 : Closed state4242 := by
  apply closeTree state4242 [] cert4242
  · simp
  · decide
def state4243 := stateFrom [17, 31, 2, 1, 0] 9665298450 6979780652
def cert4243 : SearchTree := .node [(32, .hole 0)]
theorem tree4243 : Closed state4243 := by
  apply closeTree state4243 [state4242] cert4243
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4242
  · decide
def state4246 := stateFrom [19, 31, 2, 1, 0] 9668005906 6980206636
def cert4246 : SearchTree := .node []
theorem tree4246 : Closed state4246 := by
  apply closeTree state4246 [] cert4246
  · simp
  · decide
def state4250 := stateFrom [21, 31, 2, 1, 0] 9681011730 6982492204
def cert4250 : SearchTree := .node []
theorem tree4250 : Closed state4250 := by
  apply closeTree state4250 [] cert4250
  · simp
  · decide
def state4253 := stateFrom [23, 31, 2, 1, 0] 9732890898 6991910956
def cert4253 : SearchTree := .node []
theorem tree4253 : Closed state4253 := by
  apply closeTree state4253 [] cert4253
  · simp
  · decide
def state4256 := stateFrom [27, 31, 2, 1, 0] 9697231378 7180648876
def cert4256 : SearchTree := .node []
theorem tree4256 : Closed state4256 := by
  apply closeTree state4256 [] cert4256
  · simp
  · decide
def state4257 := stateFrom [32, 31, 2, 1, 0] 9663676434 6979321900
def cert4257 : SearchTree := .node []
theorem tree4257 : Closed state4257 := by
  apply closeTree state4257 [] cert4257
  · simp
  · decide
def state4258 := stateFrom [31, 2, 1, 0] 9663676434 6979321900
def cert4258 : SearchTree := .node [(3, .node []), (6, .node [(32, .node [(4, .node [(13, .node [])]), (8, .node [(16, .node [])])])]), (8, .node []), (10, .hole 0), (11, .hole 1), (14, .hole 2), (15, .hole 3), (17, .hole 4), (19, .hole 5), (21, .hole 6), (23, .hole 7), (27, .hole 8), (32, .hole 9)]
theorem tree4258 : Closed state4258 := by
  apply closeTree state4258 [state4184, state4190, state4197, state4211, state4243, state4246, state4250, state4253, state4256, state4257] cert4258
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree4184
    · exact tree4190
    · exact tree4197
    · exact tree4211
    · exact tree4243
    · exact tree4246
    · exact tree4250
    · exact tree4253
    · exact tree4256
    · exact tree4257
  · decide
def state4327 := stateFrom [12, 32, 2, 1, 0] 10755261450 5381298196
def cert4327 : SearchTree := .node []
theorem tree4327 : Closed state4327 := by
  apply closeTree state4327 [] cert4327
  · simp
  · decide
def state4332 := stateFrom [13, 32, 2, 1, 0] 10746365962 5375012884
def cert4332 : SearchTree := .node []
theorem tree4332 : Closed state4332 := by
  apply closeTree state4332 [] cert4332
  · simp
  · decide
def state4338 := stateFrom [14, 32, 2, 1, 0] 10741944330 5371879444
def cert4338 : SearchTree := .node []
theorem tree4338 : Closed state4338 := by
  apply closeTree state4338 [] cert4338
  · simp
  · decide
def state4344 := stateFrom [15, 32, 2, 1, 0] 10739654666 5370331156
def cert4344 : SearchTree := .node []
theorem tree4344 : Closed state4344 := by
  apply closeTree state4344 [] cert4344
  · simp
  · decide
def state4351 := stateFrom [17, 32, 2, 1, 0] 10737975306 5369167892
def cert4351 : SearchTree := .node []
theorem tree4351 : Closed state4351 := by
  apply closeTree state4351 [] cert4351
  · simp
  · decide
def state4356 := stateFrom [19, 32, 2, 1, 0] 10739654666 5369593876
def cert4356 : SearchTree := .node []
theorem tree4356 : Closed state4356 := by
  apply closeTree state4356 [] cert4356
  · simp
  · decide
def state4360 := stateFrom [20, 32, 2, 1, 0] 10741944330 5370331156
def cert4360 : SearchTree := .node []
theorem tree4360 : Closed state4360 := by
  apply closeTree state4360 [] cert4360
  · simp
  · decide
def state4364 := stateFrom [22, 32, 2, 1, 0] 10755261450 5375012884
def cert4364 : SearchTree := .node []
theorem tree4364 : Closed state4364 := by
  apply closeTree state4364 [] cert4364
  · simp
  · decide
def state4365 := stateFrom [23, 32, 2, 1, 0] 10773078538 5381298196
def cert4365 : SearchTree := .node []
theorem tree4365 : Closed state4365 := by
  apply closeTree state4365 [] cert4365
  · simp
  · decide
def state4367 := stateFrom [25, 32, 2, 1, 0] 10880026762 5419042324
def cert4367 : SearchTree := .node []
theorem tree4367 : Closed state4367 := by
  apply closeTree state4367 [] cert4367
  · simp
  · decide
def state4368 := stateFrom [26, 32, 2, 1, 0] 11022632010 5469373204
def cert4368 : SearchTree := .node []
theorem tree4368 : Closed state4368 := by
  apply closeTree state4368 [] cert4368
  · simp
  · decide
def state4369 := stateFrom [27, 32, 2, 1, 0] 11307844138 5570036116
def cert4369 : SearchTree := .node []
theorem tree4369 : Closed state4369 := by
  apply closeTree state4369 [] cert4369
  · simp
  · decide
def state4370 := stateFrom [29, 32, 2, 1, 0] 10871636106 6174015604
def cert4370 : SearchTree := .node []
theorem tree4370 : Closed state4370 := by
  apply closeTree state4370 [] cert4370
  · simp
  · decide
def state4371 := stateFrom [32, 2, 1, 0] 10737418250 5368709140
def cert4371 : SearchTree := .node [(5, .node [(29, .node [(7, .node [(14, .node [])]), (27, .node [])])]), (7, .node []), (8, .node []), (9, .node []), (12, .hole 0), (13, .hole 1), (14, .hole 2), (15, .hole 3), (17, .hole 4), (19, .hole 5), (20, .hole 6), (22, .hole 7), (23, .hole 8), (25, .hole 9), (26, .hole 10), (27, .hole 11), (29, .hole 12)]
theorem tree4371 : Closed state4371 := by
  apply closeTree state4371 [state4327, state4332, state4338, state4344, state4351, state4356, state4360, state4364, state4365, state4367, state4368, state4369, state4370] cert4371
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree4327
    · exact tree4332
    · exact tree4338
    · exact tree4344
    · exact tree4351
    · exact tree4356
    · exact tree4360
    · exact tree4364
    · exact tree4365
    · exact tree4367
    · exact tree4368
    · exact tree4369
    · exact tree4370
  · decide
def state4372 := stateFrom [2, 1, 0] 8589934594 4294967300
def cert4372 : SearchTree := .node [(4, .hole 0), (5, .hole 1), (6, .hole 2), (7, .hole 3), (8, .hole 4), (9, .hole 5), (10, .hole 6), (11, .hole 7), (12, .hole 8), (13, .hole 9), (14, .hole 10), (15, .hole 11), (16, .hole 12), (17, .hole 13), (18, .hole 14), (19, .hole 15), (20, .hole 16), (21, .hole 17), (22, .hole 18), (23, .hole 19), (24, .hole 20), (25, .hole 21), (26, .hole 22), (27, .hole 23), (28, .hole 24), (29, .hole 25), (30, .hole 26), (31, .hole 27), (32, .hole 28)]
theorem tree4372 : Closed state4372 := by
  apply closeTree state4372 [state162, state261, state360, state584, state722, state830, state954, state1079, state1168, state1230, state1352, state1628, state1781, state1864, state2246, state2546, state2696, state2868, state3005, state3120, state3299, state3485, state3610, state3760, state3886, state4006, state4121, state4258, state4371] cert4372
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree162
    · exact tree261
    · exact tree360
    · exact tree584
    · exact tree722
    · exact tree830
    · exact tree954
    · exact tree1079
    · exact tree1168
    · exact tree1230
    · exact tree1352
    · exact tree1628
    · exact tree1781
    · exact tree1864
    · exact tree2246
    · exact tree2546
    · exact tree2696
    · exact tree2868
    · exact tree3005
    · exact tree3120
    · exact tree3299
    · exact tree3485
    · exact tree3610
    · exact tree3760
    · exact tree3886
    · exact tree4006
    · exact tree4121
    · exact tree4258
    · exact tree4371
  · decide
def state4413 := stateFrom [29, 8, 7, 6, 3, 1, 0] 14495514678 2631940552
def cert4413 : SearchTree := .node [(24, .node [(27, .node [(26, .node [])])]), (25, .node [(28, .node [(26, .node [])])]), (27, .node []), (28, .node [])]
theorem tree4413 : Closed state4413 := by
  apply closeTree state4413 [] cert4413
  · simp
  · decide
def state4414 := stateFrom [8, 7, 6, 3, 1, 0] 14495514678 2617246152
def cert4414 : SearchTree := .node [(29, .hole 0)]
theorem tree4414 : Closed state4414 := by
  apply closeTree state4414 [state4413] cert4414
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4413
  · decide
def state4433 := stateFrom [7, 6, 3, 1, 0] 14495514678 2550137032
def cert4433 : SearchTree := .node [(8, .hole 0), (11, .node [])]
theorem tree4433 : Closed state4433 := by
  apply closeTree state4433 [state4414] cert4433
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4414
  · decide
def state4478 := stateFrom [6, 3, 1, 0] 13421772838 2415919176
def cert4478 : SearchTree := .node [(4, .node []), (7, .hole 0), (8, .node []), (10, .node []), (11, .node []), (21, .node []), (22, .node [])]
theorem tree4478 : Closed state4478 := by
  apply closeTree state4478 [state4433] cert4478
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4433
  · decide
def state4546 := stateFrom [31, 7, 3, 1, 0] 13170115654 3355443352
def cert4546 : SearchTree := .node []
theorem tree4546 : Closed state4546 := by
  apply closeTree state4546 [] cert4546
  · simp
  · decide
def state4547 := stateFrom [7, 3, 1, 0] 13153337414 3355443352
def cert4547 : SearchTree := .node [(5, .node []), (8, .node [(9, .node [(28, .node [(27, .node [])])])]), (9, .node []), (20, .node []), (22, .node []), (31, .hole 0)]
theorem tree4547 : Closed state4547 := by
  apply closeTree state4547 [state4546] cert4547
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4546
  · decide
end E34C.Sorted34

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state4601 := stateFrom [8, 3, 1, 0] 13019119750 2751463720
def cert4601 : SearchTree := .node [(9, .node [(10, .node [(27, .node []), (32, .node [(26, .node [])])])]), (10, .node []), (15, .node []), (30, .node [])]
theorem tree4601 : Closed state4601 := by
  apply closeTree state4601 [] cert4601
  · simp
  · decide
def state4666 := stateFrom [32, 11, 10, 9, 3, 1, 0] 13086228870 3017817704
def cert4666 : SearchTree := .node [(6, .node [(31, .node [])]), (25, .node [(31, .node [])]), (31, .node [])]
theorem tree4666 : Closed state4666 := by
  apply closeTree state4666 [] cert4666
  · simp
  · decide
def state4667 := stateFrom [11, 10, 9, 3, 1, 0] 13086228870 2474643016
def cert4667 : SearchTree := .node [(26, .node [(24, .node []), (25, .node [])]), (32, .hole 0)]
theorem tree4667 : Closed state4667 := by
  apply closeTree state4667 [state4666] cert4667
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4666
  · decide
def state4676 := stateFrom [10, 9, 3, 1, 0] 13086228870 2466252360
def cert4676 : SearchTree := .node [(11, .hole 0)]
theorem tree4676 : Closed state4676 := by
  apply closeTree state4676 [state4667] cert4676
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4667
  · decide
def state4691 := stateFrom [23, 9, 3, 1, 0] 12953075974 2462063176
def cert4691 : SearchTree := .node []
theorem tree4691 : Closed state4691 := by
  apply closeTree state4691 [] cert4691
  · simp
  · decide
def state4695 := stateFrom [29, 9, 3, 1, 0] 12953075974 2986345064
def cert4695 : SearchTree := .node []
theorem tree4695 : Closed state4695 := by
  apply closeTree state4695 [] cert4695
  · simp
  · decide
def state4697 := stateFrom [9, 3, 1, 0] 12952011014 2449474120
def cert4697 : SearchTree := .node [(4, .node []), (7, .node [(11, .node [(30, .node [(28, .node [])]), (32, .node [(28, .node [])])])]), (10, .hole 0), (11, .node []), (23, .hole 1), (29, .hole 2)]
theorem tree4697 : Closed state4697 := by
  apply closeTree state4697 [state4676, state4691, state4695] cert4697
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree4676
    · exact tree4691
    · exact tree4695
  · decide
def state4741 := stateFrom [11, 10, 3, 1, 0] 12985565958 2306870408
def cert4741 : SearchTree := .node [(12, .node [(17, .node [(16, .node [])]), (25, .node [(16, .node []), (17, .node [])])]), (28, .node [])]
theorem tree4741 : Closed state4741 := by
  apply closeTree state4741 [] cert4741
  · simp
  · decide
def state4771 := stateFrom [10, 3, 1, 0] 12918456838 2298479752
def cert4771 : SearchTree := .node [(4, .node []), (8, .node []), (11, .hole 0), (12, .node [(28, .node [(18, .node [(20, .node [])])])]), (18, .node []), (28, .node [])]
theorem tree4771 : Closed state4771 := by
  apply closeTree state4771 [state4741] cert4771
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4741
  · decide
def state4832 := stateFrom [12, 11, 3, 1, 0] 12935235078 2227181832
def cert4832 : SearchTree := .node [(13, .node [(24, .node []), (32, .node [(30, .node []), (31, .node [])])])]
theorem tree4832 : Closed state4832 := by
  apply closeTree state4832 [] cert4832
  · simp
  · decide
def state4856 := stateFrom [27, 11, 3, 1, 0] 12902007814 2357201288
def cert4856 : SearchTree := .node [(28, .node [])]
theorem tree4856 : Closed state4856 := by
  apply closeTree state4856 [] cert4856
  · simp
  · decide
def state4860 := stateFrom [11, 3, 1, 0] 12901680134 2222983432
def cert4860 : SearchTree := .node [(4, .node []), (5, .node []), (7, .node []), (9, .node []), (12, .hole 0), (13, .node []), (20, .node []), (21, .node []), (27, .hole 1), (28, .node [])]
theorem tree4860 : Closed state4860 := by
  apply closeTree state4860 [state4832, state4856] cert4860
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree4832
    · exact tree4856
  · decide
def state4918 := stateFrom [13, 12, 3, 1, 0] 12910070790 2187342344
def cert4918 : SearchTree := .node [(14, .node [(32, .node [(9, .node [(21, .node [])]), (21, .node []), (31, .node [])])])]
theorem tree4918 : Closed state4918 := by
  apply closeTree state4918 [] cert4918
  · simp
  · decide
def state4938 := stateFrom [12, 3, 1, 0] 12893292550 2185237000
def cert4938 : SearchTree := .node [(4, .node []), (5, .node []), (10, .node []), (13, .hole 0), (14, .node []), (26, .node [])]
theorem tree4938 : Closed state4938 := by
  apply closeTree state4938 [state4918] cert4938
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4918
  · decide
def state5010 := stateFrom [32, 15, 14, 13, 3, 1, 0] 12897490950 2705318952
def cert5010 : SearchTree := .node [(9, .node []), (10, .node []), (21, .node []), (31, .node [])]
theorem tree5010 : Closed state5010 := by
  apply closeTree state5010 [] cert5010
  · simp
  · decide
def state5011 := stateFrom [15, 14, 13, 3, 1, 0] 12897490950 2167989256
def cert5011 : SearchTree := .node [(22, .node [(10, .node [(20, .node [])]), (20, .node []), (21, .node [])]), (32, .hole 0)]
theorem tree5011 : Closed state5011 := by
  apply closeTree state5011 [state5010] cert5011
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5010
  · decide
def state5053 := stateFrom [32, 25, 14, 13, 3, 1, 0] 12897490950 2872960680
def cert5053 : SearchTree := .node [(9, .node []), (10, .node [(20, .node []), (31, .node [])]), (20, .node []), (21, .node [(31, .node [])]), (31, .node [])]
theorem tree5053 : Closed state5053 := by
  apply closeTree state5053 [] cert5053
  · simp
  · decide
def state5054 := stateFrom [25, 14, 13, 3, 1, 0] 12897490950 2200987144
def cert5054 : SearchTree := .node [(22, .node [(10, .node [(20, .node [(9, .node [])])]), (20, .node []), (21, .node [])]), (32, .hole 0)]
theorem tree5054 : Closed state5054 := by
  apply closeTree state5054 [state5053] cert5054
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5053
  · decide
def state5058 := stateFrom [14, 13, 3, 1, 0] 12897490950 2167432200
def cert5058 : SearchTree := .node [(15, .hole 0), (25, .hole 1)]
theorem tree5058 : Closed state5058 := by
  apply closeTree state5058 [state5011, state5054] cert5058
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree5011
    · exact tree5054
  · decide
def state5074 := stateFrom [13, 3, 1, 0] 12889100294 2166367240
def cert5074 : SearchTree := .node [(4, .node [(15, .node [])]), (5, .node []), (8, .node []), (11, .node []), (14, .hole 0), (15, .node []), (25, .node [])]
theorem tree5074 : Closed state5074 := by
  apply closeTree state5074 [state5058] cert5074
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5058
  · decide
def state5124 := stateFrom [18, 14, 3, 1, 0] 13961306134 2157398024
def cert5124 : SearchTree := .node []
theorem tree5124 : Closed state5124 := by
  apply closeTree state5124 [] cert5124
  · simp
  · decide
def state5126 := stateFrom [27, 14, 3, 1, 0] 12903785478 2358266248
def cert5126 : SearchTree := .node []
theorem tree5126 : Closed state5126 := by
  apply closeTree state5126 [] cert5126
  · simp
  · decide
def state5130 := stateFrom [14, 3, 1, 0] 12887007238 2156939272
def cert5130 : SearchTree := .node [(4, .node []), (12, .node []), (15, .node [(16, .node [(21, .node [(20, .node [])])]), (27, .node [])]), (16, .node []), (18, .hole 0), (27, .hole 1)]
theorem tree5130 : Closed state5130 := by
  apply closeTree state5130 [state5124, state5126] cert5130
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree5124
    · exact tree5126
  · decide
end E34C.Sorted34
