import Mixed26Compact6Bundle

namespace E34C.Mixed26
set_option maxRecDepth 10000
def state4095 := stateFrom [7, 15, 2, 0] 18882596 821632
def cert4095 : SearchTree := .node [(20, .node [])]
theorem tree4095 : Closed state4095 := by
  apply closeTree state4095 [] cert4095
  · simp
  · decide
def state4100 := stateFrom [8, 15, 2, 0] 17834052 821632
def cert4100 : SearchTree := .node [(21, .node [])]
theorem tree4100 : Closed state4100 := by
  apply closeTree state4100 [] cert4100
  · simp
  · decide
def state4108 := stateFrom [9, 15, 2, 0] 17309828 1215040
def cert4108 : SearchTree := .node [(22, .node [])]
theorem tree4108 : Closed state4108 := by
  apply closeTree state4108 [] cert4108
  · simp
  · decide
def state4113 := stateFrom [10, 15, 2, 0] 17047812 2198560
def cert4113 : SearchTree := .node [(7, .node []), (23, .node [])]
theorem tree4113 : Closed state4113 := by
  apply closeTree state4113 [] cert4113
  · simp
  · decide
def state4122 := stateFrom [12, 15, 2, 0] 16851972 8443912
def cert4122 : SearchTree := .node [(25, .node [])]
theorem tree4122 : Closed state4122 := by
  apply closeTree state4122 [] cert4122
  · simp
  · decide
def state4125 := stateFrom [16, 15, 2, 0] 16805892 33655810
def cert4125 : SearchTree := .node [(3, .node [])]
theorem tree4125 : Closed state4125 := by
  apply closeTree state4125 [] cert4125
  · simp
  · decide
def state4131 := stateFrom [18, 15, 2, 0] 16851972 8685832
def cert4131 : SearchTree := .node [(5, .node [])]
theorem tree4131 : Closed state4131 := by
  apply closeTree state4131 [] cert4131
  · simp
  · decide
def state4135 := stateFrom [19, 15, 2, 0] 16916996 4753552
def cert4135 : SearchTree := .node [(6, .node [])]
theorem tree4135 : Closed state4135 := by
  apply closeTree state4135 [] cert4135
  · simp
  · decide
def state4140 := stateFrom [20, 15, 2, 0] 17047812 3180640
def cert4140 : SearchTree := .node [(7, .node [])]
theorem tree4140 : Closed state4140 := by
  apply closeTree state4140 [] cert4140
  · simp
  · decide
def state4148 := stateFrom [21, 15, 2, 0] 17309828 3180640
def cert4148 : SearchTree := .node [(8, .node [])]
theorem tree4148 : Closed state4148 := by
  apply closeTree state4148 [] cert4148
  · simp
  · decide
def state4153 := stateFrom [22, 15, 2, 0] 17834052 4753552
def cert4153 : SearchTree := .node [(9, .node [])]
theorem tree4153 : Closed state4153 := by
  apply closeTree state4153 [] cert4153
  · simp
  · decide
def state4159 := stateFrom [23, 15, 2, 0] 18882596 8685832
def cert4159 : SearchTree := .node [(10, .node [])]
theorem tree4159 : Closed state4159 := by
  apply closeTree state4159 [] cert4159
  · simp
  · decide
def state4167 := stateFrom [25, 15, 2, 0] 25174028 33655810
def cert4167 : SearchTree := .node [(12, .node [])]
theorem tree4167 : Closed state4167 := by
  apply closeTree state4167 [] cert4167
  · simp
  · decide
def state4168 := stateFrom [15, 2, 0] 16785412 34816
def cert4168 : SearchTree := .node [(3, .node [(16, .node [])]), (4, .node [(6, .node []), (17, .node [])]), (5, .node [(18, .node [])]), (6, .hole 0), (7, .hole 1), (8, .hole 2), (9, .hole 3), (10, .hole 4), (11, .node []), (12, .hole 5), (16, .hole 6), (18, .hole 7), (19, .hole 8), (20, .hole 9), (21, .hole 10), (22, .hole 11), (23, .hole 12), (25, .hole 13)]
theorem tree4168 : Closed state4168 := by
  apply closeTree state4168 [state4088, state4095, state4100, state4108, state4113, state4122, state4125, state4131, state4135, state4140, state4148, state4153, state4159, state4167] cert4168
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree4088
    · exact tree4095
    · exact tree4100
    · exact tree4108
    · exact tree4113
    · exact tree4122
    · exact tree4125
    · exact tree4131
    · exact tree4135
    · exact tree4140
    · exact tree4148
    · exact tree4153
    · exact tree4159
    · exact tree4167
  · decide
def state4187 := stateFrom [15, 3, 16, 2, 0] 50352134 8498184
def cert4187 : SearchTree := .node [(17, .node [(12, .node [(10, .node []), (11, .node [])]), (24, .node []), (25, .node [(11, .node []), (23, .node [])])])]
theorem tree4187 : Closed state4187 := by
  apply closeTree state4187 [] cert4187
  · simp
  · decide
def state4205 := stateFrom [17, 3, 16, 2, 0] 50352134 8629768
def cert4205 : SearchTree := .node [(15, .node [(12, .node [(10, .node []), (11, .node [])]), (24, .node []), (25, .node [(11, .node []), (23, .node [])])])]
theorem tree4205 : Closed state4205 := by
  apply closeTree state4205 [] cert4205
  · simp
  · decide
def state4207 := stateFrom [3, 16, 2, 0] 50352134 8463368
def cert4207 : SearchTree := .node [(15, .hole 0), (17, .hole 1)]
theorem tree4207 : Closed state4207 := by
  apply closeTree state4207 [state4187, state4205] cert4207
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree4187
    · exact tree4205
  · decide
def state4242 := stateFrom [8, 16, 2, 0] 17846340 328960
def cert4242 : SearchTree := .node [(10, .node [])]
theorem tree4242 : Closed state4242 := by
  apply closeTree state4242 [] cert4242
  · simp
  · decide
def state4251 := stateFrom [11, 16, 2, 0] 16929284 2198560
def cert4251 : SearchTree := .node []
theorem tree4251 : Closed state4251 := by
  apply closeTree state4251 [] cert4251
  · simp
  · decide
def state4257 := stateFrom [13, 16, 2, 0] 16832516 8463368
def cert4257 : SearchTree := .node [(1, .node [])]
theorem tree4257 : Closed state4257 := by
  apply closeTree state4257 [] cert4257
  · simp
  · decide
def state4260 := stateFrom [15, 16, 2, 0] 16805892 33655810
def cert4260 : SearchTree := .node [(3, .node [])]
theorem tree4260 : Closed state4260 := by
  apply closeTree state4260 [] cert4260
  · simp
  · decide
def state4265 := stateFrom [17, 16, 2, 0] 16832516 33752578
def cert4265 : SearchTree := .node [(3, .node [])]
theorem tree4265 : Closed state4265 := by
  apply closeTree state4265 [] cert4265
  · simp
  · decide
def state4272 := stateFrom [19, 16, 2, 0] 16929284 8979592
def cert4272 : SearchTree := .node [(7, .node [])]
theorem tree4272 : Closed state4272 := by
  apply closeTree state4272 [] cert4272
  · simp
  · decide
def state4274 := stateFrom [20, 16, 2, 0] 17060100 5309520
def cert4274 : SearchTree := .node []
theorem tree4274 : Closed state4274 := by
  apply closeTree state4274 [] cert4274
  · simp
  · decide
def state4277 := stateFrom [21, 16, 2, 0] 17322116 2163744
def cert4277 : SearchTree := .node [(23, .node [])]
theorem tree4277 : Closed state4277 := by
  apply closeTree state4277 [] cert4277
  · simp
  · decide
def state4281 := stateFrom [23, 16, 2, 0] 18894884 8979592
def cert4281 : SearchTree := .node [(11, .node []), (18, .node [])]
theorem tree4281 : Closed state4281 := by
  apply closeTree state4281 [] cert4281
  · simp
  · decide
def state4287 := stateFrom [25, 16, 2, 0] 25186316 33752578
def cert4287 : SearchTree := .node []
theorem tree4287 : Closed state4287 := by
  apply closeTree state4287 [] cert4287
  · simp
  · decide
def state4288 := stateFrom [16, 2, 0] 16797700 66560
def cert4288 : SearchTree := .node [(3, .hole 0), (5, .node []), (6, .node [(18, .node [(20, .node [])]), (20, .node [(18, .node [])])]), (7, .node []), (8, .hole 1), (10, .node []), (11, .hole 2), (13, .hole 3), (15, .hole 4), (17, .hole 5), (19, .hole 6), (20, .hole 7), (21, .hole 8), (23, .hole 9), (25, .hole 10)]
theorem tree4288 : Closed state4288 := by
  apply closeTree state4288 [state4207, state4242, state4251, state4257, state4260, state4265, state4272, state4274, state4277, state4281, state4287] cert4288
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree4207
    · exact tree4242
    · exact tree4251
    · exact tree4257
    · exact tree4260
    · exact tree4265
    · exact tree4272
    · exact tree4274
    · exact tree4277
    · exact tree4281
    · exact tree4287
  · decide
def state4334 := stateFrom [9, 17, 2, 0] 17336452 393984
def cert4334 : SearchTree := .node []
theorem tree4334 : Closed state4334 := by
  apply closeTree state4334 [] cert4334
  · simp
  · decide
def state4339 := stateFrom [10, 17, 2, 0] 17074436 722560
def cert4339 : SearchTree := .node []
theorem tree4339 : Closed state4339 := by
  apply closeTree state4339 [] cert4339
  · simp
  · decide
def state4355 := stateFrom [13, 17, 2, 0] 16812036 4334096
def cert4355 : SearchTree := .node [(6, .node []), (19, .node [])]
theorem tree4355 : Closed state4355 := by
  apply closeTree state4355 [] cert4355
  · simp
  · decide
def state4360 := stateFrom [16, 17, 2, 0] 16832516 33752578
def cert4360 : SearchTree := .node [(3, .node [])]
theorem tree4360 : Closed state4360 := by
  apply closeTree state4360 [] cert4360
  · simp
  · decide
def state4367 := stateFrom [21, 17, 2, 0] 17336452 6423088
def cert4367 : SearchTree := .node [(6, .node [])]
theorem tree4367 : Closed state4367 := by
  apply closeTree state4367 [] cert4367
  · simp
  · decide
def state4372 := stateFrom [22, 17, 2, 0] 17860676 6423088
def cert4372 : SearchTree := .node []
theorem tree4372 : Closed state4372 := by
  apply closeTree state4372 [] cert4372
  · simp
  · decide
def state4375 := stateFrom [17, 2, 0] 16812036 131584
def cert4375 : SearchTree := .node [(3, .node [(16, .node [])]), (4, .node [(6, .node []), (19, .node [])]), (7, .node []), (8, .node [(19, .node [])]), (9, .hole 0), (10, .hole 1), (13, .hole 2), (16, .hole 3), (21, .hole 4), (22, .hole 5)]
theorem tree4375 : Closed state4375 := by
  apply closeTree state4375 [state4334, state4339, state4355, state4360, state4367, state4372] cert4375
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree4334
    · exact tree4339
    · exact tree4355
    · exact tree4360
    · exact tree4367
    · exact tree4372
  · decide
def state4415 := stateFrom [9, 18, 2, 0] 17368196 393984
def cert4415 : SearchTree := .node [(11, .node [])]
theorem tree4415 : Closed state4415 := by
  apply closeTree state4415 [] cert4415
  · simp
  · decide
def state4433 := stateFrom [12, 18, 2, 0] 16843780 1331520
def cert4433 : SearchTree := .node [(8, .node []), (14, .node [])]
theorem tree4433 : Closed state4433 := by
  apply closeTree state4433 [] cert4433
  · simp
  · decide
def state4437 := stateFrom [13, 18, 2, 0] 16878596 2367776
def cert4437 : SearchTree := .node []
theorem tree4437 : Closed state4437 := by
  apply closeTree state4437 [] cert4437
  · simp
  · decide
def state4443 := stateFrom [15, 18, 2, 0] 16851972 8685832
def cert4443 : SearchTree := .node [(5, .node [])]
theorem tree4443 : Closed state4443 := by
  apply closeTree state4443 [] cert4443
  · simp
  · decide
def state4448 := stateFrom [19, 18, 2, 0] 16975364 34341250
def cert4448 : SearchTree := .node []
theorem tree4448 : Closed state4448 := by
  apply closeTree state4448 [] cert4448
  · simp
  · decide
def state4451 := stateFrom [22, 18, 2, 0] 17892420 4456720
def cert4451 : SearchTree := .node []
theorem tree4451 : Closed state4451 := by
  apply closeTree state4451 [] cert4451
  · simp
  · decide
def state4453 := stateFrom [18, 2, 0] 16843780 262400
def cert4453 : SearchTree := .node [(3, .node []), (4, .node [(20, .node [])]), (5, .node []), (6, .node [(8, .node [])]), (7, .node []), (9, .hole 0), (11, .node []), (12, .hole 1), (13, .hole 2), (15, .hole 3), (19, .hole 4), (22, .hole 5)]
theorem tree4453 : Closed state4453 := by
  apply closeTree state4453 [state4415, state4433, state4437, state4443, state4448, state4451] cert4453
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree4415
    · exact tree4433
    · exact tree4437
    · exact tree4443
    · exact tree4448
    · exact tree4451
  · decide
def state4496 := stateFrom [6, 19, 2, 0] 21103124 1581248
def cert4496 : SearchTree := .node [(8, .node []), (10, .node []), (15, .node []), (21, .node []), (23, .node [])]
theorem tree4496 : Closed state4496 := by
  apply closeTree state4496 [] cert4496
  · simp
  · decide
end E34C.Mixed26

namespace E34C.Mixed26
set_option maxRecDepth 10000
def state4521 := stateFrom [11, 19, 2, 0] 16908804 821632
def cert4521 : SearchTree := .node [(10, .node []), (15, .node []), (20, .node [])]
theorem tree4521 : Closed state4521 := by
  apply closeTree state4521 [] cert4521
  · simp
  · decide
def state4527 := stateFrom [12, 19, 2, 0] 16975364 544896
def cert4527 : SearchTree := .node [(21, .node [])]
theorem tree4527 : Closed state4527 := by
  apply closeTree state4527 [] cert4527
  · simp
  · decide
def state4534 := stateFrom [13, 19, 2, 0] 16943620 1581248
def cert4534 : SearchTree := .node []
theorem tree4534 : Closed state4534 := by
  apply closeTree state4534 [] cert4534
  · simp
  · decide
def state4538 := stateFrom [15, 19, 2, 0] 16916996 4753552
def cert4538 : SearchTree := .node [(6, .node [])]
theorem tree4538 : Closed state4538 := by
  apply closeTree state4538 [] cert4538
  · simp
  · decide
def state4545 := stateFrom [16, 19, 2, 0] 16929284 8979592
def cert4545 : SearchTree := .node [(7, .node [])]
theorem tree4545 : Closed state4545 := by
  apply closeTree state4545 [] cert4545
  · simp
  · decide
def state4549 := stateFrom [18, 19, 2, 0] 16975364 34341250
def cert4549 : SearchTree := .node []
theorem tree4549 : Closed state4549 := by
  apply closeTree state4549 [] cert4549
  · simp
  · decide
def state4552 := stateFrom [20, 19, 2, 0] 17171204 35127490
def cert4552 : SearchTree := .node []
theorem tree4552 : Closed state4552 := by
  apply closeTree state4552 [] cert4552
  · simp
  · decide
def state4557 := stateFrom [22, 19, 2, 0] 17957444 13107352
def cert4557 : SearchTree := .node []
theorem tree4557 : Closed state4557 := by
  apply closeTree state4557 [] cert4557
  · simp
  · decide
def state4564 := stateFrom [23, 19, 2, 0] 19005988 13107352
def cert4564 : SearchTree := .node []
theorem tree4564 : Closed state4564 := by
  apply closeTree state4564 [] cert4564
  · simp
  · decide
def state4571 := stateFrom [25, 19, 2, 0] 25297420 35127490
def cert4571 : SearchTree := .node []
theorem tree4571 : Closed state4571 := by
  apply closeTree state4571 [] cert4571
  · simp
  · decide
def state4572 := stateFrom [19, 2, 0] 16908804 524416
def cert4572 : SearchTree := .node [(3, .node [(20, .node [])]), (4, .node [(6, .node []), (13, .node []), (21, .node [])]), (6, .hole 0), (7, .node []), (8, .node []), (11, .hole 1), (12, .hole 2), (13, .hole 3), (15, .hole 4), (16, .hole 5), (18, .hole 6), (20, .hole 7), (22, .hole 8), (23, .hole 9), (25, .hole 10)]
theorem tree4572 : Closed state4572 := by
  apply closeTree state4572 [state4496, state4521, state4527, state4534, state4538, state4545, state4549, state4552, state4557, state4564, state4571] cert4572
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree4496
    · exact tree4521
    · exact tree4527
    · exact tree4534
    · exact tree4538
    · exact tree4545
    · exact tree4549
    · exact tree4552
    · exact tree4557
    · exact tree4564
    · exact tree4571
  · decide
def state4624 := stateFrom [10, 20, 2, 0] 17039620 1115200
def cert4624 : SearchTree := .node [(12, .node []), (15, .node []), (22, .node [])]
theorem tree4624 : Closed state4624 := by
  apply closeTree state4624 [] cert4624
  · simp
  · decide
def state4630 := stateFrom [13, 20, 2, 0] 17074436 1581248
def cert4630 : SearchTree := .node []
theorem tree4630 : Closed state4630 := by
  apply closeTree state4630 [] cert4630
  · simp
  · decide
def state4635 := stateFrom [15, 20, 2, 0] 17047812 3180640
def cert4635 : SearchTree := .node [(7, .node [])]
theorem tree4635 : Closed state4635 := by
  apply closeTree state4635 [] cert4635
  · simp
  · decide
def state4637 := stateFrom [16, 20, 2, 0] 17060100 5309520
def cert4637 : SearchTree := .node []
theorem tree4637 : Closed state4637 := by
  apply closeTree state4637 [] cert4637
  · simp
  · decide
def state4641 := stateFrom [19, 20, 2, 0] 17171204 35127490
def cert4641 : SearchTree := .node []
theorem tree4641 : Closed state4641 := by
  apply closeTree state4641 [] cert4641
  · simp
  · decide
def state4649 := stateFrom [23, 20, 2, 0] 19136804 9437256
def cert4649 : SearchTree := .node [(15, .node []), (25, .node [])]
theorem tree4649 : Closed state4649 := by
  apply closeTree state4649 [] cert4649
  · simp
  · decide
def state4655 := stateFrom [25, 20, 2, 0] 25428236 36700258
def cert4655 : SearchTree := .node []
theorem tree4655 : Closed state4655 := by
  apply closeTree state4655 [] cert4655
  · simp
  · decide
def state4656 := stateFrom [20, 2, 0] 17039620 1048640
def cert4656 : SearchTree := .node [(3, .node []), (4, .node [(6, .node []), (12, .node []), (22, .node [])]), (5, .node []), (6, .node []), (7, .node []), (10, .hole 0), (13, .hole 1), (15, .hole 2), (16, .hole 3), (19, .hole 4), (23, .hole 5), (25, .hole 6)]
theorem tree4656 : Closed state4656 := by
  apply closeTree state4656 [state4624, state4630, state4635, state4637, state4641, state4649, state4655] cert4656
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree4624
    · exact tree4630
    · exact tree4635
    · exact tree4637
    · exact tree4641
    · exact tree4649
    · exact tree4655
  · decide
def state4710 := stateFrom [9, 21, 2, 0] 17301636 2249248
def cert4710 : SearchTree := .node []
theorem tree4710 : Closed state4710 := by
  apply closeTree state4710 [] cert4710
  · simp
  · decide
def state4717 := stateFrom [10, 21, 2, 0] 17564036 2198560
def cert4717 : SearchTree := .node []
theorem tree4717 : Closed state4717 := by
  apply closeTree state4717 [] cert4717
  · simp
  · decide
def state4725 := stateFrom [11, 21, 2, 0] 17433220 2198560
def cert4725 : SearchTree := .node []
theorem tree4725 : Closed state4725 := by
  apply closeTree state4725 [] cert4725
  · simp
  · decide
def state4731 := stateFrom [12, 21, 2, 0] 17368196 2249248
def cert4731 : SearchTree := .node []
theorem tree4731 : Closed state4731 := by
  apply closeTree state4731 [] cert4731
  · simp
  · decide
def state4737 := stateFrom [13, 21, 2, 0] 17336452 2367776
def cert4737 : SearchTree := .node []
theorem tree4737 : Closed state4737 := by
  apply closeTree state4737 [] cert4737
  · simp
  · decide
def state4745 := stateFrom [15, 21, 2, 0] 17309828 3180640
def cert4745 : SearchTree := .node [(8, .node [])]
theorem tree4745 : Closed state4745 := by
  apply closeTree state4745 [] cert4745
  · simp
  · decide
def state4748 := stateFrom [16, 21, 2, 0] 17322116 2163744
def cert4748 : SearchTree := .node [(23, .node [])]
theorem tree4748 : Closed state4748 := by
  apply closeTree state4748 [] cert4748
  · simp
  · decide
def state4753 := stateFrom [17, 21, 2, 0] 17336452 6423088
def cert4753 : SearchTree := .node [(6, .node [])]
theorem tree4753 : Closed state4753 := by
  apply closeTree state4753 [] cert4753
  · simp
  · decide
def state4759 := stateFrom [22, 21, 2, 0] 18350276 39845938
def cert4759 : SearchTree := .node []
theorem tree4759 : Closed state4759 := by
  apply closeTree state4759 [] cert4759
  · simp
  · decide
def state4765 := stateFrom [25, 21, 2, 0] 25690252 39845938
def cert4765 : SearchTree := .node []
theorem tree4765 : Closed state4765 := by
  apply closeTree state4765 [] cert4765
  · simp
  · decide
def state4766 := stateFrom [21, 2, 0] 17301636 2097184
def cert4766 : SearchTree := .node [(3, .node [(22, .node [])]), (4, .node [(6, .node []), (23, .node [])]), (5, .node []), (6, .node []), (8, .node []), (9, .hole 0), (10, .hole 1), (11, .hole 2), (12, .hole 3), (13, .hole 4), (15, .hole 5), (16, .hole 6), (17, .hole 7), (22, .hole 8), (25, .hole 9)]
theorem tree4766 : Closed state4766 := by
  apply closeTree state4766 [state4710, state4717, state4725, state4731, state4737, state4745, state4748, state4753, state4759, state4765] cert4766
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree4710
    · exact tree4717
    · exact tree4725
    · exact tree4731
    · exact tree4737
    · exact tree4745
    · exact tree4748
    · exact tree4753
    · exact tree4759
    · exact tree4765
  · decide
def state4810 := stateFrom [9, 22, 2, 0] 18350276 4334096
def cert4810 : SearchTree := .node [(15, .node [])]
theorem tree4810 : Closed state4810 := by
  apply closeTree state4810 [] cert4810
  · simp
  · decide
def state4813 := stateFrom [10, 22, 2, 0] 18088260 4281360
def cert4813 : SearchTree := .node [(16, .node [])]
theorem tree4813 : Closed state4813 := by
  apply closeTree state4813 [] cert4813
  · simp
  · decide
def state4818 := stateFrom [11, 22, 2, 0] 17957444 4229136
def cert4818 : SearchTree := .node [(13, .node [])]
theorem tree4818 : Closed state4818 := by
  apply closeTree state4818 [] cert4818
  · simp
  · decide
def state4827 := stateFrom [15, 22, 2, 0] 17834052 4753552
def cert4827 : SearchTree := .node [(9, .node [])]
theorem tree4827 : Closed state4827 := by
  apply closeTree state4827 [] cert4827
  · simp
  · decide
def state4832 := stateFrom [17, 22, 2, 0] 17860676 6423088
def cert4832 : SearchTree := .node []
theorem tree4832 : Closed state4832 := by
  apply closeTree state4832 [] cert4832
  · simp
  · decide
def state4834 := stateFrom [18, 22, 2, 0] 17892420 4456720
def cert4834 : SearchTree := .node []
theorem tree4834 : Closed state4834 := by
  apply closeTree state4834 [] cert4834
  · simp
  · decide
def state4839 := stateFrom [19, 22, 2, 0] 17957444 13107352
def cert4839 : SearchTree := .node []
theorem tree4839 : Closed state4839 := by
  apply closeTree state4839 [] cert4839
  · simp
  · decide
def state4843 := stateFrom [21, 22, 2, 0] 18350276 39845938
def cert4843 : SearchTree := .node []
theorem tree4843 : Closed state4843 := by
  apply closeTree state4843 [] cert4843
  · simp
  · decide
def state4847 := stateFrom [23, 22, 2, 0] 19923044 46137370
def cert4847 : SearchTree := .node []
theorem tree4847 : Closed state4847 := by
  apply closeTree state4847 [] cert4847
  · simp
  · decide
def state4848 := stateFrom [22, 2, 0] 17825860 4194320
def cert4848 : SearchTree := .node [(3, .node [(23, .node [])]), (4, .node [(10, .node [])]), (5, .node []), (7, .node []), (8, .node []), (9, .hole 0), (10, .hole 1), (11, .hole 2), (13, .node []), (15, .hole 3), (17, .hole 4), (18, .hole 5), (19, .hole 6), (21, .hole 7), (23, .hole 8)]
theorem tree4848 : Closed state4848 := by
  apply closeTree state4848 [state4810, state4813, state4818, state4827, state4832, state4834, state4839, state4843, state4847] cert4848
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree4810
    · exact tree4813
    · exact tree4818
    · exact tree4827
    · exact tree4832
    · exact tree4834
    · exact tree4839
    · exact tree4843
    · exact tree4847
  · decide
def state4889 := stateFrom [7, 23, 2, 0] 18874404 8979592
def cert4889 : SearchTree := .node [(9, .node []), (15, .node []), (25, .node [])]
theorem tree4889 : Closed state4889 := by
  apply closeTree state4889 [] cert4889
  · simp
  · decide
def state4898 := stateFrom [10, 23, 2, 0] 19136804 8463368
def cert4898 : SearchTree := .node [(15, .node [])]
theorem tree4898 : Closed state4898 := by
  apply closeTree state4898 [] cert4898
  · simp
  · decide
def state4905 := stateFrom [12, 23, 2, 0] 18940964 8443912
def cert4905 : SearchTree := .node []
theorem tree4905 : Closed state4905 := by
  apply closeTree state4905 [] cert4905
  · simp
  · decide
def state4910 := stateFrom [13, 23, 2, 0] 18909220 8463368
def cert4910 : SearchTree := .node []
theorem tree4910 : Closed state4910 := by
  apply closeTree state4910 [] cert4910
  · simp
  · decide
def state4916 := stateFrom [15, 23, 2, 0] 18882596 8685832
def cert4916 : SearchTree := .node [(10, .node [])]
theorem tree4916 : Closed state4916 := by
  apply closeTree state4916 [] cert4916
  · simp
  · decide
def state4920 := stateFrom [16, 23, 2, 0] 18894884 8979592
def cert4920 : SearchTree := .node [(11, .node []), (18, .node [])]
theorem tree4920 : Closed state4920 := by
  apply closeTree state4920 [] cert4920
  · simp
  · decide
def state4928 := stateFrom [19, 23, 2, 0] 19005988 13107352
def cert4928 : SearchTree := .node []
theorem tree4928 : Closed state4928 := by
  apply closeTree state4928 [] cert4928
  · simp
  · decide
def state4935 := stateFrom [20, 23, 2, 0] 19136804 9437256
def cert4935 : SearchTree := .node [(15, .node []), (25, .node [])]
theorem tree4935 : Closed state4935 := by
  apply closeTree state4935 [] cert4935
  · simp
  · decide
def state4939 := stateFrom [22, 23, 2, 0] 19923044 46137370
def cert4939 : SearchTree := .node []
theorem tree4939 : Closed state4939 := by
  apply closeTree state4939 [] cert4939
  · simp
  · decide
def state4940 := stateFrom [23, 2, 0] 18874404 8388616
def cert4940 : SearchTree := .node [(3, .node []), (4, .node [(9, .node []), (18, .node []), (25, .node [])]), (6, .node []), (7, .hole 0), (9, .node [(16, .node [])]), (10, .hole 1), (12, .hole 2), (13, .hole 3), (15, .hole 4), (16, .hole 5), (19, .hole 6), (20, .hole 7), (22, .hole 8)]
theorem tree4940 : Closed state4940 := by
  apply closeTree state4940 [state4889, state4898, state4905, state4910, state4916, state4920, state4928, state4935, state4939] cert4940
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree4889
    · exact tree4898
    · exact tree4905
    · exact tree4910
    · exact tree4916
    · exact tree4920
    · exact tree4928
    · exact tree4935
    · exact tree4939
  · decide
def state5004 := stateFrom [12, 25, 2, 0] 25232396 33583106
def cert5004 : SearchTree := .node []
theorem tree5004 : Closed state5004 := by
  apply closeTree state5004 [] cert5004
  · simp
  · decide
def state5010 := stateFrom [13, 25, 2, 0] 25200652 33583106
def cert5010 : SearchTree := .node []
theorem tree5010 : Closed state5010 := by
  apply closeTree state5010 [] cert5010
  · simp
  · decide
def state5018 := stateFrom [15, 25, 2, 0] 25174028 33655810
def cert5018 : SearchTree := .node [(12, .node [])]
theorem tree5018 : Closed state5018 := by
  apply closeTree state5018 [] cert5018
  · simp
  · decide
def state5024 := stateFrom [16, 25, 2, 0] 25186316 33752578
def cert5024 : SearchTree := .node []
theorem tree5024 : Closed state5024 := by
  apply closeTree state5024 [] cert5024
  · simp
  · decide
def state5033 := stateFrom [19, 25, 2, 0] 25297420 35127490
def cert5033 : SearchTree := .node []
theorem tree5033 : Closed state5033 := by
  apply closeTree state5033 [] cert5033
  · simp
  · decide
def state5039 := stateFrom [20, 25, 2, 0] 25428236 36700258
def cert5039 : SearchTree := .node []
theorem tree5039 : Closed state5039 := by
  apply closeTree state5039 [] cert5039
  · simp
  · decide
def state5045 := stateFrom [21, 25, 2, 0] 25690252 39845938
def cert5045 : SearchTree := .node []
theorem tree5045 : Closed state5045 := by
  apply closeTree state5045 [] cert5045
  · simp
  · decide
end E34C.Mixed26
