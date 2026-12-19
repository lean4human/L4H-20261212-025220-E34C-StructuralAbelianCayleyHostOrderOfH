import Sorted35Compact8Bundle

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state4933 := stateFrom [30, 5, 33, 2, 1, 0] 21776827530 12348031092
def cert4933 : SearchTree := .node [(7, .node [(14, .node []), (17, .node [])]), (10, .node [(13, .node [])]), (25, .node [(22, .node [])]), (28, .hole 0)]
theorem tree4933 : Closed state4933 := by
  apply closeTree state4933 [state4932] cert4933
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4932
  · decide
def state4934 := stateFrom [5, 33, 2, 1, 0] 21743272074 11811160116
def cert4934 : SearchTree := .node [(30, .hole 0)]
theorem tree4934 : Closed state4934 := by
  apply closeTree state4934 [state4933] cert4934
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4933
  · decide
def state5006 := stateFrom [16, 33, 2, 1, 0] 21477343242 10739089428
def cert5006 : SearchTree := .node []
theorem tree5006 : Closed state5006 := by
  apply closeTree state5006 [] cert5006
  · simp
  · decide
def state5013 := stateFrom [18, 33, 2, 1, 0] 21476507658 10737811476
def cert5013 : SearchTree := .node []
theorem tree5013 : Closed state5013 := by
  apply closeTree state5013 [] cert5013
  · simp
  · decide
def state5018 := stateFrom [20, 33, 2, 1, 0] 21479432202 10739089428
def cert5018 : SearchTree := .node []
theorem tree5018 : Closed state5018 := by
  apply closeTree state5018 [] cert5018
  · simp
  · decide
def state5022 := stateFrom [21, 33, 2, 1, 0] 21483819018 10740613140
def cert5022 : SearchTree := .node []
theorem tree5022 : Closed state5022 := by
  apply closeTree state5022 [] cert5022
  · simp
  · decide
def state5026 := stateFrom [22, 33, 2, 1, 0] 21492697098 10743734292
def cert5026 : SearchTree := .node []
theorem tree5026 : Closed state5026 := by
  apply closeTree state5026 [] cert5026
  · simp
  · decide
def state5028 := stateFrom [24, 33, 2, 1, 0] 21546148362 10762590228
def cert5028 : SearchTree := .node []
theorem tree5028 : Closed state5028 := by
  apply closeTree state5028 [] cert5028
  · simp
  · decide
def state5029 := stateFrom [25, 33, 2, 1, 0] 21617447178 10787752980
def cert5029 : SearchTree := .node []
theorem tree5029 : Closed state5029 := by
  apply closeTree state5029 [] cert5029
  · simp
  · decide
def state5030 := stateFrom [26, 33, 2, 1, 0] 21760051338 10838083092
def cert5030 : SearchTree := .node []
theorem tree5030 : Closed state5030 := by
  apply closeTree state5030 [] cert5030
  · simp
  · decide
def state5031 := stateFrom [27, 33, 2, 1, 0] 22045262922 10938745620
def cert5031 : SearchTree := .node []
theorem tree5031 : Closed state5031 := by
  apply closeTree state5031 [] cert5031
  · simp
  · decide
def state5032 := stateFrom [28, 33, 2, 1, 0] 22615687722 11140071828
def cert5032 : SearchTree := .node []
theorem tree5032 : Closed state5032 := by
  apply closeTree state5032 [] cert5032
  · simp
  · decide
def state5033 := stateFrom [30, 33, 2, 1, 0] 21743272074 12348031092
def cert5033 : SearchTree := .node []
theorem tree5033 : Closed state5033 := by
  apply closeTree state5033 [] cert5033
  · simp
  · decide
def state5034 := stateFrom [33, 2, 1, 0] 21474836490 10737418260
def cert5034 : SearchTree := .node [(5, .hole 0), (7, .node []), (8, .node []), (9, .node []), (11, .node []), (12, .node []), (13, .node []), (14, .node []), (15, .node []), (16, .hole 1), (18, .hole 2), (20, .hole 3), (21, .hole 4), (22, .hole 5), (24, .hole 6), (25, .hole 7), (26, .hole 8), (27, .hole 9), (28, .hole 10), (30, .hole 11)]
theorem tree5034 : Closed state5034 := by
  apply closeTree state5034 [state4934, state5006, state5013, state5018, state5022, state5026, state5028, state5029, state5030, state5031, state5032, state5033] cert5034
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree4934
    · exact tree5006
    · exact tree5013
    · exact tree5018
    · exact tree5022
    · exact tree5026
    · exact tree5028
    · exact tree5029
    · exact tree5030
    · exact tree5031
    · exact tree5032
    · exact tree5033
  · decide
def state5035 := stateFrom [2, 1, 0] 17179869186 8589934596
def cert5035 : SearchTree := .node [(4, .hole 0), (5, .hole 1), (6, .hole 2), (7, .hole 3), (8, .hole 4), (9, .hole 5), (10, .hole 6), (11, .hole 7), (12, .hole 8), (13, .hole 9), (14, .hole 10), (15, .hole 11), (16, .hole 12), (17, .hole 13), (20, .hole 14), (21, .hole 15), (22, .hole 16), (23, .hole 17), (24, .hole 18), (25, .hole 19), (26, .hole 20), (27, .hole 21), (28, .hole 22), (29, .hole 23), (30, .hole 24), (31, .hole 25), (32, .hole 26), (33, .hole 27)]
theorem tree5035 : Closed state5035 := by
  apply closeTree state5035 [state222, state409, state563, state790, state1007, state1159, state1373, state1571, state1742, state1966, state2181, state2435, state2572, state2741, state2819, state2960, state3158, state3310, state3477, state3570, state3761, state3946, state4166, state4407, state4548, state4687, state4887, state5034] cert5035
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree222
    · exact tree409
    · exact tree563
    · exact tree790
    · exact tree1007
    · exact tree1159
    · exact tree1373
    · exact tree1571
    · exact tree1742
    · exact tree1966
    · exact tree2181
    · exact tree2435
    · exact tree2572
    · exact tree2741
    · exact tree2819
    · exact tree2960
    · exact tree3158
    · exact tree3310
    · exact tree3477
    · exact tree3570
    · exact tree3761
    · exact tree3946
    · exact tree4166
    · exact tree4407
    · exact tree4548
    · exact tree4687
    · exact tree4887
    · exact tree5034
  · decide
def state5092 := stateFrom [28, 30, 8, 7, 6, 3, 1, 0] 28991029302 5300616648
def cert5092 : SearchTree := .node []
theorem tree5092 : Closed state5092 := by
  apply closeTree state5092 [] cert5092
  · simp
  · decide
def state5093 := stateFrom [29, 30, 8, 7, 6, 3, 1, 0] 28991029302 5333089224
def cert5093 : SearchTree := .node []
theorem tree5093 : Closed state5093 := by
  apply closeTree state5093 [] cert5093
  · simp
  · decide
def state5094 := stateFrom [30, 8, 7, 6, 3, 1, 0] 28991029302 5263866312
def cert5094 : SearchTree := .node [(25, .node [(28, .node [(24, .node []), (27, .node [])])]), (26, .node [(29, .node [(24, .node []), (27, .node [])])]), (28, .hole 0), (29, .hole 1)]
theorem tree5094 : Closed state5094 := by
  apply closeTree state5094 [state5092, state5093] cert5094
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree5092
    · exact tree5093
  · decide
def state5095 := stateFrom [8, 7, 6, 3, 1, 0] 28991029302 5234491848
def cert5095 : SearchTree := .node [(30, .hole 0)]
theorem tree5095 : Closed state5095 := by
  apply closeTree state5095 [state5094] cert5095
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5094
  · decide
def state5115 := stateFrom [7, 6, 3, 1, 0] 28991029302 5100273864
def cert5115 : SearchTree := .node [(8, .hole 0), (11, .node [])]
theorem tree5115 : Closed state5115 := by
  apply closeTree state5115 [state5095] cert5115
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5095
  · decide
def state5144 := stateFrom [11, 6, 3, 1, 0] 26977763622 4882173000
def cert5144 : SearchTree := .node []
theorem tree5144 : Closed state5144 := by
  apply closeTree state5144 [] cert5144
  · simp
  · decide
def state5151 := stateFrom [13, 6, 3, 1, 0] 27145536678 4844433480
def cert5151 : SearchTree := .node []
theorem tree5151 : Closed state5151 := by
  apply closeTree state5151 [] cert5151
  · simp
  · decide
def state5160 := stateFrom [20, 6, 3, 1, 0] 26846052390 4833509448
def cert5160 : SearchTree := .node []
theorem tree5160 : Closed state5160 := by
  apply closeTree state5160 [] cert5160
  · simp
  · decide
def state5163 := stateFrom [22, 6, 3, 1, 0] 26844135462 4838154312
def cert5163 : SearchTree := .node []
theorem tree5163 : Closed state5163 := by
  apply closeTree state5163 [] cert5163
  · simp
  · decide
def state5166 := stateFrom [23, 6, 3, 1, 0] 26845020198 4844433480
def cert5166 : SearchTree := .node []
theorem tree5166 : Closed state5166 := by
  apply closeTree state5166 [] cert5166
  · simp
  · decide
def state5173 := stateFrom [6, 3, 1, 0] 26843545638 4831838280
def cert5173 : SearchTree := .node [(4, .node [(11, .node []), (22, .node [(16, .node [(15, .node []), (32, .node [])])])]), (7, .hole 0), (8, .node []), (10, .node []), (11, .hole 1), (13, .hole 2), (20, .hole 3), (22, .hole 4), (23, .hole 5)]
theorem tree5173 : Closed state5173 := by
  apply closeTree state5173 [state5115, state5144, state5151, state5160, state5163, state5166] cert5173
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree5115
    · exact tree5144
    · exact tree5151
    · exact tree5160
    · exact tree5163
    · exact tree5166
  · decide
def state5223 := stateFrom [8, 7, 3, 1, 0] 27380416614 6845104536
def cert5223 : SearchTree := .node [(9, .node [(29, .node [(27, .node []), (28, .node [])])])]
theorem tree5223 : Closed state5223 := by
  apply closeTree state5223 [] cert5223
  · simp
  · decide
def state5240 := stateFrom [13, 7, 3, 1, 0] 26340230214 6723481752
def cert5240 : SearchTree := .node []
theorem tree5240 : Closed state5240 := by
  apply closeTree state5240 [] cert5240
  · simp
  · decide
def state5253 := stateFrom [32, 7, 3, 1, 0] 26340230214 6710886552
def cert5253 : SearchTree := .node []
theorem tree5253 : Closed state5253 := by
  apply closeTree state5253 [] cert5253
  · simp
  · decide
def state5254 := stateFrom [7, 3, 1, 0] 26306674758 6710886552
def cert5254 : SearchTree := .node [(5, .node [(32, .node [(25, .node [(23, .node [])]), (27, .node [(19, .node []), (21, .node [])])])]), (8, .hole 0), (9, .node []), (13, .hole 1), (32, .hole 2)]
theorem tree5254 : Closed state5254 := by
  apply closeTree state5254 [state5223, state5240, state5253] cert5254
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree5223
    · exact tree5240
    · exact tree5253
  · decide
def state5287 := stateFrom [9, 8, 3, 1, 0] 26575110342 5570036520
def cert5287 : SearchTree := .node [(10, .node [(28, .node [(21, .node []), (22, .node []), (27, .node [])]), (33, .node [(26, .node []), (27, .node [])])])]
theorem tree5287 : Closed state5287 := by
  apply closeTree state5287 [] cert5287
  · simp
  · decide
def state5315 := stateFrom [8, 3, 1, 0] 26038239366 5502927144
def cert5315 : SearchTree := .node [(9, .hole 0), (10, .node []), (23, .node []), (31, .node [])]
theorem tree5315 : Closed state5315 := by
  apply closeTree state5315 [state5287] cert5315
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5287
  · decide
def state5344 := stateFrom [31, 11, 7, 9, 3, 1, 0] 28051505430 6296743656
def cert5344 : SearchTree := .node [(23, .node [(29, .node [])]), (29, .node [])]
theorem tree5344 : Closed state5344 := by
  apply closeTree state5344 [] cert5344
  · simp
  · decide
def state5350 := stateFrom [11, 7, 9, 3, 1, 0] 28051505430 5217717960
def cert5350 : SearchTree := .node [(27, .node [(23, .node []), (25, .node []), (26, .node []), (29, .node [])]), (31, .hole 0), (33, .node [(25, .node []), (29, .node [])])]
theorem tree5350 : Closed state5350 := by
  apply closeTree state5350 [state5344] cert5350
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5344
  · decide
def state5358 := stateFrom [7, 9, 3, 1, 0] 28051505430 5167383240
def cert5358 : SearchTree := .node [(11, .hole 0)]
theorem tree5358 : Closed state5358 := by
  apply closeTree state5358 [state5350] cert5358
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5350
  · decide
def state5393 := stateFrom [33, 11, 10, 9, 3, 1, 0] 26172457350 6035619432
def cert5393 : SearchTree := .node [(6, .node [(26, .node []), (32, .node [])]), (25, .node []), (26, .node [(32, .node [])]), (32, .node [])]
theorem tree5393 : Closed state5393 := by
  apply closeTree state5393 [] cert5393
  · simp
  · decide
def state5394 := stateFrom [11, 10, 9, 3, 1, 0] 26172457350 4949282376
def cert5394 : SearchTree := .node [(27, .node [(20, .node [(26, .node [])]), (25, .node []), (26, .node [])]), (33, .hole 0)]
theorem tree5394 : Closed state5394 := by
  apply closeTree state5394 [state5393] cert5394
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5393
  · decide
def state5403 := stateFrom [10, 9, 3, 1, 0] 26172457350 4932503112
def cert5403 : SearchTree := .node [(11, .hole 0)]
theorem tree5403 : Closed state5403 := by
  apply closeTree state5403 [state5394] cert5403
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5394
  · decide
def state5424 := stateFrom [9, 3, 1, 0] 25904021766 4898947656
def cert5424 : SearchTree := .node [(4, .node []), (7, .hole 0), (10, .hole 1), (11, .node []), (30, .node [])]
theorem tree5424 : Closed state5424 := by
  apply closeTree state5424 [state5358, state5403] cert5424
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree5358
    · exact tree5403
  · decide
def state5470 := stateFrom [11, 10, 3, 1, 0] 25971131142 4613737608
def cert5470 : SearchTree := .node [(12, .node [(17, .node [(16, .node [])]), (26, .node [(17, .node []), (25, .node [])])]), (29, .node [])]
theorem tree5470 : Closed state5470 := by
  apply closeTree state5470 [] cert5470
  · simp
  · decide
end E34C.Sorted35

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state5493 := stateFrom [10, 3, 1, 0] 25836913158 4596958344
def cert5493 : SearchTree := .node [(4, .node []), (8, .node []), (11, .hole 0), (12, .node []), (24, .node []), (29, .node [])]
theorem tree5493 : Closed state5493 := by
  apply closeTree state5493 [state5470] cert5493
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5470
  · decide
def state5557 := stateFrom [13, 12, 11, 3, 1, 0] 25870468614 4458559752
def cert5557 : SearchTree := .node [(25, .node [(16, .node [(24, .node [])]), (24, .node [])]), (33, .node [(24, .node []), (31, .node []), (32, .node [])])]
theorem tree5557 : Closed state5557 := by
  apply closeTree state5557 [] cert5557
  · simp
  · decide
def state5571 := stateFrom [12, 11, 3, 1, 0] 25870468614 4454357256
def cert5571 : SearchTree := .node [(13, .hole 0), (29, .node [])]
theorem tree5571 : Closed state5571 := by
  apply closeTree state5571 [state5557] cert5571
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5557
  · decide
def state5598 := stateFrom [21, 11, 3, 1, 0] 25803752454 4449159432
def cert5598 : SearchTree := .node []
theorem tree5598 : Closed state5598 := by
  apply closeTree state5598 [] cert5598
  · simp
  · decide
def state5602 := stateFrom [24, 11, 3, 1, 0] 25809675270 4454357256
def cert5602 : SearchTree := .node []
theorem tree5602 : Closed state5602 := by
  apply closeTree state5602 [] cert5602
  · simp
  · decide
def state5618 := stateFrom [28, 11, 3, 1, 0] 25803752454 4714400136
def cert5618 : SearchTree := .node [(29, .node [(17, .node [(8, .node [])])])]
theorem tree5618 : Closed state5618 := by
  apply closeTree state5618 [] cert5618
  · simp
  · decide
def state5619 := stateFrom [29, 11, 3, 1, 0] 25870861830 5251271112
def cert5619 : SearchTree := .node []
theorem tree5619 : Closed state5619 := by
  apply closeTree state5619 [] cert5619
  · simp
  · decide
def state5622 := stateFrom [11, 3, 1, 0] 25803359238 4445964552
def cert5622 : SearchTree := .node [(4, .node []), (5, .node []), (7, .node []), (9, .node []), (12, .hole 0), (13, .node []), (20, .node [(21, .node []), (29, .node [])]), (21, .hole 1), (24, .hole 2), (28, .hole 3), (29, .hole 4)]
theorem tree5622 : Closed state5622 := by
  apply closeTree state5622 [state5571, state5598, state5602, state5618, state5619] cert5622
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree5571
    · exact tree5598
    · exact tree5602
    · exact tree5618
    · exact tree5619
  · decide
def state5690 := stateFrom [13, 12, 3, 1, 0] 25820138502 4374671880
def cert5690 : SearchTree := .node [(14, .node [(33, .node [(8, .node []), (9, .node []), (32, .node [])])])]
theorem tree5690 : Closed state5690 := by
  apply closeTree state5690 [] cert5690
  · simp
  · decide
def state5715 := stateFrom [12, 3, 1, 0] 25786583046 4370469384
def cert5715 : SearchTree := .node [(4, .node []), (5, .node []), (7, .node []), (8, .node []), (10, .node []), (13, .hole 0), (14, .node []), (23, .node []), (27, .node [])]
theorem tree5715 : Closed state5715 := by
  apply closeTree state5715 [state5690] cert5715
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5690
  · decide
def state5794 := stateFrom [33, 15, 14, 13, 3, 1, 0] 25794975750 5410645032
def cert5794 : SearchTree := .node [(9, .node [(22, .node [])]), (10, .node [(32, .node [])]), (21, .node []), (22, .node [(32, .node [])]), (32, .node [])]
theorem tree5794 : Closed state5794 := by
  apply closeTree state5794 [] cert5794
  · simp
  · decide
def state5795 := stateFrom [15, 14, 13, 3, 1, 0] 25794975750 4335920136
def cert5795 : SearchTree := .node [(23, .node [(21, .node []), (22, .node [])]), (33, .hole 0)]
theorem tree5795 : Closed state5795 := by
  apply closeTree state5795 [state5794] cert5795
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5794
  · decide
def state5804 := stateFrom [14, 13, 3, 1, 0] 25794975750 4334838792
def cert5804 : SearchTree := .node [(15, .hole 0)]
theorem tree5804 : Closed state5804 := by
  apply closeTree state5804 [state5795] cert5804
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5795
  · decide
def state5822 := stateFrom [13, 3, 1, 0] 25778196486 4332725256
def cert5822 : SearchTree := .node [(4, .node [(15, .node [(23, .node [])])]), (5, .node []), (8, .node []), (11, .node []), (14, .hole 0), (15, .node []), (27, .node [])]
theorem tree5822 : Closed state5822 := by
  apply closeTree state5822 [state5804] cert5822
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5804
  · decide
def state5890 := stateFrom [15, 14, 3, 1, 0] 25782398982 4314941448
def cert5890 : SearchTree := .node [(16, .node [(22, .node [(10, .node []), (21, .node [])]), (33, .node [(11, .node [])])])]
theorem tree5890 : Closed state5890 := by
  apply closeTree state5890 [] cert5890
  · simp
  · decide
def state5904 := stateFrom [14, 3, 1, 0] 25774006278 4313860104
def cert5904 : SearchTree := .node [(4, .node [(16, .node [])]), (5, .node []), (12, .node []), (15, .hole 0), (16, .node []), (26, .node [])]
theorem tree5904 : Closed state5904 := by
  apply closeTree state5904 [state5890] cert5904
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5890
  · decide
def state5974 := stateFrom [33, 17, 16, 15, 3, 1, 0] 25776119814 5379166248
def cert5974 : SearchTree := .node [(11, .node []), (12, .node [(32, .node [])]), (20, .node []), (32, .node [])]
theorem tree5974 : Closed state5974 := by
  apply closeTree state5974 [] cert5974
  · simp
  · decide
def state5975 := stateFrom [17, 16, 15, 3, 1, 0] 25776119814 4305424392
def cert5975 : SearchTree := .node [(21, .node [(7, .node []), (8, .node [(20, .node [])]), (20, .node [])]), (33, .hole 0)]
theorem tree5975 : Closed state5975 := by
  apply closeTree state5975 [state5974] cert5975
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5974
  · decide
def state5979 := stateFrom [16, 15, 3, 1, 0] 25776119814 4305031176
def cert5979 : SearchTree := .node [(17, .hole 0)]
theorem tree5979 : Closed state5979 := by
  apply closeTree state5979 [state5975] cert5979
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5975
  · decide
def state5994 := stateFrom [15, 3, 1, 0] 25771917318 4304441352
def cert5994 : SearchTree := .node [(4, .node []), (5, .node []), (9, .node []), (13, .node []), (16, .hole 0), (17, .node []), (24, .node []), (31, .node [])]
theorem tree5994 : Closed state5994 := by
  apply closeTree state5994 [state5979] cert5994
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5979
  · decide
def state6053 := stateFrom [31, 16, 3, 1, 0] 26039320710 7520985144
def cert6053 : SearchTree := .node []
theorem tree6053 : Closed state6053 := by
  apply closeTree state6053 [] cert6053
  · simp
  · decide
def state6054 := stateFrom [16, 3, 1, 0] 25770885126 4299759624
def cert6054 : SearchTree := .node [(4, .node []), (5, .node []), (14, .node []), (17, .node [(18, .node [])]), (18, .node []), (23, .node []), (27, .node []), (31, .hole 0)]
theorem tree6054 : Closed state6054 := by
  apply closeTree state6054 [state6053] cert6054
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6053
  · decide
def state6176 := stateFrom [11, 19, 3, 1, 0] 25904414982 4345891848
def cert6176 : SearchTree := .node [(12, .node []), (20, .node [(8, .node []), (26, .node [(25, .node [])])])]
theorem tree6176 : Closed state6176 := by
  apply closeTree state6176 [] cert6176
  · simp
  · decide
def state6226 := stateFrom [31, 21, 20, 19, 3, 1, 0] 27917680662 5699656872
def cert6226 : SearchTree := .node [(13, .node []), (14, .node []), (29, .node []), (30, .node [])]
theorem tree6226 : Closed state6226 := by
  apply closeTree state6226 [] cert6226
  · simp
  · decide
end E34C.Sorted35
