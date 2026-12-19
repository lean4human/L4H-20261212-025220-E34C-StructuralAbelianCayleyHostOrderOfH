import Sorted33Compact22Bundle

namespace E34C.Sorted33
set_option maxRecDepth 10000
def state14472 := stateFrom [31, 23, 1, 0] 5372905482 2189427972
def cert14472 : SearchTree := .node [(9, .node []), (20, .node []), (26, .node []), (27, .node [])]
theorem tree14472 : Closed state14472 := by
  apply closeTree state14472 [] cert14472
  · simp
  · decide
def state14473 := stateFrom [23, 1, 0] 4299163650 8389632
def cert14473 : SearchTree := .node [(25, .node [(3, .node []), (8, .node []), (14, .node []), (16, .node []), (26, .node [])]), (26, .hole 0), (27, .hole 1), (28, .hole 2), (29, .hole 3), (30, .hole 4), (31, .hole 5)]
theorem tree14473 : Closed state14473 := by
  apply closeTree state14473 [state14302, state14321, state14379, state14428, state14452, state14472] cert14473
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree14302
    · exact tree14321
    · exact tree14379
    · exact tree14428
    · exact tree14452
    · exact tree14472
  · decide
def state14520 := stateFrom [27, 24, 1, 0] 4370465922 1224737352
def cert14520 : SearchTree := .node [(4, .node []), (17, .node []), (25, .node []), (28, .node []), (31, .node [])]
theorem tree14520 : Closed state14520 := by
  apply closeTree state14520 [] cert14520
  · simp
  · decide
def state14537 := stateFrom [28, 24, 1, 0] 4437574722 822084144
def cert14537 : SearchTree := .node [(18, .node []), (26, .node []), (30, .node [])]
theorem tree14537 : Closed state14537 := by
  apply closeTree state14537 [] cert14537
  · simp
  · decide
def state14572 := stateFrom [26, 30, 24, 1, 0] 6987711510 1325401032
def cert14572 : SearchTree := .node [(28, .node [(4, .node [(6, .node []), (8, .node [])])])]
theorem tree14572 : Closed state14572 := by
  apply closeTree state14572 [] cert14572
  · simp
  · decide
def state14575 := stateFrom [30, 24, 1, 0] 4840227858 1224737352
def cert14575 : SearchTree := .node [(14, .node []), (20, .node [(25, .node [])]), (25, .node []), (26, .hole 0), (28, .node []), (31, .node [])]
theorem tree14575 : Closed state14575 := by
  apply closeTree state14575 [state14572] cert14575
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree14572
  · decide
def state14615 := stateFrom [28, 31, 24, 1, 0] 5913969690 2634023652
def cert14615 : SearchTree := .node []
theorem tree14615 : Closed state14615 := by
  apply closeTree state14615 [] cert14615
  · simp
  · decide
def state14616 := stateFrom [31, 24, 1, 0] 5377098762 2231370372
def cert14616 : SearchTree := .node [(8, .node []), (14, .node []), (21, .node []), (25, .node []), (27, .node [(28, .node [(3, .node [(7, .node [])])])]), (28, .hole 0)]
theorem tree14616 : Closed state14616 := by
  apply closeTree state14616 [state14615] cert14616
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree14615
  · decide
def state14617 := stateFrom [24, 1, 0] 4303356930 16777728
def cert14617 : SearchTree := .node [(26, .node [(3, .node []), (14, .node []), (16, .node []), (27, .node [])]), (27, .hole 0), (28, .hole 1), (30, .hole 2), (31, .hole 3)]
theorem tree14617 : Closed state14617 := by
  apply closeTree state14617 [state14520, state14537, state14575, state14616] cert14617
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree14520
    · exact tree14537
    · exact tree14575
    · exact tree14616
  · decide
def state14659 := stateFrom [28, 25, 1, 0] 4445962818 1375732008
def cert14659 : SearchTree := .node [(4, .node []), (16, .node []), (19, .node []), (26, .node [])]
theorem tree14659 : Closed state14659 := by
  apply closeTree state14659 [] cert14659
  · simp
  · decide
def state14710 := stateFrom [20, 29, 25, 1, 0] 4580180514 572023056
def cert14710 : SearchTree := .node [(30, .node [(9, .node [(14, .node [])]), (23, .node [(14, .node [])])])]
theorem tree14710 : Closed state14710 := by
  apply closeTree state14710 [] cert14710
  · simp
  · decide
def state14717 := stateFrom [29, 25, 1, 0] 4580180514 570425616
def cert14717 : SearchTree := .node [(11, .node [(30, .node [])]), (16, .node []), (20, .hole 0), (26, .node []), (27, .node []), (30, .node [])]
theorem tree14717 : Closed state14717 := by
  apply closeTree state14717 [state14710] cert14717
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree14710
  · decide
def state14749 := stateFrom [30, 25, 1, 0] 4848615954 1375732008
def cert14749 : SearchTree := .node [(6, .node []), (11, .node []), (16, .node []), (21, .node []), (26, .node []), (31, .node [])]
theorem tree14749 : Closed state14749 := by
  apply closeTree state14749 [] cert14749
  · simp
  · decide
def state14773 := stateFrom [7, 31, 25, 1, 0] 5385781770 2382365124
def cert14773 : SearchTree := .node [(22, .node [(3, .node [(12, .node []), (27, .node [])]), (9, .node [(12, .node []), (27, .node [])]), (15, .node [])])]
theorem tree14773 : Closed state14773 := by
  apply closeTree state14773 [] cert14773
  · simp
  · decide
def state14786 := stateFrom [31, 25, 1, 0] 5385486858 2315256132
def cert14786 : SearchTree := .node [(7, .hole 0), (22, .node []), (26, .node []), (28, .node [])]
theorem tree14786 : Closed state14786 := by
  apply closeTree state14786 [state14773] cert14786
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree14773
  · decide
def state14787 := stateFrom [25, 1, 0] 4311745026 33554688
def cert14787 : SearchTree := .node [(27, .node [(3, .node []), (16, .node []), (18, .node []), (28, .node [])]), (28, .hole 0), (29, .hole 1), (30, .hole 2), (31, .hole 3)]
theorem tree14787 : Closed state14787 := by
  apply closeTree state14787 [state14659, state14717, state14749, state14786] cert14787
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree14659
    · exact tree14717
    · exact tree14749
    · exact tree14786
  · decide
def state14841 := stateFrom [31, 26, 1, 0] 5402263818 2483028132
def cert14841 : SearchTree := .node [(23, .node [(27, .node [(3, .node [(7, .node [])])])]), (27, .node [])]
theorem tree14841 : Closed state14841 := by
  apply closeTree state14841 [] cert14841
  · simp
  · decide
def state14842 := stateFrom [26, 1, 0] 4328521986 67108992
def cert14842 : SearchTree := .node [(28, .node [(20, .node []), (22, .node []), (29, .node [])]), (29, .node [(21, .node []), (24, .node []), (27, .node [])]), (31, .hole 0)]
theorem tree14842 : Closed state14842 := by
  apply closeTree state14842 [state14841] cert14842
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree14841
  · decide
def state14914 := stateFrom [23, 30, 27, 1, 0] 4898947218 1220545608
def cert14914 : SearchTree := .node [(31, .node [(7, .node [(3, .node [])]), (25, .node [(17, .node []), (21, .node [])])])]
theorem tree14914 : Closed state14914 := by
  apply closeTree state14914 [] cert14914
  · simp
  · decide
def state14918 := stateFrom [30, 27, 1, 0] 4898947218 1207959624
def cert14918 : SearchTree := .node [(12, .node []), (19, .node []), (20, .node []), (23, .hole 0), (25, .node []), (28, .node []), (31, .node [])]
theorem tree14918 : Closed state14918 := by
  apply closeTree state14918 [state14914] cert14918
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree14914
  · decide
end E34C.Sorted33

namespace E34C.Sorted33
set_option maxRecDepth 10000
def state14943 := stateFrom [27, 1, 0] 4362076290 134217792
def cert14943 : SearchTree := .node [(29, .node [(3, .node []), (22, .node []), (24, .node [])]), (30, .hole 0), (31, .node [(5, .node []), (24, .node []), (28, .node [])])]
theorem tree14943 : Closed state14943 := by
  apply closeTree state14943 [state14918] cert14943
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree14918
  · decide
def state14995 := stateFrom [29, 1, 0] 4563402786 536870928
def cert14995 : SearchTree := .node [(31, .node [(14, .node []), (24, .node []), (26, .node [])])]
theorem tree14995 : Closed state14995 := by
  apply closeTree state14995 [] cert14995
  · simp
  · decide
def state14998 := stateFrom [1, 0] 4294967298 0
def cert14998 : SearchTree := .node [(2, .hole 0), (3, .hole 1), (4, .hole 2), (5, .hole 3), (6, .hole 4), (7, .hole 5), (8, .hole 6), (9, .hole 7), (10, .hole 8), (11, .hole 9), (12, .hole 10), (13, .hole 11), (14, .hole 12), (15, .hole 13), (16, .hole 14), (18, .hole 15), (19, .hole 16), (20, .hole 17), (21, .hole 18), (22, .hole 19), (23, .hole 20), (24, .hole 21), (25, .hole 22), (26, .hole 23), (27, .hole 24), (28, .node [(30, .node [(3, .node []), (24, .node [])])]), (29, .hole 25), (30, .node []), (31, .node [])]
theorem tree14998 : Closed state14998 := by
  apply closeTree state14998 [state2641, state4146, state5036, state5880, state6690, state7518, state8173, state8825, state9423, state9962, state10496, state11046, state11475, state12023, state12430, state13029, state13416, state13696, state14000, state14244, state14473, state14617, state14787, state14842, state14943, state14995] cert14998
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2641
    · exact tree4146
    · exact tree5036
    · exact tree5880
    · exact tree6690
    · exact tree7518
    · exact tree8173
    · exact tree8825
    · exact tree9423
    · exact tree9962
    · exact tree10496
    · exact tree11046
    · exact tree11475
    · exact tree12023
    · exact tree12430
    · exact tree13029
    · exact tree13416
    · exact tree13696
    · exact tree14000
    · exact tree14244
    · exact tree14473
    · exact tree14617
    · exact tree14787
    · exact tree14842
    · exact tree14943
    · exact tree14995
  · decide
def state15060 := stateFrom [18, 5, 1, 3, 0] 3222478860 5100568626
def cert15060 : SearchTree := .node [(21, .node [])]
theorem tree15060 : Closed state15060 := by
  apply closeTree state15060 [] cert15060
  · simp
  · decide
def state15069 := stateFrom [21, 5, 1, 3, 0] 3222478860 5102669874
def cert15069 : SearchTree := .node []
theorem tree15069 : Closed state15069 := by
  apply closeTree state15069 [] cert15069
  · simp
  · decide
def state15075 := stateFrom [27, 5, 1, 3, 0] 3292530828 5251269234
def cert15075 : SearchTree := .node []
theorem tree15075 : Closed state15075 := by
  apply closeTree state15075 [] cert15075
  · simp
  · decide
def state15076 := stateFrom [28, 5, 1, 3, 0] 3363832908 5133828402
def cert15076 : SearchTree := .node []
theorem tree15076 : Closed state15076 := by
  apply closeTree state15076 [] cert15076
  · simp
  · decide
def state15077 := stateFrom [32, 5, 1, 3, 0] 3355443276 5100273714
def cert15077 : SearchTree := .node []
theorem tree15077 : Closed state15077 := by
  apply closeTree state15077 [] cert15077
  · simp
  · decide
def state15078 := stateFrom [5, 1, 3, 0] 3221225484 5100273714
def cert15078 : SearchTree := .node [(7, .node [(32, .node [(27, .node [(19, .node []), (21, .node [])])])]), (8, .node []), (11, .node []), (18, .hole 0), (20, .node []), (21, .hole 1), (27, .hole 2), (28, .hole 3), (32, .hole 4)]
theorem tree15078 : Closed state15078 := by
  apply closeTree state15078 [state15060, state15069, state15075, state15076, state15077] cert15078
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree15060
    · exact tree15069
    · exact tree15075
    · exact tree15076
    · exact tree15077
  · decide
def state15124 := stateFrom [8, 6, 1, 3, 0] 3288334476 4731175266
def cert15124 : SearchTree := .node [(32, .node [(7, .node [(14, .node []), (16, .node [])]), (24, .node [(22, .node [])]), (26, .node [(28, .node [])])])]
theorem tree15124 : Closed state15124 := by
  apply closeTree state15124 [] cert15124
  · simp
  · decide
def state15166 := stateFrom [6, 1, 3, 0] 3221225484 4697620578
def cert15166 : SearchTree := .node [(4, .node []), (8, .hole 0), (9, .node []), (10, .node []), (16, .node []), (19, .node []), (20, .node []), (32, .node [])]
theorem tree15166 : Closed state15166 := by
  apply closeTree state15166 [state15124] cert15166
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree15124
  · decide
def state15235 := stateFrom [8, 1, 3, 0] 3489660972 4395630978
def cert15235 : SearchTree := .node [(10, .node []), (11, .node []), (13, .node []), (21, .node []), (29, .node []), (32, .node [])]
theorem tree15235 : Closed state15235 := by
  apply closeTree state15235 [] cert15235
  · simp
  · decide
def state15286 := stateFrom [9, 1, 3, 0] 3355443276 4345299714
def cert15286 : SearchTree := .node [(4, .node [(7, .node [(27, .node [])])]), (7, .node []), (12, .node []), (28, .node []), (32, .node [])]
theorem tree15286 : Closed state15286 := by
  apply closeTree state15286 [] cert15286
  · simp
  · decide
def state15334 := stateFrom [11, 1, 3, 0] 3254780172 4307553282
def cert15334 : SearchTree := .node [(9, .node []), (16, .node [])]
theorem tree15334 : Closed state15334 := by
  apply closeTree state15334 [] cert15334
  · simp
  · decide
def state15366 := stateFrom [12, 1, 3, 0] 3238003212 4301264898
def cert15366 : SearchTree := .node [(10, .node []), (14, .node []), (25, .node [])]
theorem tree15366 : Closed state15366 := by
  apply closeTree state15366 [] cert15366
  · simp
  · decide
def state15402 := stateFrom [13, 1, 3, 0] 3229615116 4298125314
def cert15402 : SearchTree := .node [(7, .node []), (11, .node []), (16, .node []), (24, .node [])]
theorem tree15402 : Closed state15402 := by
  apply closeTree state15402 [] cert15402
  · simp
  · decide
def state15434 := stateFrom [14, 1, 3, 0] 3225421836 4296564738
def cert15434 : SearchTree := .node [(4, .node []), (12, .node []), (16, .node []), (23, .node []), (24, .node []), (32, .node [])]
theorem tree15434 : Closed state15434 := by
  apply closeTree state15434 [] cert15434
  · simp
  · decide
def state15456 := stateFrom [15, 1, 3, 0] 3223326732 4295802882
def cert15456 : SearchTree := .node [(13, .node []), (18, .node []), (32, .node [])]
theorem tree15456 : Closed state15456 := by
  apply closeTree state15456 [] cert15456
  · simp
  · decide
def state15477 := stateFrom [16, 1, 3, 0] 3222282252 4295458818
def cert15477 : SearchTree := .node [(14, .node []), (21, .node [])]
theorem tree15477 : Closed state15477 := by
  apply closeTree state15477 [] cert15477
  · simp
  · decide
def state15536 := stateFrom [32, 17, 1, 3, 0] 3222061068 4832034834
def cert15536 : SearchTree := .node []
theorem tree15536 : Closed state15536 := by
  apply closeTree state15536 [] cert15536
  · simp
  · decide
def state15537 := stateFrom [17, 1, 3, 0] 3221766156 4295163906
def cert15537 : SearchTree := .node [(4, .node []), (9, .node []), (15, .node [(20, .node [(28, .node [(9, .node [])])])]), (20, .node []), (28, .node []), (32, .hole 0)]
theorem tree15537 : Closed state15537 := by
  apply closeTree state15537 [state15536] cert15537
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree15536
  · decide
def state15563 := stateFrom [19, 1, 3, 0] 3221422092 4295802882
def cert15563 : SearchTree := .node [(21, .node []), (22, .node []), (32, .node [])]
theorem tree15563 : Closed state15563 := by
  apply closeTree state15563 [] cert15563
  · simp
  · decide
def state15603 := stateFrom [20, 1, 3, 0] 3221422092 4296564738
def cert15603 : SearchTree := .node [(4, .node []), (18, .node []), (22, .node []), (23, .node []), (32, .node [])]
theorem tree15603 : Closed state15603 := by
  apply closeTree state15603 [] cert15603
  · simp
  · decide
def state15642 := stateFrom [21, 1, 3, 0] 3221520396 4298125314
def cert15642 : SearchTree := .node [(4, .node []), (11, .node []), (16, .node []), (19, .node []), (24, .node []), (26, .node []), (32, .node [])]
theorem tree15642 : Closed state15642 := by
  apply closeTree state15642 [] cert15642
  · simp
  · decide
def state15673 := stateFrom [22, 1, 3, 0] 3221766156 4301264898
def cert15673 : SearchTree := .node [(4, .node []), (8, .node []), (20, .node []), (28, .node [])]
theorem tree15673 : Closed state15673 := by
  apply closeTree state15673 [] cert15673
  · simp
  · decide
end E34C.Sorted33
