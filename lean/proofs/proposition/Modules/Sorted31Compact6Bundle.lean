import Sorted31Compact4Bundle

namespace E34C.Sorted31
set_option maxRecDepth 10000
def state4158 := stateFrom [9, 1, 0] 1082130690 4194816
def cert4158 : SearchTree := .node [(11, .node [(19, .node [])]), (12, .node [(10, .node []), (13, .node [])]), (13, .node [(21, .node []), (28, .node [])]), (14, .hole 0), (15, .hole 1), (18, .hole 2), (19, .hole 3), (20, .hole 4), (21, .hole 5), (22, .hole 6), (24, .hole 7), (25, .hole 8), (26, .hole 9), (27, .hole 10), (28, .hole 11), (29, .hole 12)]
theorem tree4158 : Closed state4158 := by
  apply closeTree state4158 [state3918, state3937, state3964, state3976, state3997, state4024, state4044, state4066, state4083, state4102, state4124, state4136, state4157] cert4158
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3918
    · exact tree3937
    · exact tree3964
    · exact tree3976
    · exact tree3997
    · exact tree4024
    · exact tree4044
    · exact tree4066
    · exact tree4083
    · exact tree4102
    · exact tree4124
    · exact tree4136
    · exact tree4157
  · decide
def state4229 := stateFrom [15, 10, 1, 0] 1078084098 69305376
def cert4229 : SearchTree := .node [(19, .node []), (24, .node []), (28, .node [])]
theorem tree4229 : Closed state4229 := by
  apply closeTree state4229 [] cert4229
  · simp
  · decide
def state4273 := stateFrom [25, 17, 10, 1, 0] 1086423810 52577472
def cert4273 : SearchTree := .node [(26, .node [(15, .node [(7, .node [])])])]
theorem tree4273 : Closed state4273 := by
  apply closeTree state4273 [] cert4273
  · simp
  · decide
def state4278 := stateFrom [17, 10, 1, 0] 1078034946 19022976
def cert4278 : SearchTree := .node [(8, .node []), (18, .node [(26, .node [(15, .node [(7, .node [])])])]), (25, .hole 0), (26, .node [])]
theorem tree4278 : Closed state4278 := by
  apply closeTree state4278 [state4273] cert4278
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4273
  · decide
def state4294 := stateFrom [18, 10, 1, 0] 1078084098 10757376
def cert4294 : SearchTree := .node [(19, .node []), (24, .node []), (27, .node [])]
theorem tree4294 : Closed state4294 := by
  apply closeTree state4294 [] cert4294
  · simp
  · decide
def state4321 := stateFrom [20, 10, 1, 0] 1078465026 3148800
def cert4321 : SearchTree := .node [(11, .node []), (29, .node [])]
theorem tree4321 : Closed state4321 := by
  apply closeTree state4321 [] cert4321
  · simp
  · decide
def state4367 := stateFrom [23, 10, 1, 0] 1077936642 10757376
def cert4367 : SearchTree := .node [(3, .node []), (6, .node []), (11, .node []), (14, .node [(19, .node [(4, .node [])])]), (19, .node []), (24, .node [])]
theorem tree4367 : Closed state4367 := by
  apply closeTree state4367 [] cert4367
  · simp
  · decide
def state4386 := stateFrom [24, 10, 1, 0] 1086325506 19022976
def cert4386 : SearchTree := .node [(16, .node []), (18, .node []), (25, .node [])]
theorem tree4386 : Closed state4386 := by
  apply closeTree state4386 [] cert4386
  · simp
  · decide
def state4420 := stateFrom [17, 25, 10, 1, 0] 1103102850 35898432
def cert4420 : SearchTree := .node [(18, .node [(7, .node [(6, .node []), (15, .node [])]), (22, .node [(15, .node [])]), (30, .node [(29, .node [])])])]
theorem tree4420 : Closed state4420 := by
  apply closeTree state4420 [] cert4420
  · simp
  · decide
def state4425 := stateFrom [25, 10, 1, 0] 1094713986 35750976
def cert4425 : SearchTree := .node [(3, .node []), (17, .hole 0), (18, .node [])]
theorem tree4425 : Closed state4425 := by
  apply closeTree state4425 [state4420] cert4425
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4420
  · decide
def state4445 := stateFrom [26, 10, 1, 0] 1111491138 69305376
def cert4445 : SearchTree := .node [(4, .node []), (17, .node [])]
theorem tree4445 : Closed state4445 := by
  apply closeTree state4445 [] cert4445
  · simp
  · decide
def state4462 := stateFrom [27, 10, 1, 0] 1145045538 136463376
def cert4462 : SearchTree := .node [(11, .node []), (18, .node []), (19, .node []), (28, .node [])]
theorem tree4462 : Closed state4462 := by
  apply closeTree state4462 [] cert4462
  · simp
  · decide
def state4480 := stateFrom [28, 10, 1, 0] 1212154386 270803976
def cert4480 : SearchTree := .node [(6, .node []), (19, .node [])]
theorem tree4480 : Closed state4480 := by
  apply closeTree state4480 [] cert4480
  · simp
  · decide
def state4495 := stateFrom [29, 10, 1, 0] 1346372106 539497476
def cert4495 : SearchTree := .node [(7, .node [])]
theorem tree4495 : Closed state4495 := by
  apply closeTree state4495 [] cert4495
  · simp
  · decide
def state4496 := stateFrom [10, 1, 0] 1077936642 2098176
def cert4496 : SearchTree := .node [(12, .node [(13, .node [])]), (13, .node [(4, .node []), (11, .node [])]), (14, .node [(15, .node [])]), (15, .hole 0), (17, .hole 1), (18, .hole 2), (20, .hole 3), (23, .hole 4), (24, .hole 5), (25, .hole 6), (26, .hole 7), (27, .hole 8), (28, .hole 9), (29, .hole 10)]
theorem tree4496 : Closed state4496 := by
  apply closeTree state4496 [state4229, state4278, state4294, state4321, state4367, state4386, state4425, state4445, state4462, state4480, state4495] cert4496
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree4229
    · exact tree4278
    · exact tree4294
    · exact tree4321
    · exact tree4367
    · exact tree4386
    · exact tree4425
    · exact tree4445
    · exact tree4462
    · exact tree4480
    · exact tree4495
  · decide
def state4540 := stateFrom [15, 11, 1, 0] 1075987458 135366672
def cert4540 : SearchTree := .node [(25, .node []), (28, .node []), (29, .node [])]
theorem tree4540 : Closed state4540 := by
  apply closeTree state4540 [] cert4540
  · simp
  · decide
def state4562 := stateFrom [17, 11, 1, 0] 1075938306 34752576
def cert4562 : SearchTree := .node [(12, .node []), (18, .node []), (26, .node []), (27, .node [])]
theorem tree4562 : Closed state4562 := by
  apply closeTree state4562 [] cert4562
  · simp
  · decide
def state4593 := stateFrom [19, 11, 1, 0] 1076110338 9967872
def cert4593 : SearchTree := .node [(20, .node []), (29, .node [])]
theorem tree4593 : Closed state4593 := by
  apply closeTree state4593 [] cert4593
  · simp
  · decide
def state4611 := stateFrom [20, 11, 1, 0] 1076368386 5245440
def cert4611 : SearchTree := .node [(23, .node [])]
theorem tree4611 : Closed state4611 := by
  apply closeTree state4611 [] cert4611
  · simp
  · decide
def state4681 := stateFrom [26, 22, 11, 1, 0] 1210156050 105908832
def cert4681 : SearchTree := .node []
theorem tree4681 : Closed state4681 := by
  apply closeTree state4681 [] cert4681
  · simp
  · decide
def state4684 := stateFrom [22, 11, 1, 0] 1075840002 5245440
def cert4684 : SearchTree := .node [(3, .node []), (7, .node []), (12, .node [(17, .node [])]), (16, .node [(17, .node [])]), (17, .node []), (23, .node []), (26, .hole 0)]
theorem tree4684 : Closed state4684 := by
  apply closeTree state4684 [state4681] cert4684
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4681
  · decide
def state4710 := stateFrom [23, 11, 1, 0] 1080034818 9967872
def cert4710 : SearchTree := .node [(13, .node []), (20, .node []), (24, .node [])]
theorem tree4710 : Closed state4710 := by
  apply closeTree state4710 [] cert4710
  · simp
  · decide
def state4727 := stateFrom [24, 11, 1, 0] 1084228866 18098304
def cert4727 : SearchTree := .node [(3, .node [])]
theorem tree4727 : Closed state4727 := by
  apply closeTree state4727 [] cert4727
  · simp
  · decide
def state4752 := stateFrom [25, 11, 1, 0] 1092617346 34752576
def cert4752 : SearchTree := .node [(4, .node []), (18, .node []), (26, .node [])]
theorem tree4752 : Closed state4752 := by
  apply closeTree state4752 [] cert4752
  · simp
  · decide
def state4778 := stateFrom [26, 11, 1, 0] 1109394498 68257824
def cert4778 : SearchTree := .node [(5, .node []), (17, .node [])]
theorem tree4778 : Closed state4778 := by
  apply closeTree state4778 [] cert4778
  · simp
  · decide
def state4794 := stateFrom [27, 11, 1, 0] 1142948898 135366672
def cert4794 : SearchTree := .node [(17, .node [])]
theorem tree4794 : Closed state4794 := by
  apply closeTree state4794 [] cert4794
  · simp
  · decide
def state4824 := stateFrom [28, 11, 1, 0] 1210057746 269633544
def cert4824 : SearchTree := .node [(7, .node []), (12, .node []), (15, .node [])]
theorem tree4824 : Closed state4824 := by
  apply closeTree state4824 [] cert4824
  · simp
  · decide
def state4845 := stateFrom [29, 11, 1, 0] 1344275466 538191876
def cert4845 : SearchTree := .node [(8, .node []), (12, .node []), (20, .node [])]
theorem tree4845 : Closed state4845 := by
  apply closeTree state4845 [] cert4845
  · simp
  · decide
end E34C.Sorted31

namespace E34C.Sorted31
set_option maxRecDepth 10000
def state4846 := stateFrom [11, 1, 0] 1075840002 1050624
def cert4846 : SearchTree := .node [(13, .node [(23, .node [])]), (14, .node [(12, .node []), (24, .node [])]), (15, .hole 0), (17, .hole 1), (18, .node [(8, .node []), (28, .node [])]), (19, .hole 2), (20, .hole 3), (22, .hole 4), (23, .hole 5), (24, .hole 6), (25, .hole 7), (26, .hole 8), (27, .hole 9), (28, .hole 10), (29, .hole 11)]
theorem tree4846 : Closed state4846 := by
  apply closeTree state4846 [state4540, state4562, state4593, state4611, state4684, state4710, state4727, state4752, state4778, state4794, state4824, state4845] cert4846
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree4540
    · exact tree4562
    · exact tree4593
    · exact tree4611
    · exact tree4684
    · exact tree4710
    · exact tree4727
    · exact tree4752
    · exact tree4778
    · exact tree4794
    · exact tree4824
    · exact tree4845
  · decide
def state4894 := stateFrom [17, 12, 1, 0] 1074890754 67784736
def cert4894 : SearchTree := .node [(27, .node [(28, .node [(10, .node [(9, .node [])])])]), (28, .node [])]
theorem tree4894 : Closed state4894 := by
  apply closeTree state4894 [] cert4894
  · simp
  · decide
def state4913 := stateFrom [18, 12, 1, 0] 1074939906 34353216
def cert4913 : SearchTree := .node [(19, .node []), (29, .node [])]
theorem tree4913 : Closed state4913 := by
  apply closeTree state4913 [] cert4913
  · simp
  · decide
def state4971 := stateFrom [21, 12, 1, 0] 1074792450 6821376
def cert4971 : SearchTree := .node [(10, .node [(23, .node [])]), (13, .node []), (23, .node []), (27, .node [])]
theorem tree4971 : Closed state4971 := by
  apply closeTree state4971 [] cert4971
  · simp
  · decide
def state5011 := stateFrom [24, 12, 1, 0] 1083181314 17305728
def cert5011 : SearchTree := .node [(3, .node [(13, .node [])]), (4, .node []), (13, .node []), (16, .node [])]
theorem tree5011 : Closed state5011 := by
  apply closeTree state5011 [] cert5011
  · simp
  · decide
def state5029 := stateFrom [25, 12, 1, 0] 1091569794 34353216
def cert5029 : SearchTree := .node [(5, .node [])]
theorem tree5029 : Closed state5029 := by
  apply closeTree state5029 [] cert5029
  · simp
  · decide
def state5046 := stateFrom [26, 12, 1, 0] 1108346946 67784736
def cert5046 : SearchTree := .node [(19, .node []), (27, .node [])]
theorem tree5046 : Closed state5046 := by
  apply closeTree state5046 [] cert5046
  · simp
  · decide
def state5075 := stateFrom [27, 12, 1, 0] 1141901346 134844432
def cert5075 : SearchTree := .node [(7, .node [(17, .node [(5, .node [(15, .node [])]), (10, .node [])])]), (17, .node [])]
theorem tree5075 : Closed state5075 := by
  apply closeTree state5075 [] cert5075
  · simp
  · decide
def state5091 := stateFrom [28, 12, 1, 0] 1209010194 269062152
def cert5091 : SearchTree := .node [(8, .node [])]
theorem tree5091 : Closed state5091 := by
  apply closeTree state5091 [] cert5091
  · simp
  · decide
def state5106 := stateFrom [29, 12, 1, 0] 1343227914 537546756
def cert5106 : SearchTree := .node [(9, .node [])]
theorem tree5106 : Closed state5106 := by
  apply closeTree state5106 [] cert5106
  · simp
  · decide
def state5107 := stateFrom [12, 1, 0] 1074792450 528384
def cert5107 : SearchTree := .node [(14, .node [(3, .node []), (25, .node [])]), (15, .node [(13, .node []), (26, .node []), (29, .node [])]), (17, .hole 0), (18, .hole 1), (19, .node []), (21, .hole 2), (24, .hole 3), (25, .hole 4), (26, .hole 5), (27, .hole 6), (28, .hole 7), (29, .hole 8)]
theorem tree5107 : Closed state5107 := by
  apply closeTree state5107 [state4894, state4913, state4971, state5011, state5029, state5046, state5075, state5091, state5106] cert5107
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree4894
    · exact tree4913
    · exact tree4971
    · exact tree5011
    · exact tree5029
    · exact tree5046
    · exact tree5075
    · exact tree5091
    · exact tree5106
  · decide
def state5193 := stateFrom [20, 13, 1, 0] 1074270210 18098304
def cert5193 : SearchTree := .node [(5, .node []), (8, .node [(14, .node [])]), (14, .node []), (21, .node []), (25, .node []), (28, .node [])]
theorem tree5193 : Closed state5193 := by
  apply closeTree state5193 [] cert5193
  · simp
  · decide
def state5224 := stateFrom [21, 13, 1, 0] 1075320834 10757376
def cert5224 : SearchTree := .node [(9, .node []), (10, .node []), (14, .node [])]
theorem tree5224 : Closed state5224 := by
  apply closeTree state5224 [] cert5224
  · simp
  · decide
def state5250 := stateFrom [3, 22, 13, 1, 0] 1076368386 809771532
def cert5250 : SearchTree := .node [(23, .node [(19, .node [(8, .node []), (9, .node []), (29, .node [])]), (30, .node [(9, .node []), (29, .node [])])])]
theorem tree5250 : Closed state5250 := by
  apply closeTree state5250 [] cert5250
  · simp
  · decide
def state5274 := stateFrom [22, 13, 1, 0] 1076368386 4465152
def cert5274 : SearchTree := .node [(3, .hole 0), (23, .node [(24, .node [])]), (24, .node [])]
theorem tree5274 : Closed state5274 := by
  apply closeTree state5274 [state5250] cert5274
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5250
  · decide
def state5311 := stateFrom [23, 13, 1, 0] 1078465026 10757376
def cert5311 : SearchTree := .node [(4, .node [(24, .node [])]), (11, .node []), (14, .node []), (24, .node [])]
theorem tree5311 : Closed state5311 := by
  apply closeTree state5311 [] cert5311
  · simp
  · decide
def state5329 := stateFrom [24, 13, 1, 0] 1082659074 18098304
def cert5329 : SearchTree := .node [(5, .node []), (25, .node [])]
theorem tree5329 : Closed state5329 := by
  apply closeTree state5329 [] cert5329
  · simp
  · decide
def state5349 := stateFrom [26, 13, 1, 0] 1107824706 67379232
def cert5349 : SearchTree := .node [(14, .node []), (27, .node [])]
theorem tree5349 : Closed state5349 := by
  apply closeTree state5349 [] cert5349
  · simp
  · decide
def state5365 := stateFrom [27, 13, 1, 0] 1141379106 134635536
def cert5365 : SearchTree := .node [(8, .node [])]
theorem tree5365 : Closed state5365 := by
  apply closeTree state5365 [] cert5365
  · simp
  · decide
def state5378 := stateFrom [28, 13, 1, 0] 1208487954 268804104
def cert5378 : SearchTree := .node [(9, .node []), (24, .node [])]
theorem tree5378 : Closed state5378 := by
  apply closeTree state5378 [] cert5378
  · simp
  · decide
def state5397 := stateFrom [29, 13, 1, 0] 1342705674 537239556
def cert5397 : SearchTree := .node [(10, .node []), (17, .node [])]
theorem tree5397 : Closed state5397 := by
  apply closeTree state5397 [] cert5397
  · simp
  · decide
def state5398 := stateFrom [13, 1, 0] 1074270210 270336
def cert5398 : SearchTree := .node [(15, .node [(16, .node []), (27, .node [])]), (17, .node [(14, .node []), (29, .node [])]), (18, .node [(6, .node [])]), (20, .hole 0), (21, .hole 1), (22, .hole 2), (23, .hole 3), (24, .hole 4), (26, .hole 5), (27, .hole 6), (28, .hole 7), (29, .hole 8)]
theorem tree5398 : Closed state5398 := by
  apply closeTree state5398 [state5193, state5224, state5274, state5311, state5329, state5349, state5365, state5378, state5397] cert5398
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree5193
    · exact tree5224
    · exact tree5274
    · exact tree5311
    · exact tree5329
    · exact tree5349
    · exact tree5365
    · exact tree5378
    · exact tree5397
  · decide
def state5454 := stateFrom [19, 14, 1, 0] 1074012162 67784736
def cert5454 : SearchTree := .node [(6, .node []), (8, .node []), (15, .node []), (16, .node [(17, .node [])]), (17, .node []), (20, .node []), (27, .node [])]
theorem tree5454 : Closed state5454 := by
  apply closeTree state5454 [] cert5454
  · simp
  · decide
def state5507 := stateFrom [22, 14, 1, 0] 1076110338 12731136
def cert5507 : SearchTree := .node [(4, .node [])]
theorem tree5507 : Closed state5507 := by
  apply closeTree state5507 [] cert5507
  · simp
  · decide
def state5527 := stateFrom [24, 14, 1, 0] 1082401026 19022976
def cert5527 : SearchTree := .node [(6, .node []), (15, .node [])]
theorem tree5527 : Closed state5527 := by
  apply closeTree state5527 [] cert5527
  · simp
  · decide
def state5542 := stateFrom [25, 14, 1, 0] 1090789506 34752576
def cert5542 : SearchTree := .node [(26, .node [])]
theorem tree5542 : Closed state5542 := by
  apply closeTree state5542 [] cert5542
  · simp
  · decide
def state5580 := stateFrom [27, 26, 14, 1, 0] 1107566658 202002480
def cert5580 : SearchTree := .node []
theorem tree5580 : Closed state5580 := by
  apply closeTree state5580 [] cert5580
  · simp
  · decide
end E34C.Sorted31
