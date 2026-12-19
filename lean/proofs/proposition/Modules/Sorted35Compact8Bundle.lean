import Sorted35Compact6Bundle

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state4001 := stateFrom [34, 20, 3, 28, 2, 1, 0] 17348035842 15908586204
def cert4001 : SearchTree := .node [(7, .node [(16, .node [])]), (16, .node []), (24, .node [])]
theorem tree4001 : Closed state4001 := by
  apply closeTree state4001 [] cert4001
  · simp
  · decide
def state4002 := stateFrom [20, 3, 28, 2, 1, 0] 17348035842 13222118028
def cert4002 : SearchTree := .node [(8, .node [(7, .node [(16, .node [])]), (16, .node []), (33, .node [])]), (17, .hole 0), (25, .node [(7, .node [])]), (34, .hole 1)]
theorem tree4002 : Closed state4002 := by
  apply closeTree state4002 [state3976, state4001] cert4002
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree3976
    · exact tree4001
  · decide
def state4007 := stateFrom [3, 28, 2, 1, 0] 17347642626 13220446860
def cert4007 : SearchTree := .node [(20, .hole 0)]
theorem tree4007 : Closed state4007 := by
  apply closeTree state4007 [state4002] cert4007
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4002
  · decide
def state4065 := stateFrom [34, 29, 10, 28, 2, 1, 0] 17315070210 14881394412
def cert4065 : SearchTree := .node [(7, .node []), (15, .node []), (33, .node [])]
theorem tree4065 : Closed state4065 := by
  apply closeTree state4065 [] cert4065
  · simp
  · decide
def state4066 := stateFrom [29, 10, 28, 2, 1, 0] 17315070210 9495905988
def cert4066 : SearchTree := .node [(8, .node [(7, .node []), (24, .node []), (25, .node [])]), (16, .node [(15, .node []), (32, .node []), (33, .node [])]), (34, .hole 0)]
theorem tree4066 : Closed state4066 := by
  apply closeTree state4066 [state4065] cert4066
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4065
  · decide
def state4069 := stateFrom [10, 28, 2, 1, 0] 17314480386 8959035012
def cert4069 : SearchTree := .node [(29, .hole 0)]
theorem tree4069 : Closed state4069 := by
  apply closeTree state4069 [state4066] cert4069
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4066
  · decide
def state4101 := stateFrom [16, 28, 2, 1, 0] 17324593410 8927150724
def cert4101 : SearchTree := .node []
theorem tree4101 : Closed state4101 := by
  apply closeTree state4101 [] cert4101
  · simp
  · decide
def state4106 := stateFrom [17, 28, 2, 1, 0] 17331947778 8926462596
def cert4106 : SearchTree := .node []
theorem tree4106 : Closed state4106 := by
  apply closeTree state4106 [] cert4106
  · simp
  · decide
def state4119 := stateFrom [18, 28, 2, 1, 0] 17348232450 8925872772
def cert4119 : SearchTree := .node [(29, .node [])]
theorem tree4119 : Closed state4119 := by
  apply closeTree state4119 [] cert4119
  · simp
  · decide
def state4125 := stateFrom [20, 28, 2, 1, 0] 17314480386 8927150724
def cert4125 : SearchTree := .node []
theorem tree4125 : Closed state4125 := by
  apply closeTree state4125 [] cert4125
  · simp
  · decide
def state4128 := stateFrom [22, 28, 2, 1, 0] 17852039490 8931795588
def cert4128 : SearchTree := .node []
theorem tree4128 : Closed state4128 := by
  apply closeTree state4128 [] cert4128
  · simp
  · decide
def state4130 := stateFrom [23, 28, 2, 1, 0] 18389942562 8938074756
def cert4130 : SearchTree := .node []
theorem tree4130 : Closed state4130 := by
  apply closeTree state4130 [] cert4130
  · simp
  · decide
def state4132 := stateFrom [24, 28, 2, 1, 0] 19465773330 8950651524
def cert4132 : SearchTree := .node []
theorem tree4132 : Closed state4132 := by
  apply closeTree state4132 [] cert4132
  · simp
  · decide
def state4135 := stateFrom [25, 28, 2, 1, 0] 21617447178 8975814276
def cert4135 : SearchTree := .node []
theorem tree4135 : Closed state4135 := by
  apply closeTree state4135 [] cert4135
  · simp
  · decide
def state4163 := stateFrom [29, 28, 2, 1, 0] 17314087170 9462350532
def cert4163 : SearchTree := .node [(33, .node [(4, .node [(12, .node [])]), (8, .node [(12, .node []), (13, .node []), (16, .node [])])])]
theorem tree4163 : Closed state4163 := by
  apply closeTree state4163 [] cert4163
  · simp
  · decide
def state4164 := stateFrom [31, 28, 2, 1, 0] 22145925450 12146705076
def cert4164 : SearchTree := .node []
theorem tree4164 : Closed state4164 := by
  apply closeTree state4164 [] cert4164
  · simp
  · decide
def state4165 := stateFrom [33, 28, 2, 1, 0] 20535312690 13220446860
def cert4165 : SearchTree := .node []
theorem tree4165 : Closed state4165 := by
  apply closeTree state4165 [] cert4165
  · simp
  · decide
def state4166 := stateFrom [28, 2, 1, 0] 17314087170 8925479556
def cert4166 : SearchTree := .node [(3, .hole 0), (5, .node []), (6, .node []), (7, .node []), (10, .hole 1), (12, .node [(29, .node [(8, .node [])])]), (13, .node []), (15, .node []), (16, .hole 2), (17, .hole 3), (18, .hole 4), (20, .hole 5), (22, .hole 6), (23, .hole 7), (24, .hole 8), (25, .hole 9), (29, .hole 10), (31, .hole 11), (33, .hole 12)]
theorem tree4166 : Closed state4166 := by
  apply closeTree state4166 [state4007, state4069, state4101, state4106, state4119, state4125, state4128, state4130, state4132, state4135, state4163, state4164, state4165] cert4166
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree4007
    · exact tree4069
    · exact tree4101
    · exact tree4106
    · exact tree4119
    · exact tree4125
    · exact tree4128
    · exact tree4130
    · exact tree4132
    · exact tree4135
    · exact tree4163
    · exact tree4164
    · exact tree4165
  · decide
def state4210 := stateFrom [3, 29, 2, 1, 0] 17515414146 13555990860
def cert4210 : SearchTree := .node [(12, .node [(17, .node [])]), (20, .node [(17, .node []), (26, .node [(25, .node [])]), (34, .node [(16, .node [])])])]
theorem tree4210 : Closed state4210 := by
  apply closeTree state4210 [] cert4210
  · simp
  · decide
def state4267 := stateFrom [20, 30, 9, 29, 2, 1, 0] 17451499650 10453192548
def cert4267 : SearchTree := .node [(6, .node []), (13, .node []), (27, .node [])]
theorem tree4267 : Closed state4267 := by
  apply closeTree state4267 [] cert4267
  · simp
  · decide
def state4281 := stateFrom [34, 30, 9, 29, 2, 1, 0] 17451499650 16877881212
def cert4281 : SearchTree := .node [(6, .node []), (13, .node []), (27, .node [])]
theorem tree4281 : Closed state4281 := by
  apply closeTree state4281 [] cert4281
  · simp
  · decide
def state4282 := stateFrom [30, 9, 29, 2, 1, 0] 17451499650 10401874788
def cert4282 : SearchTree := .node [(7, .node [(6, .node []), (27, .node [])]), (13, .node [(6, .node []), (27, .node [])]), (20, .hole 0), (34, .hole 1)]
theorem tree4282 : Closed state4282 := by
  apply closeTree state4282 [state4267, state4281] cert4282
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree4267
    · exact tree4281
  · decide
def state4284 := stateFrom [9, 29, 2, 1, 0] 17449386114 9328132932
def cert4284 : SearchTree := .node [(30, .hole 0)]
theorem tree4284 : Closed state4284 := by
  apply closeTree state4284 [state4282] cert4284
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4282
  · decide
def state4312 := stateFrom [11, 29, 2, 1, 0] 17515807362 9311358276
def cert4312 : SearchTree := .node [(20, .node [(17, .node [(16, .node [])]), (26, .node [(25, .node [])]), (34, .node [(16, .node []), (25, .node [])])])]
theorem tree4312 : Closed state4312 := by
  apply closeTree state4312 [] cert4312
  · simp
  · decide
def state4361 := stateFrom [13, 30, 16, 29, 2, 1, 0] 17454620802 14656969068
def cert4361 : SearchTree := .node [(6, .node [(12, .node []), (26, .node [])]), (12, .node [(27, .node [])]), (20, .node []), (26, .node []), (27, .node [])]
theorem tree4361 : Closed state4361 := by
  apply closeTree state4361 [] cert4361
  · simp
  · decide
def state4383 := stateFrom [30, 16, 29, 2, 1, 0] 17454620802 10336436580
def cert4383 : SearchTree := .node [(13, .hole 0), (21, .node [(20, .node [])]), (34, .node [(6, .node []), (20, .node []), (27, .node [])])]
theorem tree4383 : Closed state4383 := by
  apply closeTree state4383 [state4361] cert4383
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4361
  · decide
def state4385 := stateFrom [16, 29, 2, 1, 0] 17454620802 9262694724
def cert4385 : SearchTree := .node [(30, .hole 0)]
theorem tree4385 : Closed state4385 := by
  apply closeTree state4385 [state4383] cert4385
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4383
  · decide
def state4395 := stateFrom [20, 29, 2, 1, 0] 17515807362 9262694724
def cert4395 : SearchTree := .node []
theorem tree4395 : Closed state4395 := by
  apply closeTree state4395 [] cert4395
  · simp
  · decide
def state4399 := stateFrom [22, 29, 2, 1, 0] 17449386114 9267339588
def cert4399 : SearchTree := .node []
theorem tree4399 : Closed state4399 := by
  apply closeTree state4399 [] cert4399
  · simp
  · decide
def state4401 := stateFrom [24, 29, 2, 1, 0] 18526249122 9286195524
def cert4401 : SearchTree := .node []
theorem tree4401 : Closed state4401 := by
  apply closeTree state4401 [] cert4401
  · simp
  · decide
def state4404 := stateFrom [26, 29, 2, 1, 0] 21760051338 9361688388
def cert4404 : SearchTree := .node []
theorem tree4404 : Closed state4404 := by
  apply closeTree state4404 [] cert4404
  · simp
  · decide
def state4405 := stateFrom [30, 29, 2, 1, 0] 17448304770 10334765412
def cert4405 : SearchTree := .node []
theorem tree4405 : Closed state4405 := by
  apply closeTree state4405 [] cert4405
  · simp
  · decide
def state4406 := stateFrom [33, 29, 2, 1, 0] 19595788434 13555990860
def cert4406 : SearchTree := .node []
theorem tree4406 : Closed state4406 := by
  apply closeTree state4406 [] cert4406
  · simp
  · decide
def state4407 := stateFrom [29, 2, 1, 0] 17448304770 9261023556
def cert4407 : SearchTree := .node [(3, .hole 0), (5, .node []), (6, .node []), (9, .hole 1), (11, .hole 2), (12, .node [(30, .node [(10, .node []), (17, .node [])])]), (14, .node []), (16, .hole 3), (18, .node []), (20, .hole 4), (22, .hole 5), (24, .hole 6), (26, .hole 7), (30, .hole 8), (33, .hole 9)]
theorem tree4407 : Closed state4407 := by
  apply closeTree state4407 [state4210, state4284, state4312, state4385, state4395, state4399, state4401, state4404, state4405, state4406] cert4407
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree4210
    · exact tree4284
    · exact tree4312
    · exact tree4385
    · exact tree4395
    · exact tree4399
    · exact tree4401
    · exact tree4404
    · exact tree4405
    · exact tree4406
  · decide
end E34C.Sorted35

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state4468 := stateFrom [31, 8, 30, 2, 1, 0] 17729335362 12213813684
def cert4468 : SearchTree := .node [(6, .node [(5, .node []), (28, .node [])]), (12, .node [(11, .node [])]), (22, .node [(16, .node []), (28, .node [])])]
theorem tree4468 : Closed state4468 := by
  apply closeTree state4468 [] cert4468
  · simp
  · decide
def state4469 := stateFrom [8, 30, 2, 1, 0] 17720942658 10066330020
def cert4469 : SearchTree := .node [(31, .hole 0)]
theorem tree4469 : Closed state4469 := by
  apply closeTree state4469 [state4468] cert4469
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4468
  · decide
def state4517 := stateFrom [31, 13, 30, 2, 1, 0] 17733912642 12092190900
def cert4517 : SearchTree := .node [(11, .node [(5, .node []), (28, .node [])]), (17, .node [(23, .node []), (28, .node [])]), (34, .node [(23, .node [])])]
theorem tree4517 : Closed state4517 := by
  apply closeTree state4517 [] cert4517
  · simp
  · decide
def state4518 := stateFrom [13, 30, 2, 1, 0] 17733912642 9944707236
def cert4518 : SearchTree := .node [(31, .hole 0)]
theorem tree4518 : Closed state4518 := by
  apply closeTree state4518 [state4517] cert4518
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4517
  · decide
def state4538 := stateFrom [20, 30, 2, 1, 0] 17750688834 9933783204
def cert4538 : SearchTree := .node []
theorem tree4538 : Closed state4538 := by
  apply closeTree state4538 [] cert4538
  · simp
  · decide
def state4542 := stateFrom [22, 30, 2, 1, 0] 17852039490 9938428068
def cert4542 : SearchTree := .node []
theorem tree4542 : Closed state4542 := by
  apply closeTree state4542 [] cert4542
  · simp
  · decide
def state4544 := stateFrom [24, 30, 2, 1, 0] 17720942658 9957284004
def cert4544 : SearchTree := .node []
theorem tree4544 : Closed state4544 := by
  apply closeTree state4544 [] cert4544
  · simp
  · decide
def state4545 := stateFrom [26, 30, 2, 1, 0] 19881003090 10032776868
def cert4545 : SearchTree := .node []
theorem tree4545 : Closed state4545 := by
  apply closeTree state4545 [] cert4545
  · simp
  · decide
def state4546 := stateFrom [27, 30, 2, 1, 0] 22045262922 10133439396
def cert4546 : SearchTree := .node []
theorem tree4546 : Closed state4546 := by
  apply closeTree state4546 [] cert4546
  · simp
  · decide
def state4547 := stateFrom [31, 30, 2, 1, 0] 17716740162 12079595700
def cert4547 : SearchTree := .node []
theorem tree4547 : Closed state4547 := by
  apply closeTree state4547 [] cert4547
  · simp
  · decide
def state4548 := stateFrom [30, 2, 1, 0] 17716740162 9932112036
def cert4548 : SearchTree := .node [(3, .node []), (5, .node []), (8, .hole 0), (10, .node []), (12, .node []), (13, .hole 1), (14, .node []), (16, .node []), (17, .node []), (18, .node []), (20, .hole 2), (22, .hole 3), (24, .hole 4), (26, .hole 5), (27, .hole 6), (31, .hole 7)]
theorem tree4548 : Closed state4548 := by
  apply closeTree state4548 [state4469, state4518, state4538, state4542, state4544, state4545, state4546, state4547] cert4548
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree4469
    · exact tree4518
    · exact tree4538
    · exact tree4542
    · exact tree4544
    · exact tree4545
    · exact tree4546
    · exact tree4547
  · decide
def state4610 := stateFrom [12, 31, 2, 1, 0] 18287756322 11299461204
def cert4610 : SearchTree := .node []
theorem tree4610 : Closed state4610 := by
  apply closeTree state4610 [] cert4610
  · simp
  · decide
def state4617 := stateFrom [13, 31, 2, 1, 0] 18270783522 11286884436
def cert4617 : SearchTree := .node []
theorem tree4617 : Closed state4617 := by
  apply closeTree state4617 [] cert4617
  · simp
  · decide
def state4633 := stateFrom [14, 31, 2, 1, 0] 18262396962 11280605268
def cert4633 : SearchTree := .node [(32, .node [(12, .node [(29, .node [])])])]
theorem tree4633 : Closed state4633 := by
  apply closeTree state4633 [] cert4633
  · simp
  · decide
def state4659 := stateFrom [20, 32, 17, 31, 2, 1, 0] 18256805922 15595411548
def cert4659 : SearchTree := .node [(19, .node [(25, .node [])]), (25, .node [])]
theorem tree4659 : Closed state4659 := by
  apply closeTree state4659 [] cert4659
  · simp
  · decide
def state4666 := stateFrom [32, 17, 31, 2, 1, 0] 18256805922 15570239580
def cert4666 : SearchTree := .node [(5, .node [(4, .node []), (19, .node [(25, .node [])]), (25, .node [])]), (20, .hole 0), (25, .node [])]
theorem tree4666 : Closed state4666 := by
  apply closeTree state4666 [state4659] cert4666
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4659
  · decide
def state4667 := stateFrom [17, 31, 2, 1, 0] 18256805922 11275272276
def cert4667 : SearchTree := .node [(32, .hole 0)]
theorem tree4667 : Closed state4667 := by
  apply closeTree state4667 [state4666] cert4667
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4666
  · decide
def state4672 := stateFrom [18, 31, 2, 1, 0] 18258403362 11274682452
def cert4672 : SearchTree := .node []
theorem tree4672 : Closed state4672 := by
  apply closeTree state4672 [] cert4672
  · simp
  · decide
def state4675 := stateFrom [20, 31, 2, 1, 0] 18270783522 11275960404
def cert4675 : SearchTree := .node []
theorem tree4675 : Closed state4675 := by
  apply closeTree state4675 [] cert4675
  · simp
  · decide
def state4678 := stateFrom [21, 31, 2, 1, 0] 18287756322 11277484116
def cert4678 : SearchTree := .node []
theorem tree4678 : Closed state4678 := by
  apply closeTree state4678 [] cert4678
  · simp
  · decide
def state4680 := stateFrom [22, 31, 2, 1, 0] 18321801762 11280605268
def cert4680 : SearchTree := .node []
theorem tree4680 : Closed state4680 := by
  apply closeTree state4680 [] cert4680
  · simp
  · decide
def state4683 := stateFrom [24, 31, 2, 1, 0] 18526249122 11299461204
def cert4683 : SearchTree := .node []
theorem tree4683 : Closed state4683 := by
  apply closeTree state4683 [] cert4683
  · simp
  · decide
def state4684 := stateFrom [26, 31, 2, 1, 0] 18270390306 11374954068
def cert4684 : SearchTree := .node []
theorem tree4684 : Closed state4684 := by
  apply closeTree state4684 [] cert4684
  · simp
  · decide
def state4685 := stateFrom [28, 31, 2, 1, 0] 22615687722 11676942804
def cert4685 : SearchTree := .node []
theorem tree4685 : Closed state4685 := by
  apply closeTree state4685 [] cert4685
  · simp
  · decide
def state4686 := stateFrom [32, 31, 2, 1, 0] 18253611042 15569256540
def cert4686 : SearchTree := .node []
theorem tree4686 : Closed state4686 := by
  apply closeTree state4686 [] cert4686
  · simp
  · decide
def state4687 := stateFrom [31, 2, 1, 0] 18253611042 11274289236
def cert4687 : SearchTree := .node [(3, .node []), (7, .node [(32, .node [(10, .node [(9, .node []), (15, .node [])])])]), (9, .node []), (11, .node []), (12, .hole 0), (13, .hole 1), (14, .hole 2), (17, .hole 3), (18, .hole 4), (20, .hole 5), (21, .hole 6), (22, .hole 7), (24, .hole 8), (26, .hole 9), (28, .hole 10), (32, .hole 11)]
theorem tree4687 : Closed state4687 := by
  apply closeTree state4687 [state4610, state4617, state4633, state4667, state4672, state4675, state4678, state4680, state4683, state4684, state4685, state4686] cert4687
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree4610
    · exact tree4617
    · exact tree4633
    · exact tree4667
    · exact tree4672
    · exact tree4675
    · exact tree4678
    · exact tree4680
    · exact tree4683
    · exact tree4684
    · exact tree4685
    · exact tree4686
  · decide
def state4747 := stateFrom [26, 28, 6, 32, 2, 1, 0] 19398664722 14949584364
def cert4747 : SearchTree := .node [(30, .node [])]
theorem tree4747 : Closed state4747 := by
  apply closeTree state4747 [] cert4747
  · simp
  · decide
def state4749 := stateFrom [28, 6, 32, 2, 1, 0] 19398664722 14898168300
def cert4749 : SearchTree := .node [(4, .node [(8, .node []), (30, .node [])]), (9, .node [(18, .node [])]), (13, .node []), (22, .node [(18, .node [])]), (26, .hole 0)]
theorem tree4749 : Closed state4749 := by
  apply closeTree state4749 [state4747] cert4749
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4747
  · decide
def state4785 := stateFrom [26, 33, 6, 32, 2, 1, 0] 19528680210 14815366380
def cert4785 : SearchTree := .node [(18, .node [(30, .node [])]), (22, .node []), (30, .node [])]
theorem tree4785 : Closed state4785 := by
  apply closeTree state4785 [] cert4785
  · simp
  · decide
def state4786 := stateFrom [33, 6, 32, 2, 1, 0] 19528680210 14495514732
def cert4786 : SearchTree := .node [(4, .node [(12, .node []), (13, .node []), (30, .node [])]), (8, .node [(12, .node []), (16, .node [])]), (26, .hole 0)]
theorem tree4786 : Closed state4786 := by
  apply closeTree state4786 [state4785] cert4786
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4785
  · decide
def state4787 := stateFrom [6, 32, 2, 1, 0] 19394462226 14495514732
def cert4787 : SearchTree := .node [(28, .hole 0), (33, .hole 1)]
theorem tree4787 : Closed state4787 := by
  apply closeTree state4787 [state4749, state4786] cert4787
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree4749
    · exact tree4786
  · decide
def state4857 := stateFrom [33, 15, 32, 2, 1, 0] 19331948562 13961838636
def cert4857 : SearchTree := .node [(4, .node [(21, .node [])]), (17, .node [(21, .node []), (30, .node [])]), (22, .node [(9, .node []), (21, .node [])])]
theorem tree4857 : Closed state4857 := by
  apply closeTree state4857 [] cert4857
  · simp
  · decide
def state4858 := stateFrom [15, 32, 2, 1, 0] 19331948562 13961838636
def cert4858 : SearchTree := .node [(33, .hole 0)]
theorem tree4858 : Closed state4858 := by
  apply closeTree state4858 [state4857] cert4858
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4857
  · decide
def state4872 := stateFrom [20, 32, 2, 1, 0] 19336138770 13960314924
def cert4872 : SearchTree := .node []
theorem tree4872 : Closed state4872 := by
  apply closeTree state4872 [] cert4872
  · simp
  · decide
def state4874 := stateFrom [21, 32, 2, 1, 0] 19344721938 13961838636
def cert4874 : SearchTree := .node []
theorem tree4874 : Closed state4874 := by
  apply closeTree state4874 [] cert4874
  · simp
  · decide
def state4877 := stateFrom [22, 32, 2, 1, 0] 19361989650 13964959788
def cert4877 : SearchTree := .node []
theorem tree4877 : Closed state4877 := by
  apply closeTree state4877 [] cert4877
  · simp
  · decide
def state4879 := stateFrom [23, 32, 2, 1, 0] 19396575762 13971238956
def cert4879 : SearchTree := .node []
theorem tree4879 : Closed state4879 := by
  apply closeTree state4879 [] cert4879
  · simp
  · decide
def state4882 := stateFrom [25, 32, 2, 1, 0] 19604181138 14008978476
def cert4882 : SearchTree := .node []
theorem tree4882 : Closed state4882 := by
  apply closeTree state4882 [] cert4882
  · simp
  · decide
def state4884 := stateFrom [26, 32, 2, 1, 0] 19881003090 14059308588
def cert4884 : SearchTree := .node []
theorem tree4884 : Closed state4884 := by
  apply closeTree state4884 [] cert4884
  · simp
  · decide
def state4885 := stateFrom [28, 32, 2, 1, 0] 19394462226 14361297324
def cert4885 : SearchTree := .node []
theorem tree4885 : Closed state4885 := by
  apply closeTree state4885 [] cert4885
  · simp
  · decide
def state4886 := stateFrom [33, 32, 2, 1, 0] 19327352850 13958643756
def cert4886 : SearchTree := .node []
theorem tree4886 : Closed state4886 := by
  apply closeTree state4886 [] cert4886
  · simp
  · decide
def state4887 := stateFrom [32, 2, 1, 0] 19327352850 13958643756
def cert4887 : SearchTree := .node [(3, .node []), (6, .hole 0), (8, .node []), (9, .node []), (10, .node []), (12, .node []), (14, .node []), (15, .hole 1), (17, .node []), (18, .node []), (20, .hole 2), (21, .hole 3), (22, .hole 4), (23, .hole 5), (25, .hole 6), (26, .hole 7), (28, .hole 8), (33, .hole 9)]
theorem tree4887 : Closed state4887 := by
  apply closeTree state4887 [state4787, state4858, state4872, state4874, state4877, state4879, state4882, state4884, state4885, state4886] cert4887
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree4787
    · exact tree4858
    · exact tree4872
    · exact tree4874
    · exact tree4877
    · exact tree4879
    · exact tree4882
    · exact tree4884
    · exact tree4885
    · exact tree4886
  · decide
def state4932 := stateFrom [28, 30, 5, 33, 2, 1, 0] 21776827530 12557751156
def cert4932 : SearchTree := .node [(18, .node []), (21, .node [])]
theorem tree4932 : Closed state4932 := by
  apply closeTree state4932 [] cert4932
  · simp
  · decide
end E34C.Sorted35
