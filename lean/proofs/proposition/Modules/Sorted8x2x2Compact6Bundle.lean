import Sorted8x2x2Compact4Bundle

namespace E34C.Sorted8x2x2
set_option maxRecDepth 10000
def state4099 := stateFrom [6, 29, 13, 4, 0] 436210192 1612783716
def cert4099 : SearchTree := .node [(20, .node [(11, .node [(7, .node [])]), (18, .node [(14, .node [])]), (27, .node [(23, .node [])])])]
theorem tree4099 : Closed state4099 := by
  apply closeTree state4099 [] cert4099
  · simp
  · decide
def state4128 := stateFrom [17, 29, 13, 4, 0] 303043088 539172896
def cert4128 : SearchTree := .node [(21, .node [])]
theorem tree4128 : Closed state4128 := by
  apply closeTree state4128 [] cert4128
  · simp
  · decide
def state4146 := stateFrom [20, 29, 13, 4, 0] 301990416 540094496
def cert4146 : SearchTree := .node [(21, .node [])]
theorem tree4146 : Closed state4146 := by
  apply closeTree state4146 [] cert4146
  · simp
  · decide
def state4147 := stateFrom [21, 29, 13, 4, 0] 318767888 539172896
def cert4147 : SearchTree := .node []
theorem tree4147 : Closed state4147 := by
  apply closeTree state4147 [] cert4147
  · simp
  · decide
def state4148 := stateFrom [29, 13, 4, 0] 301990416 539041824
def cert4148 : SearchTree := .node [(1, .node [(5, .node []), (21, .node [])]), (5, .node [(17, .node []), (20, .node [])]), (6, .hole 0), (12, .node []), (14, .node []), (17, .hole 1), (20, .hole 2), (21, .hole 3)]
theorem tree4148 : Closed state4148 := by
  apply closeTree state4148 [state4099, state4128, state4146, state4147] cert4148
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree4099
    · exact tree4128
    · exact tree4146
    · exact tree4147
  · decide
def state4149 := stateFrom [13, 4, 0] 301990416 2105344
def cert4149 : SearchTree := .node [(14, .hole 0), (16, .node [(1, .node []), (17, .node [])]), (21, .hole 1), (24, .node [(1, .node [(17, .node [])]), (17, .node [])]), (29, .hole 2)]
theorem tree4149 : Closed state4149 := by
  apply closeTree state4149 [state3893, state3961, state4148] cert4149
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree3893
    · exact tree3961
    · exact tree4148
  · decide
def state4168 := stateFrom [4, 0] 268435472 0
def cert4168 : SearchTree := .node [(1, .hole 0), (5, .hole 1), (8, .hole 2), (9, .hole 3), (12, .hole 4), (13, .hole 5), (16, .node [(24, .node [(1, .node [(5, .node [])]), (5, .node [])])]), (20, .node []), (24, .node [])]
theorem tree4168 : Closed state4168 := by
  apply closeTree state4168 [state2310, state3157, state3292, state3667, state3803, state4149] cert4168
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2310
    · exact tree3157
    · exact tree3292
    · exact tree3667
    · exact tree3803
    · exact tree4149
  · decide
def state4228 := stateFrom [10, 1, 8, 0] 50332420 201329666
def cert4228 : SearchTree := .node [(3, .node [(18, .node []), (19, .node [])]), (18, .node []), (19, .node [])]
theorem tree4228 : Closed state4228 := by
  apply closeTree state4228 [] cert4228
  · simp
  · decide
def state4251 := stateFrom [12, 1, 8, 0] 318767888 3158018
def cert4251 : SearchTree := .node [(5, .node [(29, .node [])]), (29, .node [])]
theorem tree4251 : Closed state4251 := by
  apply closeTree state4251 [] cert4251
  · simp
  · decide
def state4256 := stateFrom [16, 1, 8, 0] 50332416 196610
def cert4256 : SearchTree := .node [(2, .node []), (4, .node [])]
theorem tree4256 : Closed state4256 := by
  apply closeTree state4256 [] cert4256
  · simp
  · decide
def state4333 := stateFrom [12, 17, 1, 8, 0] 589308704 269684754
def cert4333 : SearchTree := .node [(20, .node [])]
theorem tree4333 : Closed state4333 := by
  apply closeTree state4333 [] cert4333
  · simp
  · decide
def state4334 := stateFrom [17, 1, 8, 0] 50332416 196610
def cert4334 : SearchTree := .node [(2, .node [(10, .node []), (26, .node [])]), (4, .node [(12, .node []), (28, .node [])]), (10, .node [(18, .node [])]), (12, .hole 0)]
theorem tree4334 : Closed state4334 := by
  apply closeTree state4334 [state4333] cert4334
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4333
  · decide
def state4335 := stateFrom [1, 8, 0] 50332416 2
def cert4335 : SearchTree := .node [(2, .node [(11, .node [(19, .node []), (27, .node [])]), (19, .node [(27, .node [])]), (27, .node [])]), (10, .hole 0), (12, .hole 1), (16, .hole 2), (17, .hole 3)]
theorem tree4335 : Closed state4335 := by
  apply closeTree state4335 [state4228, state4251, state4256, state4334] cert4335
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree4228
    · exact tree4251
    · exact tree4256
    · exact tree4334
  · decide
def state4414 := stateFrom [17, 10, 9, 8, 0] 150997254 100795912
def cert4414 : SearchTree := .node [(25, .node []), (26, .node [])]
theorem tree4414 : Closed state4414 := by
  apply closeTree state4414 [] cert4414
  · simp
  · decide
def state4433 := stateFrom [18, 10, 9, 8, 0] 150997254 100926984
def cert4433 : SearchTree := .node [(25, .node []), (26, .node [])]
theorem tree4433 : Closed state4433 := by
  apply closeTree state4433 [] cert4433
  · simp
  · decide
def state4435 := stateFrom [26, 10, 9, 8, 0] 17367302 100926984
def cert4435 : SearchTree := .node []
theorem tree4435 : Closed state4435 := by
  apply closeTree state4435 [] cert4435
  · simp
  · decide
def state4436 := stateFrom [27, 10, 9, 8, 0] 17170694 235408904
def cert4436 : SearchTree := .node []
theorem tree4436 : Closed state4436 := by
  apply closeTree state4436 [] cert4436
  · simp
  · decide
def state4437 := stateFrom [10, 9, 8, 0] 16777478 100664840
def cert4437 : SearchTree := .node [(4, .node [(12, .node [])]), (11, .node [(25, .node []), (26, .node []), (27, .node [])]), (12, .node []), (17, .hole 0), (18, .hole 1), (25, .node []), (26, .hole 2), (27, .hole 3)]
theorem tree4437 : Closed state4437 := by
  apply closeTree state4437 [state4414, state4433, state4435, state4436] cert4437
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree4414
    · exact tree4433
    · exact tree4435
    · exact tree4436
  · decide
def state4492 := stateFrom [16, 9, 8, 0] 16777474 33620480
def cert4492 : SearchTree := .node [(2, .node [(17, .node [])]), (4, .node [(17, .node []), (21, .node [])]), (17, .node [])]
theorem tree4492 : Closed state4492 := by
  apply closeTree state4492 [] cert4492
  · simp
  · decide
def state4569 := stateFrom [12, 25, 9, 8, 0] 555884834 303108624
def cert4569 : SearchTree := .node [(20, .node [])]
theorem tree4569 : Closed state4569 := by
  apply closeTree state4569 [] cert4569
  · simp
  · decide
def state4570 := stateFrom [25, 9, 8, 0] 16908546 33620480
def cert4570 : SearchTree := .node [(2, .node [(10, .node []), (26, .node [])]), (4, .node [(12, .node []), (28, .node [])]), (10, .node [(18, .node [])]), (12, .hole 0)]
theorem tree4570 : Closed state4570 := by
  apply closeTree state4570 [state4569] cert4570
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4569
  · decide
def state4571 := stateFrom [9, 8, 0] 16777474 33554944
def cert4571 : SearchTree := .node [(10, .hole 0), (12, .node [(10, .node []), (13, .node []), (14, .node []), (20, .node []), (25, .node [])]), (16, .hole 1), (25, .hole 2)]
theorem tree4571 : Closed state4571 := by
  apply closeTree state4571 [state4437, state4492, state4570] cert4571
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree4437
    · exact tree4492
    · exact tree4570
  · decide
def state4624 := stateFrom [29, 17, 9, 13, 12, 8, 0] 822083888 36909570
def cert4624 : SearchTree := .node [(14, .node []), (15, .node []), (30, .node []), (31, .node [])]
theorem tree4624 : Closed state4624 := by
  apply closeTree state4624 [] cert4624
  · simp
  · decide
def state4627 := stateFrom [17, 9, 13, 12, 8, 0] 822083888 36844034
def cert4627 : SearchTree := .node [(24, .node []), (28, .node [(14, .node []), (15, .node []), (30, .node []), (31, .node [])]), (29, .hole 0)]
theorem tree4627 : Closed state4627 := by
  apply closeTree state4627 [state4624] cert4627
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4624
  · decide
def state4628 := stateFrom [9, 13, 12, 8, 0] 822083888 36712962
def cert4628 : SearchTree := .node [(17, .hole 0)]
theorem tree4628 : Closed state4628 := by
  apply closeTree state4628 [state4627] cert4628
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4627
  · decide
end E34C.Sorted8x2x2

namespace E34C.Sorted8x2x2
set_option maxRecDepth 10000
def state4641 := stateFrom [13, 12, 8, 0] 822083888 3158018
def cert4641 : SearchTree := .node [(9, .hole 0), (14, .node []), (17, .node []), (20, .node []), (21, .node [])]
theorem tree4641 : Closed state4641 := by
  apply closeTree state4641 [state4628] cert4641
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4628
  · decide
def state4642 := stateFrom [12, 8, 0] 285212944 1052672
def cert4642 : SearchTree := .node [(13, .hole 0)]
theorem tree4642 : Closed state4642 := by
  apply closeTree state4642 [state4641] cert4642
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4641
  · decide
def state4644 := stateFrom [8, 0] 16777472 0
def cert4644 : SearchTree := .node [(1, .hole 0), (9, .hole 1), (12, .hole 2), (16, .node [])]
theorem tree4644 : Closed state4644 := by
  apply closeTree state4644 [state4335, state4571, state4642] cert4644
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree4335
    · exact tree4571
    · exact tree4642
  · decide
def state4741 := stateFrom [10, 1, 9, 0] 50332424 201329666
def cert4741 : SearchTree := .node [(2, .node [(18, .node []), (19, .node [])]), (18, .node []), (19, .node [])]
theorem tree4741 : Closed state4741 := by
  apply closeTree state4741 [] cert4741
  · simp
  · decide
def state4746 := stateFrom [12, 1, 9, 0] 587203360 3158018
def cert4746 : SearchTree := .node [(28, .node [])]
theorem tree4746 : Closed state4746 := by
  apply closeTree state4746 [] cert4746
  · simp
  · decide
def state4751 := stateFrom [16, 1, 9, 0] 50332416 196610
def cert4751 : SearchTree := .node [(2, .node []), (12, .node [])]
theorem tree4751 : Closed state4751 := by
  apply closeTree state4751 [] cert4751
  · simp
  · decide
def state4805 := stateFrom [17, 1, 9, 0] 50332416 196610
def cert4805 : SearchTree := .node [(2, .node [(11, .node []), (27, .node [])]), (10, .node [(19, .node [])])]
theorem tree4805 : Closed state4805 := by
  apply closeTree state4805 [] cert4805
  · simp
  · decide
def state4806 := stateFrom [1, 9, 0] 50332416 2
def cert4806 : SearchTree := .node [(2, .node [(10, .node [(19, .node []), (26, .node [])]), (19, .node [(26, .node [])]), (26, .node [])]), (10, .hole 0), (12, .hole 1), (16, .hole 2), (17, .hole 3)]
theorem tree4806 : Closed state4806 := by
  apply closeTree state4806 [state4741, state4746, state4751, state4805] cert4806
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree4741
    · exact tree4746
    · exact tree4751
    · exact tree4805
  · decide
def state4869 := stateFrom [4, 2, 9, 0] 704645664 1342177364
def cert4869 : SearchTree := .node [(1, .node []), (7, .node []), (20, .node []), (22, .node []), (31, .node [])]
theorem tree4869 : Closed state4869 := by
  apply closeTree state4869 [] cert4869
  · simp
  · decide
def state4893 := stateFrom [8, 2, 9, 0] 167774722 83887364
def cert4893 : SearchTree := .node [(3, .node [(17, .node []), (19, .node [])]), (17, .node []), (19, .node [])]
theorem tree4893 : Closed state4893 := by
  apply closeTree state4893 [] cert4893
  · simp
  · decide
def state4943 := stateFrom [10, 2, 9, 0] 167774728 83887364
def cert4943 : SearchTree := .node [(1, .node [(17, .node []), (19, .node [])]), (4, .node []), (17, .node []), (19, .node [])]
theorem tree4943 : Closed state4943 := by
  apply closeTree state4943 [] cert4943
  · simp
  · decide
def state4956 := stateFrom [16, 2, 9, 0] 167774720 327684
def cert4956 : SearchTree := .node [(1, .node []), (3, .node []), (4, .node [])]
theorem tree4956 : Closed state4956 := by
  apply closeTree state4956 [] cert4956
  · simp
  · decide
def state5036 := stateFrom [8, 18, 2, 9, 0] 234884608 17105158
def cert5036 : SearchTree := .node [(17, .node [])]
theorem tree5036 : Closed state5036 := by
  apply closeTree state5036 [] cert5036
  · simp
  · decide
def state5055 := stateFrom [10, 18, 2, 9, 0] 184552192 67437580
def cert5055 : SearchTree := .node [(19, .node [])]
theorem tree5055 : Closed state5055 := by
  apply closeTree state5055 [] cert5055
  · simp
  · decide
def state5056 := stateFrom [18, 2, 9, 0] 167774720 327684
def cert5056 : SearchTree := .node [(1, .node [(8, .node []), (24, .node [])]), (3, .node [(10, .node []), (26, .node [])]), (4, .node []), (8, .hole 0), (10, .hole 1)]
theorem tree5056 : Closed state5056 := by
  apply closeTree state5056 [state5036, state5055] cert5056
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree5036
    · exact tree5055
  · decide
def state5057 := stateFrom [2, 9, 0] 167774720 4
def cert5057 : SearchTree := .node [(3, .node [(8, .node [(17, .node []), (24, .node [])]), (17, .node [(24, .node [])]), (24, .node [])]), (4, .hole 0), (8, .hole 1), (10, .hole 2), (16, .hole 3), (18, .hole 4)]
theorem tree5057 : Closed state5057 := by
  apply closeTree state5057 [state4869, state4893, state4943, state4956, state5056] cert5057
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree4869
    · exact tree4893
    · exact tree4943
    · exact tree4956
    · exact tree5056
  · decide
def state5154 := stateFrom [8, 4, 9, 0] 570425890 285212944
def cert5154 : SearchTree := .node [(10, .node []), (13, .node []), (17, .node [(24, .node [])]), (24, .node [])]
theorem tree5154 : Closed state5154 := by
  apply closeTree state5154 [] cert5154
  · simp
  · decide
def state5217 := stateFrom [26, 10, 4, 9, 0] 574702120 1409811536
def cert5217 : SearchTree := .node []
theorem tree5217 : Closed state5217 := by
  apply closeTree state5217 [] cert5217
  · simp
  · decide
def state5219 := stateFrom [27, 10, 4, 9, 0] 578978344 1543769168
def cert5219 : SearchTree := .node []
theorem tree5219 : Closed state5219 := by
  apply closeTree state5219 [] cert5219
  · simp
  · decide
def state5222 := stateFrom [10, 4, 9, 0] 570425896 1409287248
def cert5222 : SearchTree := .node [(7, .node []), (11, .node []), (13, .node []), (15, .node []), (19, .node []), (21, .node []), (22, .node []), (24, .node []), (26, .hole 0), (27, .hole 1)]
theorem tree5222 : Closed state5222 := by
  apply closeTree state5222 [state5217, state5219] cert5222
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree5217
    · exact tree5219
  · decide
def state5261 := stateFrom [12, 4, 9, 0] 570425888 286265616
def cert5261 : SearchTree := .node [(1, .node [(17, .node [])]), (10, .node []), (13, .node []), (17, .node []), (21, .node [])]
theorem tree5261 : Closed state5261 := by
  apply closeTree state5261 [] cert5261
  · simp
  · decide
def state5287 := stateFrom [14, 4, 9, 0] 2717909664 339756048
def cert5287 : SearchTree := .node [(11, .node []), (13, .node []), (23, .node [])]
theorem tree5287 : Closed state5287 := by
  apply closeTree state5287 [] cert5287
  · simp
  · decide
def state5323 := stateFrom [16, 4, 9, 0] 570425888 269553680
def cert5323 : SearchTree := .node [(1, .node []), (2, .node []), (6, .node []), (13, .node [(21, .node [])]), (17, .node []), (21, .node [])]
theorem tree5323 : Closed state5323 := by
  apply closeTree state5323 [] cert5323
  · simp
  · decide
def state5328 := stateFrom [17, 4, 9, 0] 587203360 270671888
def cert5328 : SearchTree := .node [(20, .node [])]
theorem tree5328 : Closed state5328 := by
  apply closeTree state5328 [] cert5328
  · simp
  · decide
def state5349 := stateFrom [20, 4, 9, 0] 572531232 269553680
def cert5349 : SearchTree := .node [(1, .node []), (6, .node []), (14, .node []), (17, .node [])]
theorem tree5349 : Closed state5349 := by
  apply closeTree state5349 [] cert5349
  · simp
  · decide
def state5390 := stateFrom [20, 24, 1, 21, 4, 9, 0] 571478560 287514898
def cert5390 : SearchTree := .node [(6, .node []), (7, .node []), (22, .node []), (23, .node [])]
theorem tree5390 : Closed state5390 := by
  apply closeTree state5390 [] cert5390
  · simp
  · decide
end E34C.Sorted8x2x2
