import Sorted30Compact30Bundle

namespace E34C.Sorted30
set_option maxRecDepth 10000
def state23177 := stateFrom [15, 1, 10, 0] 36701728 536985602
def cert23177 : SearchTree := .node [(6, .node []), (11, .node []), (26, .node [])]
theorem tree23177 : Closed state23177 := by
  apply closeTree state23177 [] cert23177
  · simp
  · decide
def state23206 := stateFrom [16, 1, 10, 0] 19924544 536985602
def cert23206 : SearchTree := .node [(7, .node []), (11, .node []), (22, .node []), (25, .node []), (26, .node [])]
theorem tree23206 : Closed state23206 := by
  apply closeTree state23206 [] cert23206
  · simp
  · decide
def state23229 := stateFrom [17, 1, 10, 0] 11536000 537092098
def cert23229 : SearchTree := .node [(8, .node []), (24, .node [])]
theorem tree23229 : Closed state23229 := by
  apply closeTree state23229 [] cert23229
  · simp
  · decide
def state23242 := stateFrom [18, 1, 10, 0] 7341824 537276418
def cert23242 : SearchTree := .node []
theorem tree23242 : Closed state23242 := by
  apply closeTree state23242 [] cert23242
  · simp
  · decide
def state23285 := stateFrom [19, 1, 10, 0] 3147264 537663490
def cert23285 : SearchTree := .node [(4, .node []), (11, .node []), (16, .node []), (22, .node []), (25, .node []), (28, .node []), (29, .node [])]
theorem tree23285 : Closed state23285 := by
  apply closeTree state23285 [] cert23285
  · simp
  · decide
def state23304 := stateFrom [23, 1, 10, 0] 3286528 549454210
def cert23304 : SearchTree := .node [(12, .node []), (14, .node [])]
theorem tree23304 : Closed state23304 := by
  apply closeTree state23304 [] cert23304
  · simp
  · decide
def state23316 := stateFrom [24, 1, 10, 0] 3229184 562036930
def cert23316 : SearchTree := .node [(15, .node [])]
theorem tree23316 : Closed state23316 := by
  apply closeTree state23316 [] cert23316
  · simp
  · decide
def state23363 := stateFrom [25, 1, 10, 0] 3180032 587202658
def cert23363 : SearchTree := .node [(4, .node []), (5, .node []), (11, .node []), (13, .node []), (16, .node []), (22, .node []), (28, .node [])]
theorem tree23363 : Closed state23363 := by
  apply closeTree state23363 [] cert23363
  · simp
  · decide
def state23380 := stateFrom [26, 1, 10, 0] 3229184 637534258
def cert23380 : SearchTree := .node [(11, .node []), (15, .node []), (17, .node [])]
theorem tree23380 : Closed state23380 := by
  apply closeTree state23380 [] cert23380
  · simp
  · decide
def state23398 := stateFrom [27, 1, 10, 0] 3286528 738197530
def cert23398 : SearchTree := .node [(14, .node []), (18, .node [])]
theorem tree23398 : Closed state23398 := by
  apply closeTree state23398 [] cert23398
  · simp
  · decide
def state23419 := stateFrom [28, 1, 10, 0] 3413504 939524110
def cert23419 : SearchTree := .node [(7, .node []), (13, .node []), (16, .node [])]
theorem tree23419 : Closed state23419 := by
  apply closeTree state23419 [] cert23419
  · simp
  · decide
def state23453 := stateFrom [29, 1, 10, 0] 3673600 805306374
def cert23453 : SearchTree := .node [(8, .node []), (12, .node []), (18, .node []), (22, .node [])]
theorem tree23453 : Closed state23453 := by
  apply closeTree state23453 [] cert23453
  · simp
  · decide
def state23454 := stateFrom [1, 10, 0] 3147264 536870914
def cert23454 : SearchTree := .node [(2, .node [(11, .node []), (12, .node [(23, .node [])]), (23, .node [])]), (3, .hole 0), (4, .node [(13, .node []), (25, .node [])]), (6, .hole 1), (7, .hole 2), (8, .hole 3), (12, .hole 4), (13, .hole 5), (14, .hole 6), (15, .hole 7), (16, .hole 8), (17, .hole 9), (18, .hole 10), (19, .hole 11), (23, .hole 12), (24, .hole 13), (25, .hole 14), (26, .hole 15), (27, .hole 16), (28, .hole 17), (29, .hole 18)]
theorem tree23454 : Closed state23454 := by
  apply closeTree state23454 [state23015, state23049, state23073, state23087, state23111, state23135, state23152, state23177, state23206, state23229, state23242, state23285, state23304, state23316, state23363, state23380, state23398, state23419, state23453] cert23454
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree23015
    · exact tree23049
    · exact tree23073
    · exact tree23087
    · exact tree23111
    · exact tree23135
    · exact tree23152
    · exact tree23177
    · exact tree23206
    · exact tree23229
    · exact tree23242
    · exact tree23285
    · exact tree23304
    · exact tree23316
    · exact tree23363
    · exact tree23380
    · exact tree23398
    · exact tree23419
    · exact tree23453
  · decide
def state23532 := stateFrom [7, 2, 10, 0] 139461896 310378660
def cert23532 : SearchTree := .node [(15, .node []), (17, .node []), (29, .node [])]
theorem tree23532 : Closed state23532 := by
  apply closeTree state23532 [] cert23532
  · simp
  · decide
def state23547 := stateFrom [9, 2, 10, 0] 542115074 278921860
def cert23547 : SearchTree := .node [(17, .node [])]
theorem tree23547 : Closed state23547 := by
  apply closeTree state23547 [] cert23547
  · simp
  · decide
def state23573 := stateFrom [11, 2, 10, 0] 542115074 271059460
def cert23573 : SearchTree := .node [(3, .node []), (12, .node [])]
theorem tree23573 : Closed state23573 := by
  apply closeTree state23573 [] cert23573
  · simp
  · decide
def state23591 := stateFrom [13, 2, 10, 0] 139461896 269101060
def cert23591 : SearchTree := .node [(5, .node [])]
theorem tree23591 : Closed state23591 := by
  apply closeTree state23591 [] cert23591
  · simp
  · decide
def state23606 := stateFrom [14, 2, 10, 0] 72353040 268783620
def cert23606 : SearchTree := .node [(24, .node [])]
theorem tree23606 : Closed state23606 := by
  apply closeTree state23606 [] cert23606
  · simp
  · decide
def state23623 := stateFrom [15, 2, 10, 0] 38798624 268607492
def cert23623 : SearchTree := .node [(7, .node []), (12, .node []), (27, .node [])]
theorem tree23623 : Closed state23623 := by
  apply closeTree state23623 [] cert23623
  · simp
  · decide
def state23645 := stateFrom [16, 2, 10, 0] 22021440 268517380
def cert23645 : SearchTree := .node [(12, .node []), (26, .node [])]
theorem tree23645 : Closed state23645 := by
  apply closeTree state23645 [] cert23645
  · simp
  · decide
def state23674 := stateFrom [17, 2, 10, 0] 13632896 268607492
def cert23674 : SearchTree := .node [(9, .node []), (12, .node []), (24, .node []), (25, .node []), (27, .node [])]
theorem tree23674 : Closed state23674 := by
  apply closeTree state23674 [] cert23674
  · simp
  · decide
def state23699 := stateFrom [18, 2, 10, 0] 5244160 268783620
def cert23699 : SearchTree := .node [(12, .node []), (25, .node []), (26, .node []), (28, .node [])]
theorem tree23699 : Closed state23699 := by
  apply closeTree state23699 [] cert23699
  · simp
  · decide
def state23719 := stateFrom [19, 2, 10, 0] 7341824 269101060
def cert23719 : SearchTree := .node [(11, .node [])]
theorem tree23719 : Closed state23719 := by
  apply closeTree state23719 [] cert23719
  · simp
  · decide
def state23733 := stateFrom [23, 2, 10, 0] 5383424 278921860
def cert23733 : SearchTree := .node [(15, .node [])]
theorem tree23733 : Closed state23733 := by
  apply closeTree state23733 [] cert23733
  · simp
  · decide
def state23764 := stateFrom [25, 2, 10, 0] 5276928 310378660
def cert23764 : SearchTree := .node [(3, .node []), (5, .node []), (12, .node []), (17, .node [])]
theorem tree23764 : Closed state23764 := by
  apply closeTree state23764 [] cert23764
  · simp
  · decide
def state23784 := stateFrom [26, 2, 10, 0] 5326080 352321620
def cert23784 : SearchTree := .node [(12, .node [])]
theorem tree23784 : Closed state23784 := by
  apply closeTree state23784 [] cert23784
  · simp
  · decide
def state23799 := stateFrom [27, 2, 10, 0] 5383424 436207660
def cert23799 : SearchTree := .node [(12, .node []), (15, .node []), (19, .node [])]
theorem tree23799 : Closed state23799 := by
  apply closeTree state23799 [] cert23799
  · simp
  · decide
def state23811 := stateFrom [28, 2, 10, 0] 5510400 335544340
def cert23811 : SearchTree := .node []
theorem tree23811 : Closed state23811 := by
  apply closeTree state23811 [] cert23811
  · simp
  · decide
def state23822 := stateFrom [29, 2, 10, 0] 5770496 939524110
def cert23822 : SearchTree := .node []
theorem tree23822 : Closed state23822 := by
  apply closeTree state23822 [] cert23822
  · simp
  · decide
def state23823 := stateFrom [2, 10, 0] 5244160 268435460
def cert23823 : SearchTree := .node [(3, .node [(11, .node []), (25, .node [])]), (4, .node [(12, .node []), (14, .node [(26, .node [])]), (26, .node [])]), (7, .hole 0), (9, .hole 1), (11, .hole 2), (13, .hole 3), (14, .hole 4), (15, .hole 5), (16, .hole 6), (17, .hole 7), (18, .hole 8), (19, .hole 9), (23, .hole 10), (25, .hole 11), (26, .hole 12), (27, .hole 13), (28, .hole 14), (29, .hole 15)]
theorem tree23823 : Closed state23823 := by
  apply closeTree state23823 [state23532, state23547, state23573, state23591, state23606, state23623, state23645, state23674, state23699, state23719, state23733, state23764, state23784, state23799, state23811, state23822] cert23823
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree23532
    · exact tree23547
    · exact tree23573
    · exact tree23591
    · exact tree23606
    · exact tree23623
    · exact tree23645
    · exact tree23674
    · exact tree23699
    · exact tree23719
    · exact tree23733
    · exact tree23764
    · exact tree23784
    · exact tree23799
    · exact tree23811
    · exact tree23822
  · decide
def state23888 := stateFrom [8, 3, 10, 0] 277873796 171966760
def cert23888 : SearchTree := .node [(1, .node []), (15, .node []), (18, .node [])]
theorem tree23888 : Closed state23888 := by
  apply closeTree state23888 [] cert23888
  · simp
  · decide
def state23909 := stateFrom [9, 3, 10, 0] 546309250 153092680
def cert23909 : SearchTree := .node [(2, .node []), (16, .node []), (26, .node [])]
theorem tree23909 : Closed state23909 := by
  apply closeTree state23909 [] cert23909
  · simp
  · decide
end E34C.Sorted30

namespace E34C.Sorted30
set_option maxRecDepth 10000
def state23938 := stateFrom [11, 3, 10, 0] 546309250 138938632
def cert23938 : SearchTree := .node [(2, .node []), (4, .node []), (12, .node [])]
theorem tree23938 : Closed state23938 := by
  apply closeTree state23938 [] cert23938
  · simp
  · decide
def state23965 := stateFrom [12, 3, 10, 0] 277873796 136581640
def cert23965 : SearchTree := .node [(1, .node []), (5, .node [])]
theorem tree23965 : Closed state23965 := by
  apply closeTree state23965 [] cert23965
  · simp
  · decide
def state23978 := stateFrom [14, 3, 10, 0] 76547216 134825992
def cert23978 : SearchTree := .node [(29, .node [])]
theorem tree23978 : Closed state23978 := by
  apply closeTree state23978 [] cert23978
  · simp
  · decide
def state24003 := stateFrom [15, 3, 10, 0] 42992800 134516744
def cert24003 : SearchTree := .node [(8, .node []), (13, .node []), (28, .node [])]
theorem tree24003 : Closed state24003 := by
  apply closeTree state24003 [] cert24003
  · simp
  · decide
def state24022 := stateFrom [16, 3, 10, 0] 26215616 134438920
def cert24022 : SearchTree := .node [(9, .node []), (26, .node [])]
theorem tree24022 : Closed state24022 := by
  apply closeTree state24022 [] cert24022
  · simp
  · decide
def state24057 := stateFrom [17, 3, 10, 0] 9438336 134438920
def cert24057 : SearchTree := .node [(13, .node []), (24, .node []), (25, .node []), (26, .node []), (27, .node [])]
theorem tree24057 : Closed state24057 := by
  apply closeTree state24057 [] cert24057
  · simp
  · decide
def state24080 := stateFrom [18, 3, 10, 0] 13632896 134516744
def cert24080 : SearchTree := .node [(11, .node []), (13, .node []), (25, .node []), (26, .node []), (28, .node [])]
theorem tree24080 : Closed state24080 := by
  apply closeTree state24080 [] cert24080
  · simp
  · decide
def state24100 := stateFrom [19, 3, 10, 0] 11536000 134825992
def cert24100 : SearchTree := .node [(12, .node []), (26, .node [])]
theorem tree24100 : Closed state24100 := by
  apply closeTree state24100 [] cert24100
  · simp
  · decide
def state24122 := stateFrom [21, 3, 10, 0] 9964672 136581640
def cert24122 : SearchTree := .node [(2, .node []), (14, .node []), (22, .node [])]
theorem tree24122 : Closed state24122 := by
  apply closeTree state24122 [] cert24122
  · simp
  · decide
def state24138 := stateFrom [22, 3, 10, 0] 9704576 138938632
def cert24138 : SearchTree := .node [(15, .node []), (21, .node [])]
theorem tree24138 : Closed state24138 := by
  apply closeTree state24138 [] cert24138
  · simp
  · decide
def state24189 := stateFrom [25, 3, 10, 0] 9471104 171966760
def cert24189 : SearchTree := .node [(2, .node []), (5, .node []), (13, .node []), (18, .node [])]
theorem tree24189 : Closed state24189 := by
  apply closeTree state24189 [] cert24189
  · simp
  · decide
def state24223 := stateFrom [27, 3, 10, 0] 9577600 150995016
def cert24223 : SearchTree := .node [(4, .node []), (14, .node []), (16, .node []), (26, .node [])]
theorem tree24223 : Closed state24223 := by
  apply closeTree state24223 [] cert24223
  · simp
  · decide
def state24240 := stateFrom [28, 3, 10, 0] 9704576 436207660
def cert24240 : SearchTree := .node [(13, .node []), (15, .node []), (21, .node [])]
theorem tree24240 : Closed state24240 := by
  apply closeTree state24240 [] cert24240
  · simp
  · decide
def state24260 := stateFrom [29, 3, 10, 0] 9964672 738197530
def cert24260 : SearchTree := .node [(14, .node []), (16, .node []), (22, .node [])]
theorem tree24260 : Closed state24260 := by
  apply closeTree state24260 [] cert24260
  · simp
  · decide
def state24261 := stateFrom [3, 10, 0] 9438336 134217736
def cert24261 : SearchTree := .node [(4, .node [(27, .node [])]), (6, .node [(13, .node []), (16, .node [(29, .node [])]), (29, .node [])]), (8, .hole 0), (9, .hole 1), (11, .hole 2), (12, .hole 3), (14, .hole 4), (15, .hole 5), (16, .hole 6), (17, .hole 7), (18, .hole 8), (19, .hole 9), (21, .hole 10), (22, .hole 11), (24, .node []), (25, .hole 12), (27, .hole 13), (28, .hole 14), (29, .hole 15)]
theorem tree24261 : Closed state24261 := by
  apply closeTree state24261 [state23888, state23909, state23938, state23965, state23978, state24003, state24022, state24057, state24080, state24100, state24122, state24138, state24189, state24223, state24240, state24260] cert24261
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree23888
    · exact tree23909
    · exact tree23938
    · exact tree23965
    · exact tree23978
    · exact tree24003
    · exact tree24022
    · exact tree24057
    · exact tree24080
    · exact tree24100
    · exact tree24122
    · exact tree24138
    · exact tree24189
    · exact tree24223
    · exact tree24240
    · exact tree24260
  · decide
def state24322 := stateFrom [11, 4, 10, 0] 554697794 76023952
def cert24322 : SearchTree := .node [(5, .node [])]
theorem tree24322 : Closed state24322 := by
  apply closeTree state24322 [] cert24322
  · simp
  · decide
def state24345 := stateFrom [12, 4, 10, 0] 286262340 71569680
def cert24345 : SearchTree := .node [(14, .node []), (18, .node [])]
theorem tree24345 : Closed state24345 := by
  apply closeTree state24345 [] cert24345
  · simp
  · decide
def state24363 := stateFrom [13, 4, 10, 0] 152044616 69345808
def cert24363 : SearchTree := .node [(1, .node []), (19, .node []), (28, .node [])]
theorem tree24363 : Closed state24363 := by
  apply closeTree state24363 [] cert24363
  · simp
  · decide
def state24380 := stateFrom [15, 4, 10, 0] 51381344 67667984
def cert24380 : SearchTree := .node [(9, .node []), (14, .node []), (29, .node [])]
theorem tree24380 : Closed state24380 := by
  apply closeTree state24380 [] cert24380
  · simp
  · decide
def state24412 := stateFrom [16, 4, 10, 0] 17826880 67457040
def cert24412 : SearchTree := .node [(1, .node []), (14, .node []), (19, .node []), (25, .node []), (26, .node [])]
theorem tree24412 : Closed state24412 := by
  apply closeTree state24412 [] cert24412
  · simp
  · decide
def state24445 := stateFrom [17, 4, 10, 0] 26215616 67248144
def cert24445 : SearchTree := .node [(11, .node [(14, .node [])]), (14, .node []), (27, .node [])]
theorem tree24445 : Closed state24445 := by
  apply closeTree state24445 [] cert24445
  · simp
  · decide
def state24467 := stateFrom [18, 4, 10, 0] 22021440 67457040
def cert24467 : SearchTree := .node [(12, .node []), (26, .node []), (28, .node [])]
theorem tree24467 : Closed state24467 := by
  apply closeTree state24467 [] cert24467
  · simp
  · decide
def state24489 := stateFrom [19, 4, 10, 0] 19924544 67667984
def cert24489 : SearchTree := .node [(13, .node []), (14, .node []), (25, .node []), (28, .node []), (29, .node [])]
theorem tree24489 : Closed state24489 := by
  apply closeTree state24489 [] cert24489
  · simp
  · decide
def state24505 := stateFrom [21, 4, 10, 0] 18353216 69345808
def cert24505 : SearchTree := .node [(15, .node []), (27, .node [])]
theorem tree24505 : Closed state24505 := by
  apply closeTree state24505 [] cert24505
  · simp
  · decide
def state24546 := stateFrom [25, 4, 10, 0] 17859648 102761008
def cert24546 : SearchTree := .node [(1, .node []), (5, .node []), (14, .node []), (19, .node []), (28, .node [])]
theorem tree24546 : Closed state24546 := by
  apply closeTree state24546 [] cert24546
  · simp
  · decide
def state24558 := stateFrom [26, 4, 10, 0] 17908800 71303440
def cert24558 : SearchTree := .node []
theorem tree24558 : Closed state24558 := by
  apply closeTree state24558 [] cert24558
  · simp
  · decide
def state24579 := stateFrom [27, 4, 10, 0] 17966144 209715352
def cert24579 : SearchTree := .node [(14, .node []), (21, .node [])]
theorem tree24579 : Closed state24579 := by
  apply closeTree state24579 [] cert24579
  · simp
  · decide
def state24595 := stateFrom [29, 4, 10, 0] 18353216 637534258
def cert24595 : SearchTree := .node [(14, .node []), (15, .node []), (23, .node [])]
theorem tree24595 : Closed state24595 := by
  apply closeTree state24595 [] cert24595
  · simp
  · decide
def state24596 := stateFrom [4, 10, 0] 17826880 67108880
def cert24596 : SearchTree := .node [(8, .node [(14, .node []), (18, .node [])]), (9, .node [(3, .node []), (15, .node []), (19, .node [])]), (11, .hole 0), (12, .hole 1), (13, .hole 2), (15, .hole 3), (16, .hole 4), (17, .hole 5), (18, .hole 6), (19, .hole 7), (21, .hole 8), (23, .node []), (25, .hole 9), (26, .hole 10), (27, .hole 11), (29, .hole 12)]
theorem tree24596 : Closed state24596 := by
  apply closeTree state24596 [state24322, state24345, state24363, state24380, state24412, state24445, state24467, state24489, state24505, state24546, state24558, state24579, state24595] cert24596
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree24322
    · exact tree24345
    · exact tree24363
    · exact tree24380
    · exact tree24412
    · exact tree24445
    · exact tree24467
    · exact tree24489
    · exact tree24505
    · exact tree24546
    · exact tree24558
    · exact tree24579
    · exact tree24595
  · decide
def state24679 := stateFrom [12, 6, 10, 0] 336593940 17043520
def cert24679 : SearchTree := .node [(16, .node []), (22, .node [])]
theorem tree24679 : Closed state24679 := by
  apply closeTree state24679 [] cert24679
  · simp
  · decide
end E34C.Sorted30
