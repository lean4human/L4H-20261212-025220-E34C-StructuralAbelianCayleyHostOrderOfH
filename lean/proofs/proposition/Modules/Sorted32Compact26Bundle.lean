import Sorted32Compact24Bundle

namespace E34C.Sorted32
set_option maxRecDepth 10000
def state16405 := stateFrom [27, 9, 2, 0] 1107296388 142885408
def cert16405 : SearchTree := .node [(6, .node []), (10, .node []), (11, .node []), (16, .node [(20, .node [])]), (20, .node []), (26, .node []), (29, .node [])]
theorem tree16405 : Closed state16405 := by
  apply closeTree state16405 [] cert16405
  · simp
  · decide
def state16427 := stateFrom [28, 9, 2, 0] 1174405316 277357072
def cert16427 : SearchTree := .node [(3, .node []), (11, .node [])]
theorem tree16427 : Closed state16427 := by
  apply closeTree state16427 [] cert16427
  · simp
  · decide
def state16452 := stateFrom [29, 9, 2, 0] 1241514148 546312712
def cert16452 : SearchTree := .node [(11, .node []), (14, .node []), (19, .node []), (24, .node []), (31, .node [])]
theorem tree16452 : Closed state16452 := by
  apply closeTree state16452 [] cert16452
  · simp
  · decide
def state16473 := stateFrom [31, 9, 2, 0] 1644167308 2160068098
def cert16473 : SearchTree := .node [(6, .node [])]
theorem tree16473 : Closed state16473 := by
  apply closeTree state16473 [] cert16473
  · simp
  · decide
def state16474 := stateFrom [9, 2, 0] 1107296388 8389120
def cert16474 : SearchTree := .node [(10, .node [(3, .node []), (17, .node [])]), (12, .node [(11, .node []), (14, .node [(19, .node [])]), (19, .node [])]), (13, .hole 0), (14, .hole 1), (15, .hole 2), (18, .hole 3), (19, .hole 4), (20, .hole 5), (21, .hole 6), (22, .hole 7), (23, .hole 8), (24, .hole 9), (26, .hole 10), (27, .hole 11), (28, .hole 12), (29, .hole 13), (31, .hole 14)]
theorem tree16474 : Closed state16474 := by
  apply closeTree state16474 [state16057, state16078, state16108, state16174, state16204, state16222, state16249, state16264, state16293, state16325, state16349, state16405, state16427, state16452, state16473] cert16474
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree16057
    · exact tree16078
    · exact tree16108
    · exact tree16174
    · exact tree16204
    · exact tree16222
    · exact tree16249
    · exact tree16264
    · exact tree16293
    · exact tree16325
    · exact tree16349
    · exact tree16405
    · exact tree16427
    · exact tree16452
    · exact tree16473
  · decide
def state16525 := stateFrom [14, 10, 2, 0] 1091571972 272909328
def cert16525 : SearchTree := .node [(16, .node [])]
theorem tree16525 : Closed state16525 := by
  apply closeTree state16525 [] cert16525
  · simp
  · decide
def state16547 := stateFrom [15, 10, 2, 0] 1091051780 138576928
def cert16547 : SearchTree := .node [(7, .node []), (18, .node []), (23, .node []), (31, .node [])]
theorem tree16547 : Closed state16547 := by
  apply closeTree state16547 [] cert16547
  · simp
  · decide
def state16558 := stateFrom [16, 10, 2, 0] 1090797828 71369792
def cert16558 : SearchTree := .node [(12, .node []), (28, .node [])]
theorem tree16558 : Closed state16558 := by
  apply closeTree state16558 [] cert16558
  · simp
  · decide
def state16582 := stateFrom [20, 10, 2, 0] 1090797828 5248000
def cert16582 : SearchTree := .node [(12, .node [(28, .node [])]), (28, .node [])]
theorem tree16582 : Closed state16582 := by
  apply closeTree state16582 [] cert16582
  · simp
  · decide
def state16629 := stateFrom [9, 26, 10, 2, 0] 3238166790 113313472
def cert16629 : SearchTree := .node [(11, .node [(15, .node [(16, .node [])])])]
theorem tree16629 : Closed state16629 := by
  apply closeTree state16629 [] cert16629
  · simp
  · decide
def state16641 := stateFrom [15, 26, 10, 2, 0] 1226836260 72066112
def cert16641 : SearchTree := .node []
theorem tree16641 : Closed state16641 := by
  apply closeTree state16641 [] cert16641
  · simp
  · decide
def state16642 := stateFrom [18, 26, 10, 2, 0] 1090519300 71648320
def cert16642 : SearchTree := .node []
theorem tree16642 : Closed state16642 := by
  apply closeTree state16642 [] cert16642
  · simp
  · decide
def state16643 := stateFrom [28, 26, 10, 2, 0] 1090797828 339805264
def cert16643 : SearchTree := .node []
theorem tree16643 : Closed state16643 := by
  apply closeTree state16643 [] cert16643
  · simp
  · decide
def state16644 := stateFrom [26, 10, 2, 0] 1090519300 71369792
def cert16644 : SearchTree := .node [(1, .node [(3, .node [(7, .node [(16, .node [])])])]), (3, .node []), (7, .node []), (9, .hole 0), (11, .node []), (12, .node []), (15, .hole 1), (18, .hole 2), (28, .hole 3)]
theorem tree16644 : Closed state16644 := by
  apply closeTree state16644 [state16629, state16641, state16642, state16643] cert16644
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree16629
    · exact tree16641
    · exact tree16642
    · exact tree16643
  · decide
def state16654 := stateFrom [28, 10, 2, 0] 1157628228 272909328
def cert16654 : SearchTree := .node [(12, .node []), (16, .node [])]
theorem tree16654 : Closed state16654 := by
  apply closeTree state16654 [] cert16654
  · simp
  · decide
def state16655 := stateFrom [10, 2, 0] 1090519300 4195328
def cert16655 : SearchTree := .node [(11, .node [(3, .node []), (18, .node []), (19, .node [])]), (13, .node [(12, .node []), (15, .node []), (18, .node [])]), (14, .hole 0), (15, .hole 1), (16, .hole 2), (20, .hole 3), (26, .hole 4), (28, .hole 5)]
theorem tree16655 : Closed state16655 := by
  apply closeTree state16655 [state16525, state16547, state16558, state16582, state16644, state16654] cert16655
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree16525
    · exact tree16547
    · exact tree16558
    · exact tree16582
    · exact tree16644
    · exact tree16654
  · decide
def state16735 := stateFrom [15, 11, 2, 0] 1082663428 270698512
def cert16735 : SearchTree := .node [(17, .node []), (24, .node [])]
theorem tree16735 : Closed state16735 := by
  apply closeTree state16735 [] cert16735
  · simp
  · decide
def state16762 := stateFrom [16, 11, 2, 0] 1082409476 136382496
def cert16762 : SearchTree := .node [(7, .node []), (13, .node []), (29, .node [])]
theorem tree16762 : Closed state16762 := by
  apply closeTree state16762 [] cert16762
  · simp
  · decide
def state16791 := stateFrom [18, 11, 2, 0] 1082196484 35932288
def cert16791 : SearchTree := .node [(13, .node []), (20, .node []), (27, .node [])]
theorem tree16791 : Closed state16791 := by
  apply closeTree state16791 [] cert16791
  · simp
  · decide
def state16825 := stateFrom [19, 11, 2, 0] 1082294788 19409152
def cert16825 : SearchTree := .node [(10, .node []), (13, .node []), (21, .node []), (26, .node []), (28, .node [])]
theorem tree16825 : Closed state16825 := by
  apply closeTree state16825 [] cert16825
  · simp
  · decide
def state16851 := stateFrom [21, 11, 2, 0] 1082663428 6294528
def cert16851 : SearchTree := .node [(12, .node [])]
theorem tree16851 : Closed state16851 := by
  apply closeTree state16851 [] cert16851
  · simp
  · decide
def state16884 := stateFrom [22, 11, 2, 0] 1083183620 6294528
def cert16884 : SearchTree := .node [(10, .node []), (13, .node []), (24, .node []), (31, .node [])]
theorem tree16884 : Closed state16884 := by
  apply closeTree state16884 [] cert16884
  · simp
  · decide
def state16908 := stateFrom [24, 11, 2, 0] 1086326276 19409152
def cert16908 : SearchTree := .node [(1, .node [])]
theorem tree16908 : Closed state16908 := by
  apply closeTree state16908 [] cert16908
  · simp
  · decide
def state16962 := stateFrom [25, 11, 2, 0] 1082130948 35932288
def cert16962 : SearchTree := .node [(6, .node []), (10, .node []), (13, .node []), (16, .node [(20, .node [])]), (20, .node []), (26, .node []), (27, .node [])]
theorem tree16962 : Closed state16962 := by
  apply closeTree state16962 [] cert16962
  · simp
  · decide
def state16984 := stateFrom [26, 11, 2, 0] 1098908420 69371968
def cert16984 : SearchTree := .node [(3, .node []), (18, .node []), (19, .node [])]
theorem tree16984 : Closed state16984 := by
  apply closeTree state16984 [] cert16984
  · simp
  · decide
def state17055 := stateFrom [30, 20, 18, 27, 11, 2, 0] 1115685508 947747896
def cert17055 : SearchTree := .node [(5, .node [(21, .node [(12, .node [(14, .node [])]), (14, .node [])])]), (21, .node []), (28, .node [])]
theorem tree17055 : Closed state17055 := by
  apply closeTree state17055 [] cert17055
  · simp
  · decide
def state17057 := stateFrom [20, 18, 27, 11, 2, 0] 1115685508 137713696
def cert17057 : SearchTree := .node [(7, .node [(5, .node []), (14, .node [])]), (23, .node [(14, .node []), (21, .node [])]), (30, .hole 0)]
theorem tree17057 : Closed state17057 := by
  apply closeTree state17057 [state17055] cert17057
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree17055
  · decide
def state17062 := stateFrom [18, 27, 11, 2, 0] 1115685508 136661024
def cert17062 : SearchTree := .node [(20, .hole 0)]
theorem tree17062 : Closed state17062 := by
  apply closeTree state17062 [state17057] cert17062
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree17057
  · decide
end E34C.Sorted32

namespace E34C.Sorted32
set_option maxRecDepth 10000
def state17079 := stateFrom [27, 11, 2, 0] 1115685508 136382496
def cert17079 : SearchTree := .node [(3, .node []), (13, .node []), (18, .hole 0), (19, .node []), (20, .node []), (29, .node [])]
theorem tree17079 : Closed state17079 := by
  apply closeTree state17079 [state17062] cert17079
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree17062
  · decide
def state17102 := stateFrom [28, 11, 2, 0] 1149239876 270698512
def cert17102 : SearchTree := .node [(5, .node []), (19, .node [])]
theorem tree17102 : Closed state17102 := by
  apply closeTree state17102 [] cert17102
  · simp
  · decide
def state17147 := stateFrom [29, 11, 2, 0] 1216348708 539248648
def cert17147 : SearchTree := .node [(6, .node [(13, .node [(23, .node [])])]), (13, .node [(20, .node [(23, .node [(14, .node [])])])]), (20, .node [])]
theorem tree17147 : Closed state17147 := by
  apply closeTree state17147 [] cert17147
  · simp
  · decide
def state17169 := stateFrom [31, 11, 2, 0] 1619001868 2150635522
def cert17169 : SearchTree := .node [(8, .node []), (28, .node [])]
theorem tree17169 : Closed state17169 := by
  apply closeTree state17169 [] cert17169
  · simp
  · decide
def state17170 := stateFrom [11, 2, 0] 1082130948 2099200
def cert17170 : SearchTree := .node [(12, .node [(3, .node []), (20, .node []), (21, .node [])]), (14, .node [(5, .node []), (13, .node []), (31, .node [])]), (15, .hole 0), (16, .hole 1), (18, .hole 2), (19, .hole 3), (21, .hole 4), (22, .hole 5), (24, .hole 6), (25, .hole 7), (26, .hole 8), (27, .hole 9), (28, .hole 10), (29, .hole 11), (31, .hole 12)]
theorem tree17170 : Closed state17170 := by
  apply closeTree state17170 [state16735, state16762, state16791, state16825, state16851, state16884, state16908, state16962, state16984, state17079, state17102, state17147, state17169] cert17170
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree16735
    · exact tree16762
    · exact tree16791
    · exact tree16825
    · exact tree16851
    · exact tree16884
    · exact tree16908
    · exact tree16962
    · exact tree16984
    · exact tree17079
    · exact tree17102
    · exact tree17147
    · exact tree17169
  · decide
def state17223 := stateFrom [16, 12, 2, 0] 1078215684 269553680
def cert17223 : SearchTree := .node [(26, .node [])]
theorem tree17223 : Closed state17223 := by
  apply closeTree state17223 [] cert17223
  · simp
  · decide
def state17254 := stateFrom [18, 12, 2, 0] 1078002692 68440128
def cert17254 : SearchTree := .node [(8, .node []), (14, .node []), (15, .node []), (20, .node [(28, .node [])]), (28, .node [])]
theorem tree17254 : Closed state17254 := by
  apply closeTree state17254 [] cert17254
  · simp
  · decide
def state17261 := stateFrom [20, 12, 2, 0] 1078215684 17830144
def cert17261 : SearchTree := .node []
theorem tree17261 : Closed state17261 := by
  apply closeTree state17261 [] cert17261
  · simp
  · decide
def state17326 := stateFrom [9, 24, 12, 2, 0] 1614971916 59773824
def cert17326 : SearchTree := .node [(14, .node [])]
theorem tree17326 : Closed state17326 := by
  apply closeTree state17326 [] cert17326
  · simp
  · decide
def state17333 := stateFrom [11, 24, 12, 2, 0] 3225953286 28318464
def cert17333 : SearchTree := .node []
theorem tree17333 : Closed state17333 := by
  apply closeTree state17333 [] cert17333
  · simp
  · decide
def state17346 := stateFrom [14, 24, 12, 2, 0] 1077937156 18108672
def cert17346 : SearchTree := .node [(18, .node [])]
theorem tree17346 : Closed state17346 := by
  apply closeTree state17346 [] cert17346
  · simp
  · decide
def state17348 := stateFrom [18, 24, 12, 2, 0] 1145046084 18174208
def cert17348 : SearchTree := .node []
theorem tree17348 : Closed state17348 := by
  apply closeTree state17348 [] cert17348
  · simp
  · decide
def state17349 := stateFrom [26, 24, 12, 2, 0] 1078215684 84939072
def cert17349 : SearchTree := .node []
theorem tree17349 : Closed state17349 := by
  apply closeTree state17349 [] cert17349
  · simp
  · decide
def state17350 := stateFrom [24, 12, 2, 0] 1077937156 17830144
def cert17350 : SearchTree := .node [(1, .node [(3, .node [(9, .node [(20, .node [])])])]), (3, .node [(14, .node [])]), (8, .node [(26, .node [])]), (9, .hole 0), (11, .hole 1), (14, .hole 2), (18, .hole 3), (26, .hole 4)]
theorem tree17350 : Closed state17350 := by
  apply closeTree state17350 [state17326, state17333, state17346, state17348, state17349] cert17350
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree17326
    · exact tree17333
    · exact tree17346
    · exact tree17348
    · exact tree17349
  · decide
def state17359 := stateFrom [26, 12, 2, 0] 1094714628 68440128
def cert17359 : SearchTree := .node [(16, .node []), (28, .node [])]
theorem tree17359 : Closed state17359 := by
  apply closeTree state17359 [] cert17359
  · simp
  · decide
def state17381 := stateFrom [28, 12, 2, 0] 1145046084 269553680
def cert17381 : SearchTree := .node [(18, .node [(20, .node [])]), (20, .node [])]
theorem tree17381 : Closed state17381 := by
  apply closeTree state17381 [] cert17381
  · simp
  · decide
def state17382 := stateFrom [12, 2, 0] 1077937156 1052672
def cert17382 : SearchTree := .node [(13, .node [(3, .node [])]), (15, .node [(14, .node []), (17, .node []), (25, .node []), (28, .node []), (31, .node [])]), (16, .hole 0), (18, .hole 1), (20, .hole 2), (24, .hole 3), (26, .hole 4), (28, .hole 5)]
theorem tree17382 : Closed state17382 := by
  apply closeTree state17382 [state17223, state17254, state17261, state17350, state17359, state17381] cert17382
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree17223
    · exact tree17254
    · exact tree17261
    · exact tree17350
    · exact tree17359
    · exact tree17381
  · decide
def state17417 := stateFrom [25, 14, 13, 2, 0] 1076893700 2190238338
def cert17417 : SearchTree := .node []
theorem tree17417 : Closed state17417 := by
  apply closeTree state17417 [] cert17417
  · simp
  · decide
def state17419 := stateFrom [14, 13, 2, 0] 1076893700 2148294658
def cert17419 : SearchTree := .node [(3, .node [(25, .node [(10, .node [(31, .node [])]), (20, .node []), (21, .node [(9, .node []), (31, .node [])])])]), (25, .hole 0)]
theorem tree17419 : Closed state17419 := by
  apply closeTree state17419 [state17417] cert17419
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree17417
  · decide
def state17468 := stateFrom [18, 13, 2, 0] 1075906564 135028768
def cert17468 : SearchTree := .node [(7, .node []), (15, .node []), (20, .node [(29, .node [])]), (24, .node []), (29, .node [])]
theorem tree17468 : Closed state17468 := by
  apply closeTree state17468 [] cert17468
  · simp
  · decide
def state17518 := stateFrom [20, 13, 2, 0] 1076119556 35139712
def cert17518 : SearchTree := .node [(9, .node []), (22, .node []), (24, .node []), (29, .node []), (31, .node [])]
theorem tree17518 : Closed state17518 := by
  apply closeTree state17518 [] cert17518
  · simp
  · decide
def state17545 := stateFrom [22, 13, 2, 0] 1076893700 13116928
def cert17545 : SearchTree := .node [(1, .node []), (24, .node [])]
theorem tree17545 : Closed state17545 := by
  apply closeTree state17545 [] cert17545
  · simp
  · decide
def state17610 := stateFrom [19, 23, 13, 2, 0] 1411385428 13280768
def cert17610 : SearchTree := .node []
theorem tree17610 : Closed state17610 := by
  apply closeTree state17610 [] cert17610
  · simp
  · decide
def state17631 := stateFrom [24, 23, 13, 2, 0] 3223324678 29894400
def cert17631 : SearchTree := .node [(25, .node [(20, .node [(19, .node [])]), (31, .node [(10, .node [])])])]
theorem tree17631 : Closed state17631 := by
  apply closeTree state17631 [] cert17631
  · simp
  · decide
def state17636 := stateFrom [25, 23, 13, 2, 0] 1076893700 46671488
def cert17636 : SearchTree := .node []
theorem tree17636 : Closed state17636 := by
  apply closeTree state17636 [] cert17636
  · simp
  · decide
def state17638 := stateFrom [28, 23, 13, 2, 0] 1210222628 348661328
def cert17638 : SearchTree := .node []
theorem tree17638 : Closed state17638 := by
  apply closeTree state17638 [] cert17638
  · simp
  · decide
def state17641 := stateFrom [23, 13, 2, 0] 1075841028 13116928
def cert17641 : SearchTree := .node [(6, .node []), (8, .node []), (12, .node []), (15, .node []), (17, .node [(19, .node [(26, .node [])])]), (18, .node []), (19, .hole 0), (24, .hole 1), (25, .hole 2), (28, .hole 3)]
theorem tree17641 : Closed state17641 := by
  apply closeTree state17641 [state17610, state17631, state17636, state17638] cert17641
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree17610
    · exact tree17631
    · exact tree17636
    · exact tree17638
  · decide
def state17679 := stateFrom [25, 13, 2, 0] 1084230148 35139712
def cert17679 : SearchTree := .node [(3, .node []), (14, .node []), (15, .node []), (24, .node []), (27, .node [])]
theorem tree17679 : Closed state17679 := by
  apply closeTree state17679 [] cert17679
  · simp
  · decide
def state17713 := stateFrom [26, 13, 2, 0] 1092618500 67641408
def cert17713 : SearchTree := .node [(5, .node []), (15, .node []), (18, .node []), (28, .node [])]
theorem tree17713 : Closed state17713 := by
  apply closeTree state17713 [] cert17713
  · simp
  · decide
end E34C.Sorted32
