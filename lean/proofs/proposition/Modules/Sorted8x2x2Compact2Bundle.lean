import Sorted8x2x2Compact0Bundle

namespace E34C.Sorted8x2x2
set_option maxRecDepth 10000
def state1382 := stateFrom [24, 8, 1, 0] 33554946 16843008
def cert1382 : SearchTree := .node [(2, .node [(3, .node []), (17, .node [(10, .node []), (19, .node []), (26, .node [])]), (19, .node [])]), (10, .hole 0), (17, .node [])]
theorem tree1382 : Closed state1382 := by
  apply closeTree state1382 [state1380] cert1382
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1380
  · decide
def state1383 := stateFrom [8, 1, 0] 33554946 16777472
def cert1383 : SearchTree := .node [(10, .hole 0), (12, .node [(17, .node []), (29, .node [])]), (16, .node [(2, .node [(3, .node [])]), (12, .node [(13, .node [])])]), (24, .hole 1)]
theorem tree1383 : Closed state1383 := by
  apply closeTree state1383 [state1309, state1382] cert1383
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree1309
    · exact tree1382
  · decide
def state1505 := stateFrom [2, 10, 9, 1, 0] 150997250 100664844
def cert1505 : SearchTree := .node [(17, .node [(19, .node []), (24, .node []), (27, .node [])]), (18, .node [(16, .node []), (24, .node []), (27, .node [])])]
theorem tree1505 : Closed state1505 := by
  apply closeTree state1505 [] cert1505
  · simp
  · decide
def state1509 := stateFrom [10, 9, 1, 0] 150997250 100664840
def cert1509 : SearchTree := .node [(2, .hole 0), (17, .node []), (18, .node [])]
theorem tree1509 : Closed state1509 := by
  apply closeTree state1509 [state1505] cert1509
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1505
  · decide
def state1692 := stateFrom [10, 25, 9, 1, 0] 17301770 234950144
def cert1692 : SearchTree := .node [(11, .node []), (27, .node [])]
theorem tree1692 : Closed state1692 := by
  apply closeTree state1692 [] cert1692
  · simp
  · decide
def state1694 := stateFrom [25, 9, 1, 0] 16777474 33620480
def cert1694 : SearchTree := .node [(2, .node [(3, .node []), (17, .node [(11, .node []), (19, .node []), (27, .node [])]), (19, .node [])]), (10, .hole 0), (17, .node [])]
theorem tree1694 : Closed state1694 := by
  apply closeTree state1694 [state1692] cert1694
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1692
  · decide
def state1695 := stateFrom [9, 1, 0] 16777474 33554944
def cert1695 : SearchTree := .node [(10, .hole 0), (12, .node [(10, .node []), (28, .node [])]), (16, .node [(2, .node [(3, .node [])]), (12, .node [(13, .node [])])]), (25, .hole 1)]
theorem tree1695 : Closed state1695 := by
  apply closeTree state1695 [state1509, state1694] cert1695
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree1509
    · exact tree1694
  · decide
def state1856 := stateFrom [3, 26, 10, 1, 0] 167774722 67175436
def cert1856 : SearchTree := .node [(17, .node [(9, .node []), (18, .node []), (25, .node [])]), (18, .node [])]
theorem tree1856 : Closed state1856 := by
  apply closeTree state1856 [] cert1856
  · simp
  · decide
def state1888 := stateFrom [8, 26, 10, 1, 0] 134481926 117507840
def cert1888 : SearchTree := .node [(9, .node []), (25, .node [])]
theorem tree1888 : Closed state1888 := by
  apply closeTree state1888 [] cert1888
  · simp
  · decide
def state1899 := stateFrom [9, 26, 10, 1, 0] 134744074 117507840
def cert1899 : SearchTree := .node [(24, .node [])]
theorem tree1899 : Closed state1899 := by
  apply closeTree state1899 [] cert1899
  · simp
  · decide
def state1900 := stateFrom [17, 26, 10, 1, 0] 134219778 67306496
def cert1900 : SearchTree := .node []
theorem tree1900 : Closed state1900 := by
  apply closeTree state1900 [] cert1900
  · simp
  · decide
def state1901 := stateFrom [26, 10, 1, 0] 134219778 67175424
def cert1901 : SearchTree := .node [(2, .node [(3, .node []), (17, .node [(8, .node []), (19, .node []), (24, .node [])]), (19, .node [])]), (3, .hole 0), (4, .node []), (8, .hole 1), (9, .hole 2), (17, .hole 3)]
theorem tree1901 : Closed state1901 := by
  apply closeTree state1901 [state1856, state1888, state1899, state1900] cert1901
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree1856
    · exact tree1888
    · exact tree1899
    · exact tree1900
  · decide
def state1902 := stateFrom [10, 1, 0] 134219778 67109888
def cert1902 : SearchTree := .node [(16, .node [(2, .node [(3, .node [])]), (3, .node []), (4, .node [])]), (26, .hole 0)]
theorem tree1902 : Closed state1902 := by
  apply closeTree state1902 [state1901] cert1902
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1901
  · decide
def state1905 := stateFrom [1, 0] 2 0
def cert1905 : SearchTree := .node [(2, .hole 0), (4, .hole 1), (8, .hole 2), (9, .hole 3), (10, .hole 4), (16, .node []), (17, .node [])]
theorem tree1905 : Closed state1905 := by
  apply closeTree state1905 [state575, state1247, state1383, state1695, state1902] cert1905
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree575
    · exact tree1247
    · exact tree1383
    · exact tree1695
    · exact tree1902
  · decide
def state1988 := stateFrom [2, 1, 4, 0] 1879048304 14
def cert1988 : SearchTree := .node [(7, .node [(31, .node [])]), (11, .node []), (16, .node []), (17, .node []), (18, .node []), (19, .node []), (31, .node [])]
theorem tree1988 : Closed state1988 := by
  apply closeTree state1988 [] cert1988
  · simp
  · decide
def state2064 := stateFrom [8, 1, 4, 0] 805306416 50332418
def cert2064 : SearchTree := .node [(2, .node []), (10, .node []), (12, .node []), (13, .node [])]
theorem tree2064 : Closed state2064 := by
  apply closeTree state2064 [] cert2064
  · simp
  · decide
def state2105 := stateFrom [9, 1, 4, 0] 805306416 50332418
def cert2105 : SearchTree := .node [(2, .node []), (6, .node []), (10, .node []), (12, .node []), (13, .node []), (20, .node []), (21, .node [])]
theorem tree2105 : Closed state2105 := by
  apply closeTree state2105 [] cert2105
  · simp
  · decide
def state2149 := stateFrom [12, 1, 4, 0] 822083888 3158018
def cert2149 : SearchTree := .node [(16, .node []), (17, .node [])]
theorem tree2149 : Closed state2149 := by
  apply closeTree state2149 [] cert2149
  · simp
  · decide
def state2156 := stateFrom [13, 1, 4, 0] 838861360 3158018
def cert2156 : SearchTree := .node [(16, .node []), (17, .node [])]
theorem tree2156 : Closed state2156 := by
  apply closeTree state2156 [] cert2156
  · simp
  · decide
def state2185 := stateFrom [14, 1, 4, 0] 872416304 12632066
def cert2185 : SearchTree := .node [(11, .node []), (18, .node []), (19, .node [])]
theorem tree2185 : Closed state2185 := by
  apply closeTree state2185 [] cert2185
  · simp
  · decide
def state2211 := stateFrom [16, 1, 4, 0] 806359088 196610
def cert2211 : SearchTree := .node [(2, .node []), (13, .node [(21, .node [])]), (21, .node [])]
theorem tree2211 : Closed state2211 := by
  apply closeTree state2211 [] cert2211
  · simp
  · decide
def state2251 := stateFrom [17, 1, 4, 0] 807411760 196610
def cert2251 : SearchTree := .node [(2, .node []), (10, .node []), (12, .node []), (20, .node [(24, .node [])]), (24, .node [])]
theorem tree2251 : Closed state2251 := by
  apply closeTree state2251 [] cert2251
  · simp
  · decide
end E34C.Sorted8x2x2

namespace E34C.Sorted8x2x2
set_option maxRecDepth 10000
def state2288 := stateFrom [20, 1, 4, 0] 805371952 3158018
def cert2288 : SearchTree := .node [(17, .node [(24, .node []), (25, .node [])]), (24, .node []), (25, .node [])]
theorem tree2288 : Closed state2288 := by
  apply closeTree state2288 [] cert2288
  · simp
  · decide
def state2296 := stateFrom [21, 1, 4, 0] 805437488 3158018
def cert2296 : SearchTree := .node [(16, .node []), (24, .node []), (25, .node [])]
theorem tree2296 : Closed state2296 := by
  apply closeTree state2296 [] cert2296
  · simp
  · decide
def state2301 := stateFrom [24, 1, 4, 0] 806359088 50332418
def cert2301 : SearchTree := .node [(21, .node [])]
theorem tree2301 : Closed state2301 := by
  apply closeTree state2301 [] cert2301
  · simp
  · decide
def state2309 := stateFrom [25, 1, 4, 0] 807411760 50332418
def cert2309 : SearchTree := .node [(12, .node []), (20, .node [])]
theorem tree2309 : Closed state2309 := by
  apply closeTree state2309 [] cert2309
  · simp
  · decide
def state2310 := stateFrom [1, 4, 0] 805306416 2
def cert2310 : SearchTree := .node [(2, .hole 0), (6, .node [(3, .node []), (10, .node []), (11, .node [])]), (8, .hole 1), (9, .hole 2), (10, .node [(3, .node []), (7, .node [])]), (12, .hole 3), (13, .hole 4), (14, .hole 5), (16, .hole 6), (17, .hole 7), (20, .hole 8), (21, .hole 9), (24, .hole 10), (25, .hole 11)]
theorem tree2310 : Closed state2310 := by
  apply closeTree state2310 [state1988, state2064, state2105, state2149, state2156, state2185, state2211, state2251, state2288, state2296, state2301, state2309] cert2310
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1988
    · exact tree2064
    · exact tree2105
    · exact tree2149
    · exact tree2156
    · exact tree2185
    · exact tree2211
    · exact tree2251
    · exact tree2288
    · exact tree2296
    · exact tree2301
    · exact tree2309
  · decide
def state2361 := stateFrom [21, 7, 6, 5, 4, 0] 269287446 3760333032
def cert2361 : SearchTree := .node [(16, .node [(12, .node [])]), (18, .node [(14, .node [])]), (19, .node [(15, .node [])])]
theorem tree2361 : Closed state2361 := by
  apply closeTree state2361 [] cert2361
  · simp
  · decide
def state2381 := stateFrom [22, 7, 6, 5, 4, 0] 269156374 3762569448
def cert2381 : SearchTree := .node [(16, .node [(12, .node [])]), (17, .node [(13, .node [])]), (19, .node [(15, .node [])])]
theorem tree2381 : Closed state2381 := by
  apply closeTree state2381 [] cert2381
  · simp
  · decide
def state2401 := stateFrom [23, 7, 6, 5, 4, 0] 268894230 3767042280
def cert2401 : SearchTree := .node [(16, .node [(12, .node [])]), (17, .node [(13, .node [])]), (18, .node [(14, .node [])])]
theorem tree2401 : Closed state2401 := by
  apply closeTree state2401 [] cert2401
  · simp
  · decide
def state2409 := stateFrom [7, 6, 5, 4, 0] 268435478 3758096616
def cert2409 : SearchTree := .node [(20, .node [(17, .node [(13, .node [])]), (18, .node [(14, .node [])]), (19, .node [(15, .node [])])]), (21, .hole 0), (22, .hole 1), (23, .hole 2)]
theorem tree2409 : Closed state2409 := by
  apply closeTree state2409 [state2361, state2381, state2401] cert2409
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree2361
    · exact tree2381
    · exact tree2401
  · decide
def state2495 := stateFrom [22, 6, 5, 4, 0] 269025302 1615085672
def cert2495 : SearchTree := .node []
theorem tree2495 : Closed state2495 := by
  apply closeTree state2495 [] cert2495
  · simp
  · decide
def state2501 := stateFrom [23, 6, 5, 4, 0] 268828694 1619558504
def cert2501 : SearchTree := .node []
theorem tree2501 : Closed state2501 := by
  apply closeTree state2501 [] cert2501
  · simp
  · decide
def state2502 := stateFrom [24, 6, 5, 4, 0] 274751510 1628442984
def cert2502 : SearchTree := .node []
theorem tree2502 : Closed state2502 := by
  apply closeTree state2502 [] cert2502
  · simp
  · decide
def state2506 := stateFrom [29, 6, 5, 4, 0] 419432726 1644167784
def cert2506 : SearchTree := .node []
theorem tree2506 : Closed state2506 := by
  apply closeTree state2506 [] cert2506
  · simp
  · decide
def state2507 := stateFrom [30, 6, 5, 4, 0] 419432726 1677722728
def cert2507 : SearchTree := .node []
theorem tree2507 : Closed state2507 := by
  apply closeTree state2507 [] cert2507
  · simp
  · decide
def state2508 := stateFrom [31, 6, 5, 4, 0] 369100310 3892316392
def cert2508 : SearchTree := .node []
theorem tree2508 : Closed state2508 := by
  apply closeTree state2508 [] cert2508
  · simp
  · decide
def state2509 := stateFrom [6, 5, 4, 0] 268435478 1610612840
def cert2509 : SearchTree := .node [(7, .hole 0), (9, .node []), (10, .node []), (12, .node []), (13, .node []), (14, .node []), (15, .node []), (20, .node []), (21, .node []), (22, .hole 1), (23, .hole 2), (24, .hole 3), (29, .hole 4), (30, .hole 5), (31, .hole 6)]
theorem tree2509 : Closed state2509 := by
  apply closeTree state2509 [state2409, state2495, state2501, state2502, state2506, state2507, state2508] cert2509
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2409
    · exact tree2495
    · exact tree2501
    · exact tree2502
    · exact tree2506
    · exact tree2507
    · exact tree2508
  · decide
def state2542 := stateFrom [28, 10, 9, 8, 5, 4, 0] 2415919262 1735423840
def cert2542 : SearchTree := .node [(24, .node [(29, .node []), (30, .node [])]), (27, .node [(29, .node []), (30, .node [])]), (29, .node []), (30, .node [])]
theorem tree2542 : Closed state2542 := by
  apply closeTree state2542 [] cert2542
  · simp
  · decide
def state2560 := stateFrom [31, 10, 9, 8, 5, 4, 0] 2415919262 1877012320
def cert2560 : SearchTree := .node [(24, .node [(29, .node []), (30, .node [])]), (27, .node [(29, .node []), (30, .node [])]), (29, .node []), (30, .node [])]
theorem tree2560 : Closed state2560 := by
  apply closeTree state2560 [] cert2560
  · simp
  · decide
def state2561 := stateFrom [10, 9, 8, 5, 4, 0] 2415919262 1728055136
def cert2561 : SearchTree := .node [(28, .hole 0), (31, .hole 1)]
theorem tree2561 : Closed state2561 := by
  apply closeTree state2561 [state2542, state2560] cert2561
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree2542
    · exact tree2560
  · decide
def state2585 := stateFrom [9, 8, 5, 4, 0] 268435474 587203360
def cert2585 : SearchTree := .node [(10, .hole 0), (24, .node []), (25, .node [])]
theorem tree2585 : Closed state2585 := by
  apply closeTree state2585 [state2561] cert2585
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2561
  · decide
def state2603 := stateFrom [8, 5, 4, 0] 268435474 553648416
def cert2603 : SearchTree := .node [(2, .node []), (9, .hole 0), (10, .node []), (12, .node []), (14, .node []), (17, .node []), (24, .node []), (25, .node [])]
theorem tree2603 : Closed state2603 := by
  apply closeTree state2603 [state2585] cert2603
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2585
  · decide
def state2643 := stateFrom [28, 11, 9, 10, 5, 4, 0] 1342177374 2950754208
def cert2643 : SearchTree := .node [(24, .node [(29, .node []), (31, .node [])]), (26, .node [(29, .node []), (31, .node [])]), (29, .node []), (31, .node [])]
theorem tree2643 : Closed state2643 := by
  apply closeTree state2643 [] cert2643
  · simp
  · decide
def state2662 := stateFrom [30, 11, 9, 10, 5, 4, 0] 1342177374 2930818720
def cert2662 : SearchTree := .node [(24, .node [(29, .node []), (31, .node [])]), (26, .node [(29, .node []), (31, .node [])]), (29, .node []), (31, .node [])]
theorem tree2662 : Closed state2662 := by
  apply closeTree state2662 [] cert2662
  · simp
  · decide
def state2663 := stateFrom [11, 9, 10, 5, 4, 0] 1342177374 2919239328
def cert2663 : SearchTree := .node [(28, .hole 0), (30, .hole 1)]
theorem tree2663 : Closed state2663 := by
  apply closeTree state2663 [state2643, state2662] cert2663
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree2643
    · exact tree2662
  · decide
def state2675 := stateFrom [9, 10, 5, 4, 0] 1342177370 2785019552
def cert2675 : SearchTree := .node [(11, .hole 0)]
theorem tree2675 : Closed state2675 := by
  apply closeTree state2675 [state2663] cert2675
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2663
  · decide
def state2712 := stateFrom [10, 5, 4, 0] 1342177362 2751464608
def cert2712 : SearchTree := .node [(3, .node []), (9, .hole 0), (11, .node []), (12, .node []), (14, .node [])]
theorem tree2712 : Closed state2712 := by
  apply closeTree state2712 [state2675] cert2712
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2675
  · decide
def state2783 := stateFrom [29, 12, 5, 4, 0] 285344018 571478560
def cert2783 : SearchTree := .node []
theorem tree2783 : Closed state2783 := by
  apply closeTree state2783 [] cert2783
  · simp
  · decide
end E34C.Sorted8x2x2
