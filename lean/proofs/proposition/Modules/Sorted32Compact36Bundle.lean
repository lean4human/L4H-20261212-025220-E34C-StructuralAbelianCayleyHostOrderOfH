import Sorted32Compact34Bundle

namespace E34C.Sorted32
set_option maxRecDepth 10000
def state23112 := stateFrom [21, 1, 8, 0] 50864512 2150635522
def cert23112 : SearchTree := .node [(14, .node []), (26, .node []), (28, .node [])]
theorem tree23112 : Closed state23112 := by
  apply closeTree state23112 [] cert23112
  · simp
  · decide
def state23139 := stateFrom [22, 1, 8, 0] 50610560 2153778178
def cert23139 : SearchTree := .node [(4, .node []), (5, .node []), (19, .node []), (29, .node []), (30, .node [])]
theorem tree23139 : Closed state23139 := by
  apply closeTree state23139 [] cert23139
  · simp
  · decide
def state23176 := stateFrom [23, 1, 8, 0] 50495872 2160068098
def cert23176 : SearchTree := .node [(6, .node []), (9, .node []), (18, .node []), (26, .node []), (31, .node [])]
theorem tree23176 : Closed state23176 := by
  apply closeTree state23176 [] cert23176
  · simp
  · decide
def state23208 := stateFrom [27, 1, 8, 0] 50864512 2348810338
def cert23208 : SearchTree := .node [(9, .node []), (14, .node []), (20, .node [])]
theorem tree23208 : Closed state23208 := by
  apply closeTree state23208 [] cert23208
  · simp
  · decide
def state23237 := stateFrom [28, 1, 8, 0] 51384704 2550136882
def cert23237 : SearchTree := .node [(4, .node []), (9, .node []), (13, .node []), (21, .node [])]
theorem tree23237 : Closed state23237 := by
  apply closeTree state23237 [] cert23237
  · simp
  · decide
def state23260 := stateFrom [29, 1, 8, 0] 52431232 2952790042
def cert23260 : SearchTree := .node [(12, .node []), (18, .node []), (22, .node [])]
theorem tree23260 : Closed state23260 := by
  apply closeTree state23260 [] cert23260
  · simp
  · decide
def state23290 := stateFrom [31, 1, 8, 0] 58721152 3221225478
def cert23290 : SearchTree := .node []
theorem tree23290 : Closed state23290 := by
  apply closeTree state23290 [] cert23290
  · simp
  · decide
def state23291 := stateFrom [1, 8, 0] 50332032 2147483650
def cert23291 : SearchTree := .node [(2, .node [(9, .node []), (10, .node []), (18, .node []), (20, .node []), (27, .node [])]), (3, .hole 0), (5, .hole 1), (6, .hole 2), (10, .hole 3), (11, .hole 4), (12, .hole 5), (13, .hole 6), (14, .hole 7), (15, .hole 8), (16, .hole 9), (17, .hole 10), (18, .hole 11), (19, .hole 12), (21, .hole 13), (22, .hole 14), (23, .hole 15), (27, .hole 16), (28, .hole 17), (29, .hole 18), (30, .node [(23, .node [])]), (31, .hole 19)]
theorem tree23291 : Closed state23291 := by
  apply closeTree state23291 [state22651, state22673, state22693, state22722, state22762, state22791, state22815, state22838, state22936, state22993, state23032, state23054, state23088, state23112, state23139, state23176, state23208, state23237, state23260, state23290] cert23291
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree22651
    · exact tree22673
    · exact tree22693
    · exact tree22722
    · exact tree22762
    · exact tree22791
    · exact tree22815
    · exact tree22838
    · exact tree22936
    · exact tree22993
    · exact tree23032
    · exact tree23054
    · exact tree23088
    · exact tree23112
    · exact tree23139
    · exact tree23176
    · exact tree23208
    · exact tree23237
    · exact tree23260
    · exact tree23290
  · decide
def state23388 := stateFrom [9, 2, 8, 0] 2231370050 1115685508
def cert23388 : SearchTree := .node [(3, .node []), (10, .node []), (15, .node [])]
theorem tree23388 : Closed state23388 := by
  apply closeTree state23388 [] cert23388
  · simp
  · decide
def state23406 := stateFrom [11, 2, 8, 0] 620757320 1084230148
def cert23406 : SearchTree := .node [(10, .node []), (19, .node []), (28, .node []), (31, .node [])]
theorem tree23406 : Closed state23406 := by
  apply closeTree state23406 [] cert23406
  · simp
  · decide
def state23416 := stateFrom [12, 2, 8, 0] 352321872 1078989828
def cert23416 : SearchTree := .node [(18, .node []), (20, .node []), (30, .node [])]
theorem tree23416 : Closed state23416 := by
  apply closeTree state23416 [] cert23416
  · simp
  · decide
def state23446 := stateFrom [13, 2, 8, 0] 218104160 1076373508
def cert23446 : SearchTree := .node [(7, .node []), (10, .node []), (18, .node []), (29, .node [])]
theorem tree23446 : Closed state23446 := by
  apply closeTree state23446 [] cert23446
  · simp
  · decide
def state23467 := stateFrom [14, 2, 8, 0] 83886400 1075073028
def cert23467 : SearchTree := .node [(10, .node [(18, .node [])]), (15, .node []), (18, .node []), (30, .node [])]
theorem tree23467 : Closed state23467 := by
  apply closeTree state23467 [] cert23467
  · simp
  · decide
def state23488 := stateFrom [15, 2, 8, 0] 117440960 1074438148
def cert23488 : SearchTree := .node [(9, .node []), (22, .node []), (27, .node [])]
theorem tree23488 : Closed state23488 := by
  apply closeTree state23488 [] cert23488
  · simp
  · decide
def state23550 := stateFrom [15, 16, 2, 8, 0] 2231902530 1107804292
def cert23550 : SearchTree := .node []
theorem tree23550 : Closed state23550 := by
  apply closeTree state23550 [] cert23550
  · simp
  · decide
def state23551 := stateFrom [22, 16, 2, 8, 0] 84939072 1078281220
def cert23551 : SearchTree := .node []
theorem tree23551 : Closed state23551 := by
  apply closeTree state23551 [] cert23551
  · simp
  · decide
def state23552 := stateFrom [16, 2, 8, 0] 83886400 1074085892
def cert23552 : SearchTree := .node [(9, .node []), (10, .node [(13, .node [(3, .node [])]), (22, .node [(6, .node []), (12, .node [])])]), (13, .node []), (15, .hole 0), (22, .hole 1)]
theorem tree23552 : Closed state23552 := by
  apply closeTree state23552 [state23550, state23551] cert23552
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree23550
    · exact tree23551
  · decide
def state23560 := stateFrom [18, 2, 8, 0] 88081728 1074085892
def cert23560 : SearchTree := .node [(12, .node []), (28, .node [])]
theorem tree23560 : Closed state23560 := by
  apply closeTree state23560 [] cert23560
  · simp
  · decide
def state23567 := stateFrom [22, 2, 8, 0] 84164928 1078989828
def cert23567 : SearchTree := .node [(28, .node []), (30, .node [])]
theorem tree23567 : Closed state23567 := by
  apply closeTree state23567 [] cert23567
  · simp
  · decide
def state23588 := stateFrom [30, 2, 8, 0] 88081728 1342177300
def cert23588 : SearchTree := .node [(12, .node [(20, .node [])]), (20, .node [])]
theorem tree23588 : Closed state23588 := by
  apply closeTree state23588 [] cert23588
  · simp
  · decide
def state23589 := stateFrom [2, 8, 0] 83886400 1073741828
def cert23589 : SearchTree := .node [(3, .node [(7, .node []), (9, .node []), (29, .node [])]), (7, .node [(3, .node []), (10, .node []), (15, .node [])]), (9, .hole 0), (11, .hole 1), (12, .hole 2), (13, .hole 3), (14, .hole 4), (15, .hole 5), (16, .hole 6), (18, .hole 7), (22, .hole 8), (30, .hole 9)]
theorem tree23589 : Closed state23589 := by
  apply closeTree state23589 [state23388, state23406, state23416, state23446, state23467, state23488, state23552, state23560, state23567, state23588] cert23589
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree23388
    · exact tree23406
    · exact tree23416
    · exact tree23446
    · exact tree23467
    · exact tree23488
    · exact tree23552
    · exact tree23560
    · exact tree23567
    · exact tree23588
  · decide
def state23667 := stateFrom [7, 3, 8, 0] 2298478882 838860952
def cert23667 : SearchTree := .node [(2, .node []), (12, .node [])]
theorem tree23667 : Closed state23667 := by
  apply closeTree state23667 [] cert23667
  · simp
  · decide
def state23710 := stateFrom [9, 3, 8, 0] 2298478882 612368968
def cert23710 : SearchTree := .node [(2, .node []), (4, .node []), (10, .node []), (11, .node []), (22, .node [])]
theorem tree23710 : Closed state23710 := by
  apply closeTree state23710 [] cert23710
  · simp
  · decide
def state23739 := stateFrom [10, 3, 8, 0] 1224737060 574620808
def cert23739 : SearchTree := .node [(11, .node []), (15, .node []), (18, .node [])]
theorem tree23739 : Closed state23739 := by
  apply closeTree state23739 [] cert23739
  · simp
  · decide
def state23770 := stateFrom [12, 3, 8, 0] 419430704 546312712
def cert23770 : SearchTree := .node [(7, .node []), (11, .node []), (17, .node []), (20, .node []), (31, .node [])]
theorem tree23770 : Closed state23770 := by
  apply closeTree state23770 [] cert23770
  · simp
  · decide
def state23831 := stateFrom [19, 13, 3, 8, 0] 218169696 543697928
def cert23831 : SearchTree := .node []
theorem tree23831 : Closed state23831 := by
  apply closeTree state23831 [] cert23831
  · simp
  · decide
def state23842 := stateFrom [20, 13, 3, 8, 0] 184713632 542651400
def cert23842 : SearchTree := .node [(28, .node [])]
theorem tree23842 : Closed state23842 := by
  apply closeTree state23842 [] cert23842
  · simp
  · decide
def state23846 := stateFrom [21, 13, 3, 8, 0] 151273760 543697928
def cert23846 : SearchTree := .node []
theorem tree23846 : Closed state23846 := by
  apply closeTree state23846 [] cert23846
  · simp
  · decide
def state23848 := stateFrom [28, 13, 3, 8, 0] 184713632 811086872
def cert23848 : SearchTree := .node []
theorem tree23848 : Closed state23848 := by
  apply closeTree state23848 [] cert23848
  · simp
  · decide
def state23851 := stateFrom [29, 13, 3, 8, 0] 218169696 543697928
def cert23851 : SearchTree := .node []
theorem tree23851 : Closed state23851 := by
  apply closeTree state23851 [] cert23851
  · simp
  · decide
def state23852 := stateFrom [30, 13, 3, 8, 0] 151159072 1615340556
def cert23852 : SearchTree := .node []
theorem tree23852 : Closed state23852 := by
  apply closeTree state23852 [] cert23852
  · simp
  · decide
def state23853 := stateFrom [31, 13, 3, 8, 0] 419709232 2697471498
def cert23853 : SearchTree := .node []
theorem tree23853 : Closed state23853 := by
  apply closeTree state23853 [] cert23853
  · simp
  · decide
end E34C.Sorted32

namespace E34C.Sorted32
set_option maxRecDepth 10000
def state23854 := stateFrom [13, 3, 8, 0] 150995232 541598728
def cert23854 : SearchTree := .node [(1, .node []), (11, .node []), (15, .node []), (17, .node [(21, .node []), (31, .node [])]), (18, .node [(30, .node [])]), (19, .hole 0), (20, .hole 1), (21, .hole 2), (28, .hole 3), (29, .hole 4), (30, .hole 5), (31, .hole 6)]
theorem tree23854 : Closed state23854 := by
  apply closeTree state23854 [state23831, state23842, state23846, state23848, state23851, state23852, state23853] cert23854
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree23831
    · exact tree23842
    · exact tree23846
    · exact tree23848
    · exact tree23851
    · exact tree23852
    · exact tree23853
  · decide
def state23877 := stateFrom [14, 3, 8, 0] 218104160 539248648
def cert23877 : SearchTree := .node [(9, .node []), (19, .node []), (22, .node []), (30, .node [])]
theorem tree23877 : Closed state23877 := by
  apply closeTree state23877 [] cert23877
  · simp
  · decide
def state23900 := stateFrom [15, 3, 8, 0] 184549792 538087432
def cert23900 : SearchTree := .node [(10, .node []), (28, .node [])]
theorem tree23900 : Closed state23900 := by
  apply closeTree state23900 [] cert23900
  · simp
  · decide
def state23952 := stateFrom [30, 16, 3, 8, 0] 151273760 1615406092
def cert23952 : SearchTree := .node []
theorem tree23952 : Closed state23952 := by
  apply closeTree state23952 [] cert23952
  · simp
  · decide
def state23954 := stateFrom [16, 3, 8, 0] 150995232 537468936
def cert23954 : SearchTree := .node [(4, .node []), (7, .node []), (11, .node []), (14, .node []), (18, .node []), (20, .node []), (21, .node []), (23, .node []), (30, .hole 0)]
theorem tree23954 : Closed state23954 := by
  apply closeTree state23954 [state23952] cert23954
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree23952
  · decide
def state23988 := stateFrom [17, 3, 8, 0] 159384352 537313288
def cert23988 : SearchTree := .node [(12, .node []), (22, .node [(30, .node [(19, .node [])])]), (26, .node []), (30, .node [])]
theorem tree23988 : Closed state23988 := by
  apply closeTree state23988 [] cert23988
  · simp
  · decide
def state24005 := stateFrom [18, 3, 8, 0] 155190560 537313288
def cert24005 : SearchTree := .node [(11, .node []), (23, .node []), (26, .node []), (28, .node [])]
theorem tree24005 : Closed state24005 := by
  apply closeTree state24005 [] cert24005
  · simp
  · decide
def state24040 := stateFrom [19, 3, 8, 0] 153094432 537468936
def cert24040 : SearchTree := .node [(7, .node []), (14, .node []), (15, .node []), (23, .node []), (30, .node []), (31, .node [])]
theorem tree24040 : Closed state24040 := by
  apply closeTree state24040 [] cert24040
  · simp
  · decide
def state24074 := stateFrom [21, 3, 8, 0] 151527712 539248648
def cert24074 : SearchTree := .node [(2, .node []), (11, .node []), (26, .node []), (29, .node []), (30, .node [])]
theorem tree24074 : Closed state24074 := by
  apply closeTree state24074 [] cert24074
  · simp
  · decide
def state24091 := stateFrom [22, 3, 8, 0] 151273760 541598728
def cert24091 : SearchTree := .node [(17, .node []), (30, .node [])]
theorem tree24091 : Closed state24091 := by
  apply closeTree state24091 [] cert24091
  · simp
  · decide
def state24110 := stateFrom [23, 3, 8, 0] 151159072 546312712
def cert24110 : SearchTree := .node [(18, .node []), (28, .node []), (30, .node [])]
theorem tree24110 : Closed state24110 := by
  apply closeTree state24110 [] cert24110
  · simp
  · decide
def state24138 := stateFrom [25, 3, 8, 0] 151159072 574620808
def cert24138 : SearchTree := .node [(1, .node []), (20, .node []), (30, .node [])]
theorem tree24138 : Closed state24138 := by
  apply closeTree state24138 [] cert24138
  · simp
  · decide
def state24154 := stateFrom [26, 3, 8, 0] 151273760 612368968
def cert24154 : SearchTree := .node [(21, .node []), (30, .node []), (31, .node [])]
theorem tree24154 : Closed state24154 := by
  apply closeTree state24154 [] cert24154
  · simp
  · decide
def state24179 := stateFrom [28, 3, 8, 0] 152047904 838860952
def cert24179 : SearchTree := .node [(4, .node []), (11, .node []), (15, .node []), (23, .node [])]
theorem tree24179 : Closed state24179 := by
  apply closeTree state24179 [] cert24179
  · simp
  · decide
def state24217 := stateFrom [31, 3, 8, 0] 159384352 2952790042
def cert24217 : SearchTree := .node [(12, .node []), (22, .node []), (26, .node [])]
theorem tree24217 : Closed state24217 := by
  apply closeTree state24217 [] cert24217
  · simp
  · decide
def state24218 := stateFrom [3, 8, 0] 150995232 536870920
def cert24218 : SearchTree := .node [(6, .node [(1, .node []), (4, .node []), (11, .node []), (14, .node []), (22, .node [])]), (7, .hole 0), (9, .hole 1), (10, .hole 2), (12, .hole 3), (13, .hole 4), (14, .hole 5), (15, .hole 6), (16, .hole 7), (17, .hole 8), (18, .hole 9), (19, .hole 10), (21, .hole 11), (22, .hole 12), (23, .hole 13), (25, .hole 14), (26, .hole 15), (28, .hole 16), (29, .node []), (31, .hole 17)]
theorem tree24218 : Closed state24218 := by
  apply closeTree state24218 [state23667, state23710, state23739, state23770, state23854, state23877, state23900, state23954, state23988, state24005, state24040, state24074, state24091, state24110, state24138, state24154, state24179, state24217] cert24218
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree23667
    · exact tree23710
    · exact tree23739
    · exact tree23770
    · exact tree23854
    · exact tree23877
    · exact tree23900
    · exact tree23954
    · exact tree23988
    · exact tree24005
    · exact tree24040
    · exact tree24074
    · exact tree24091
    · exact tree24110
    · exact tree24138
    · exact tree24154
    · exact tree24179
    · exact tree24217
  · decide
def state24280 := stateFrom [10, 6, 8, 0] 1090519300 339739728
def cert24280 : SearchTree := .node [(11, .node []), (18, .node [(26, .node [])]), (22, .node []), (26, .node [])]
theorem tree24280 : Closed state24280 := by
  apply closeTree state24280 [] cert24280
  · simp
  · decide
def state24304 := stateFrom [11, 6, 8, 0] 1627390220 203425888
def cert24304 : SearchTree := .node [(9, .node []), (14, .node [])]
theorem tree24304 : Closed state24304 := by
  apply closeTree state24304 [] cert24304
  · simp
  · decide
def state24320 := stateFrom [12, 6, 8, 0] 1358954772 68161600
def cert24320 : SearchTree := .node [(9, .node []), (14, .node []), (20, .node [])]
theorem tree24320 : Closed state24320 := by
  apply closeTree state24320 [] cert24320
  · simp
  · decide
def state24360 := stateFrom [15, 6, 8, 0] 1124073860 75661888
def cert24360 : SearchTree := .node [(13, .node []), (14, .node []), (22, .node []), (31, .node [])]
theorem tree24360 : Closed state24360 := by
  apply closeTree state24360 [] cert24360
  · simp
  · decide
def state24405 := stateFrom [20, 16, 6, 8, 0] 1359233300 72422464
def cert24405 : SearchTree := .node []
theorem tree24405 : Closed state24405 := by
  apply closeTree state24405 [] cert24405
  · simp
  · decide
def state24406 := stateFrom [16, 6, 8, 0] 1090519300 71369792
def cert24406 : SearchTree := .node [(4, .node []), (11, .node []), (14, .node [(15, .node [(1, .node [])]), (18, .node [])]), (15, .node []), (18, .node []), (20, .hole 0)]
theorem tree24406 : Closed state24406 := by
  apply closeTree state24406 [state24405] cert24406
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree24405
  · decide
def state24414 := stateFrom [18, 6, 8, 0] 1094714628 68440128
def cert24414 : SearchTree := .node [(14, .node []), (28, .node [])]
theorem tree24414 : Closed state24414 := by
  apply closeTree state24414 [] cert24414
  · simp
  · decide
def state24424 := stateFrom [22, 6, 8, 0] 1090797828 71369792
def cert24424 : SearchTree := .node [(4, .node []), (20, .node [])]
theorem tree24424 : Closed state24424 := by
  apply closeTree state24424 [] cert24424
  · simp
  · decide
def state24448 := stateFrom [26, 6, 8, 0] 1090797828 68161600
def cert24448 : SearchTree := .node [(4, .node [(28, .node [])]), (28, .node [])]
theorem tree24448 : Closed state24448 := by
  apply closeTree state24448 [] cert24448
  · simp
  · decide
def state24462 := stateFrom [28, 6, 8, 0] 1091571972 339739728
def cert24462 : SearchTree := .node [(4, .node []), (26, .node [])]
theorem tree24462 : Closed state24462 := by
  apply closeTree state24462 [] cert24462
  · simp
  · decide
end E34C.Sorted32
