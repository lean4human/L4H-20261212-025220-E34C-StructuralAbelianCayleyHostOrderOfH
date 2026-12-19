import Sorted33Compact34Bundle

namespace E34C.Sorted33
set_option maxRecDepth 10000
def state22132 := stateFrom [21, 11, 3, 0] 1107591432 14687232
def cert22132 : SearchTree := .node [(13, .node [(16, .node [])]), (14, .node []), (16, .node []), (26, .node [(29, .node [(5, .node [(10, .node [])])])]), (29, .hole 0)]
theorem tree22132 : Closed state22132 := by
  apply closeTree state22132 [state22131] cert22132
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree22131
  · decide
def state22183 := stateFrom [22, 11, 3, 0] 1107837192 4196352
def cert22183 : SearchTree := .node [(4, .node []), (5, .node []), (15, .node []), (16, .node []), (18, .node []), (26, .node []), (27, .node [])]
theorem tree22183 : Closed state22183 := by
  apply closeTree state22183 [] cert22183
  · simp
  · decide
def state22205 := stateFrom [23, 11, 3, 0] 1108353288 14687232
def cert22205 : SearchTree := .node [(17, .node []), (19, .node []), (26, .node []), (31, .node [])]
theorem tree22205 : Closed state22205 := by
  apply closeTree state22205 [] cert22205
  · simp
  · decide
def state22238 := stateFrom [24, 11, 3, 0] 1109397768 22030848
def cert22238 : SearchTree := .node [(16, .node [(19, .node [(25, .node [(17, .node []), (20, .node [])])])]), (19, .node []), (27, .node []), (32, .node [])]
theorem tree22238 : Closed state22238 := by
  apply closeTree state22238 [] cert22238
  · simp
  · decide
def state22288 := stateFrom [30, 21, 16, 26, 11, 3, 0] 1384121640 763362000
def cert22288 : SearchTree := .node []
theorem tree22288 : Closed state22288 := by
  apply closeTree state22288 [] cert22288
  · simp
  · decide
def state22290 := stateFrom [21, 16, 26, 11, 3, 0] 1384121640 74954880
def cert22290 : SearchTree := .node [(5, .node [(2, .node []), (15, .node [])]), (10, .node [(15, .node []), (20, .node [])]), (25, .node [(20, .node [])]), (30, .hole 0)]
theorem tree22290 : Closed state22290 := by
  apply closeTree state22290 [state22288] cert22290
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree22288
  · decide
def state22291 := stateFrom [16, 26, 11, 3, 0] 1384121640 72853632
def cert22291 : SearchTree := .node [(21, .hole 0)]
theorem tree22291 : Closed state22291 := by
  apply closeTree state22291 [state22290] cert22291
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree22290
  · decide
def state22299 := stateFrom [26, 11, 3, 0] 1115686152 71600256
def cert22299 : SearchTree := .node [(1, .node [(21, .node [(5, .node [])])]), (16, .hole 0), (21, .node [])]
theorem tree22299 : Closed state22299 := by
  apply closeTree state22299 [state22291] cert22299
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree22291
  · decide
def state22323 := stateFrom [27, 11, 3, 0] 1124074248 138610752
def cert22323 : SearchTree := .node [(2, .node []), (19, .node [])]
theorem tree22323 : Closed state22323 := by
  apply closeTree state22323 [] cert22323
  · simp
  · decide
def state22363 := stateFrom [26, 28, 11, 3, 0] 3255075084 348327072
def cert22363 : SearchTree := .node []
theorem tree22363 : Closed state22363 := by
  apply closeTree state22363 [] cert22363
  · simp
  · decide
def state22364 := stateFrom [29, 28, 11, 3, 0] 5402558730 876808368
def cert22364 : SearchTree := .node []
theorem tree22364 : Closed state22364 := by
  apply closeTree state22364 [] cert22364
  · simp
  · decide
def state22365 := stateFrom [31, 28, 11, 3, 0] 1108353288 2420312100
def cert22365 : SearchTree := .node []
theorem tree22365 : Closed state22365 := by
  apply closeTree state22365 [] cert22365
  · simp
  · decide
def state22366 := stateFrom [28, 11, 3, 0] 1107296520 272828448
def cert22366 : SearchTree := .node [(9, .node []), (13, .node []), (15, .node []), (18, .node []), (19, .node []), (20, .node []), (21, .node []), (24, .node []), (26, .hole 0), (29, .hole 1), (31, .hole 2)]
theorem tree22366 : Closed state22366 := by
  apply closeTree state22366 [state22363, state22364, state22365] cert22366
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree22363
    · exact tree22364
    · exact tree22365
  · decide
def state22391 := stateFrom [29, 11, 3, 0] 1174405512 541362192
def cert22391 : SearchTree := .node [(4, .node []), (21, .node [])]
theorem tree22391 : Closed state22391 := by
  apply closeTree state22391 [] cert22391
  · simp
  · decide
def state22429 := stateFrom [26, 31, 11, 3, 0] 1376026920 2228235396
def cert22429 : SearchTree := .node []
theorem tree22429 : Closed state22429 := by
  apply closeTree state22429 [] cert22429
  · simp
  · decide
def state22431 := stateFrom [31, 11, 3, 0] 1375732008 2152736772
def cert22431 : SearchTree := .node [(1, .node [(16, .node [(5, .node [])])]), (14, .node []), (16, .node []), (19, .node []), (21, .node []), (23, .node []), (26, .hole 0)]
theorem tree22431 : Closed state22431 := by
  apply closeTree state22431 [state22429] cert22431
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree22429
  · decide
def state22456 := stateFrom [32, 11, 3, 0] 1644167448 4301264898
def cert22456 : SearchTree := .node [(5, .node []), (14, .node []), (15, .node []), (19, .node []), (24, .node [])]
theorem tree22456 : Closed state22456 := by
  apply closeTree state22456 [] cert22456
  · simp
  · decide
def state22457 := stateFrom [11, 3, 0] 1107296520 4196352
def cert22457 : SearchTree := .node [(12, .node [(15, .node []), (20, .node [])]), (13, .hole 0), (15, .node [(23, .node []), (27, .node []), (32, .node [])]), (16, .hole 1), (17, .hole 2), (20, .hole 3), (21, .hole 4), (22, .hole 5), (23, .hole 6), (24, .hole 7), (26, .hole 8), (27, .hole 9), (28, .hole 10), (29, .hole 11), (31, .hole 12), (32, .hole 13)]
theorem tree22457 : Closed state22457 := by
  apply closeTree state22457 [state21987, state22036, state22061, state22087, state22132, state22183, state22205, state22238, state22299, state22323, state22366, state22391, state22431, state22456] cert22457
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree21987
    · exact tree22036
    · exact tree22061
    · exact tree22087
    · exact tree22132
    · exact tree22183
    · exact tree22205
    · exact tree22238
    · exact tree22299
    · exact tree22323
    · exact tree22366
    · exact tree22391
    · exact tree22431
    · exact tree22456
  · decide
def state22521 := stateFrom [17, 12, 3, 0] 1091060232 270733344
def cert22521 : SearchTree := .node [(15, .node []), (20, .node []), (26, .node []), (31, .node [])]
theorem tree22521 : Closed state22521 := by
  apply closeTree state22521 [] cert22521
  · simp
  · decide
def state22548 := stateFrom [27, 12, 3, 0] 1090519560 136613952
def cert22548 : SearchTree := .node []
theorem tree22548 : Closed state22548 := by
  apply closeTree state22548 [] cert22548
  · simp
  · decide
def state22549 := stateFrom [12, 3, 0] 1090519560 2101248
def cert22549 : SearchTree := .node [(14, .node [(1, .node []), (13, .node []), (15, .node []), (17, .node []), (23, .node [])]), (17, .hole 0), (20, .node [(29, .node [])]), (27, .hole 1)]
theorem tree22549 : Closed state22549 := by
  apply closeTree state22549 [state22521, state22548] cert22549
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree22521
    · exact tree22548
  · decide
def state22601 := stateFrom [16, 14, 3, 0] 1078994952 2148220932
def cert22601 : SearchTree := .node [(1, .node []), (5, .node []), (17, .node []), (19, .node []), (27, .node [])]
theorem tree22601 : Closed state22601 := by
  apply closeTree state22601 [] cert22601
  · simp
  · decide
def state22651 := stateFrom [20, 14, 3, 0] 1078134792 135815232
def cert22651 : SearchTree := .node [(4, .node []), (9, .node []), (23, .node []), (31, .node [])]
theorem tree22651 : Closed state22651 := by
  apply closeTree state22651 [] cert22651
  · simp
  · decide
def state22690 := stateFrom [29, 21, 14, 3, 0] 1111787784 606621840
def cert22690 : SearchTree := .node [(32, .node [(8, .node [(5, .node []), (19, .node [])]), (15, .node [(12, .node [])])])]
theorem tree22690 : Closed state22690 := by
  apply closeTree state22690 [] cert22690
  · simp
  · decide
def state22693 := stateFrom [21, 14, 3, 0] 1078233096 69750912
def cert22693 : SearchTree := .node [(10, .node []), (17, .node []), (24, .node []), (29, .hole 0), (32, .node [])]
theorem tree22693 : Closed state22693 := by
  apply closeTree state22693 [state22690] cert22693
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree22690
  · decide
end E34C.Sorted33

namespace E34C.Sorted33
set_option maxRecDepth 10000
def state22740 := stateFrom [23, 14, 3, 0] 1078994952 25708032
def cert22740 : SearchTree := .node [(1, .node []), (2, .node []), (10, .node []), (12, .node []), (17, .node []), (26, .node [])]
theorem tree22740 : Closed state22740 := by
  apply closeTree state22740 [] cert22740
  · simp
  · decide
def state22781 := stateFrom [24, 14, 3, 0] 1080039432 25708032
def cert22781 : SearchTree := .node [(2, .node []), (13, .node []), (17, .node []), (26, .node []), (27, .node [])]
theorem tree22781 : Closed state22781 := by
  apply closeTree state22781 [] cert22781
  · simp
  · decide
def state22807 := stateFrom [26, 14, 3, 0] 1086327816 69750912
def cert22807 : SearchTree := .node [(4, .node []), (15, .node []), (20, .node []), (29, .node [])]
theorem tree22807 : Closed state22807 := by
  apply closeTree state22807 [] cert22807
  · simp
  · decide
def state22837 := stateFrom [27, 14, 3, 0] 1094715912 135815232
def cert22837 : SearchTree := .node [(4, .node []), (5, .node []), (16, .node []), (17, .node [])]
theorem tree22837 : Closed state22837 := by
  apply closeTree state22837 [] cert22837
  · simp
  · decide
def state22880 := stateFrom [20, 17, 28, 14, 3, 0] 1245710664 270229536
def cert22880 : SearchTree := .node [(27, .node [(5, .node [(19, .node []), (24, .node [])]), (16, .node []), (19, .node [(24, .node [])]), (24, .node [])])]
theorem tree22880 : Closed state22880 := by
  apply closeTree state22880 [] cert22880
  · simp
  · decide
def state22892 := stateFrom [17, 28, 14, 3, 0] 1111492872 269172768
def cert22892 : SearchTree := .node [(20, .hole 0), (21, .node [])]
theorem tree22892 : Closed state22892 := by
  apply closeTree state22892 [state22880] cert22892
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree22880
  · decide
def state22907 := stateFrom [28, 14, 3, 0] 1111492872 268976160
def cert22907 : SearchTree := .node [(10, .node []), (17, .hole 0), (20, .node []), (21, .node []), (31, .node [])]
theorem tree22907 : Closed state22907 := by
  apply closeTree state22907 [state22892] cert22907
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree22892
  · decide
def state22929 := stateFrom [29, 14, 3, 0] 1145047176 537706512
def cert22929 : SearchTree := .node [(17, .node []), (21, .node [])]
theorem tree22929 : Closed state22929 := by
  apply closeTree state22929 [] cert22929
  · simp
  · decide
def state22953 := stateFrom [31, 14, 3, 0] 1346373672 2148220932
def cert22953 : SearchTree := .node [(9, .node []), (20, .node [])]
theorem tree22953 : Closed state22953 := by
  apply closeTree state22953 [] cert22953
  · simp
  · decide
def state22973 := stateFrom [32, 14, 3, 0] 1614809112 4295802882
def cert22973 : SearchTree := .node [(10, .node []), (21, .node [])]
theorem tree22973 : Closed state22973 := by
  apply closeTree state22973 [] cert22973
  · simp
  · decide
def state22974 := stateFrom [14, 3, 0] 1077938184 540672
def cert22974 : SearchTree := .node [(15, .node [(4, .node []), (18, .node []), (26, .node [])]), (16, .hole 0), (19, .node [(8, .node []), (31, .node [])]), (20, .hole 1), (21, .hole 2), (23, .hole 3), (24, .hole 4), (26, .hole 5), (27, .hole 6), (28, .hole 7), (29, .hole 8), (31, .hole 9), (32, .hole 10)]
theorem tree22974 : Closed state22974 := by
  apply closeTree state22974 [state22601, state22651, state22693, state22740, state22781, state22807, state22837, state22907, state22929, state22953, state22973] cert22974
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree22601
    · exact tree22651
    · exact tree22693
    · exact tree22740
    · exact tree22781
    · exact tree22807
    · exact tree22837
    · exact tree22907
    · exact tree22929
    · exact tree22953
    · exact tree22973
  · decide
def state23026 := stateFrom [20, 15, 3, 0] 1076039688 269787168
def cert23026 : SearchTree := .node [(1, .node []), (23, .node []), (32, .node [])]
theorem tree23026 : Closed state23026 := by
  apply closeTree state23026 [] cert23026
  · simp
  · decide
def state23104 := stateFrom [18, 24, 15, 3, 0] 1210060872 17072640
def cert23104 : SearchTree := .node []
theorem tree23104 : Closed state23104 := by
  apply closeTree state23104 [] cert23104
  · simp
  · decide
def state23106 := stateFrom [27, 24, 15, 3, 0] 1075843080 151290432
def cert23106 : SearchTree := .node []
theorem tree23106 : Closed state23106 := by
  apply closeTree state23106 [] cert23106
  · simp
  · decide
def state23107 := stateFrom [24, 15, 3, 0] 1075843080 17072640
def cert23107 : SearchTree := .node [(2, .node []), (4, .node []), (5, .node []), (7, .node []), (10, .node []), (11, .node []), (14, .node []), (17, .node []), (18, .hole 0), (27, .hole 1)]
theorem tree23107 : Closed state23107 := by
  apply closeTree state23107 [state23104, state23106] cert23107
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree23104
    · exact tree23106
  · decide
def state23108 := stateFrom [15, 3, 0] 1075843080 294912
def cert23108 : SearchTree := .node [(17, .node [(16, .node []), (18, .node []), (20, .node []), (29, .node [])]), (20, .hole 0), (24, .hole 1)]
theorem tree23108 : Closed state23108 := by
  apply closeTree state23108 [state23026, state23107] cert23108
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree23026
    · exact tree23107
  · decide
def state23148 := stateFrom [32, 21, 17, 3, 0] 1078773768 4834136082
def cert23148 : SearchTree := .node []
theorem tree23148 : Closed state23148 := by
  apply closeTree state23148 [] cert23148
  · simp
  · decide
def state23149 := stateFrom [21, 17, 3, 0] 1074577416 539168784
def cert23149 : SearchTree := .node [(2, .node [(32, .node [(11, .node [(8, .node [])])])]), (7, .node []), (20, .node []), (24, .node []), (28, .node []), (32, .hole 0)]
theorem tree23149 : Closed state23149 := by
  apply closeTree state23149 [state23148] cert23149
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree23148
  · decide
def state23200 := stateFrom [21, 22, 17, 3, 0] 5906120730 275224608
def cert23200 : SearchTree := .node []
theorem tree23200 : Closed state23200 := by
  apply closeTree state23200 [] cert23200
  · simp
  · decide
def state23203 := stateFrom [24, 22, 17, 3, 0] 3288875148 291707424
def cert23203 : SearchTree := .node []
theorem tree23203 : Closed state23203 := by
  apply closeTree state23203 [] cert23203
  · simp
  · decide
def state23205 := stateFrom [31, 22, 17, 3, 0] 1091060232 2420312100
def cert23205 : SearchTree := .node []
theorem tree23205 : Closed state23205 := by
  apply closeTree state23205 [] cert23205
  · simp
  · decide
def state23207 := stateFrom [22, 17, 3, 0] 1074282504 272828448
def cert23207 : SearchTree := .node [(2, .node []), (4, .node []), (7, .node []), (8, .node []), (9, .node []), (15, .node []), (18, .node []), (20, .node []), (21, .hole 0), (24, .hole 1), (31, .hole 2)]
theorem tree23207 : Closed state23207 := by
  apply closeTree state23207 [state23200, state23203, state23205] cert23207
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree23200
    · exact tree23203
    · exact tree23205
  · decide
def state23258 := stateFrom [24, 17, 3, 0] 1076383752 84083328
def cert23258 : SearchTree := .node [(5, .node []), (27, .node []), (29, .node [])]
theorem tree23258 : Closed state23258 := by
  apply closeTree state23258 [] cert23258
  · simp
  · decide
def state23318 := stateFrom [31, 28, 25, 17, 3, 0] 1212696648 2449670436
def cert23318 : SearchTree := .node [(27, .node [(5, .node []), (8, .node [(16, .node []), (24, .node [])]), (16, .node [(24, .node [])]), (24, .node [])])]
theorem tree23318 : Closed state23318 := by
  apply closeTree state23318 [] cert23318
  · simp
  · decide
def state23319 := stateFrom [28, 25, 17, 3, 0] 1078478856 302186784
def cert23319 : SearchTree := .node [(31, .hole 0)]
theorem tree23319 : Closed state23319 := by
  apply closeTree state23319 [state23318] cert23319
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree23318
  · decide
def state23322 := stateFrom [25, 17, 3, 0] 1078478856 33751296
def cert23322 : SearchTree := .node [(20, .node []), (21, .node [(28, .node [])]), (28, .hole 0), (31, .node []), (32, .node [])]
theorem tree23322 : Closed state23322 := by
  apply closeTree state23322 [state23319] cert23322
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree23319
  · decide
def state23347 := stateFrom [26, 17, 3, 0] 1082672136 84083328
def cert23347 : SearchTree := .node [(7, .node []), (20, .node []), (29, .node [])]
theorem tree23347 : Closed state23347 := by
  apply closeTree state23347 [] cert23347
  · simp
  · decide
def state23393 := stateFrom [28, 17, 3, 0] 1107837192 272828448
def cert23393 : SearchTree := .node [(9, .node []), (20, .node []), (31, .node [])]
theorem tree23393 : Closed state23393 := by
  apply closeTree state23393 [] cert23393
  · simp
  · decide
end E34C.Sorted33
