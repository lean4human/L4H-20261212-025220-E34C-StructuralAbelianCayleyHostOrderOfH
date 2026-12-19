import Sorted30Compact12Bundle

namespace E34C.Sorted30
set_option maxRecDepth 10000
def state9754 := stateFrom [14, 9, 2, 0] 277090436 35734048
def cert9754 : SearchTree := .node [(16, .node []), (21, .node [])]
theorem tree9754 : Closed state9754 := by
  apply closeTree state9754 [] cert9754
  · simp
  · decide
def state9774 := stateFrom [15, 9, 2, 0] 276963460 18907712
def cert9774 : SearchTree := .node [(11, .node []), (22, .node []), (26, .node [])]
theorem tree9774 : Closed state9774 := by
  apply closeTree state9774 [] cert9774
  · simp
  · decide
def state9816 := stateFrom [17, 9, 2, 0] 276856964 6431488
def cert9816 : SearchTree := .node [(10, .node []), (11, .node []), (13, .node []), (16, .node []), (19, .node []), (24, .node [])]
theorem tree9816 : Closed state9816 := by
  apply closeTree state9816 [] cert9816
  · simp
  · decide
def state9838 := stateFrom [18, 9, 2, 0] 276906116 2363904
def cert9838 : SearchTree := .node [(11, .node []), (20, .node [])]
theorem tree9838 : Closed state9838 := by
  apply closeTree state9838 [] cert9838
  · simp
  · decide
def state9853 := stateFrom [19, 9, 2, 0] 276963460 3673600
def cert9853 : SearchTree := .node [(26, .node [])]
theorem tree9853 : Closed state9853 := by
  apply closeTree state9853 [] cert9853
  · simp
  · decide
def state9866 := stateFrom [20, 9, 2, 0] 277090436 3673600
def cert9866 : SearchTree := .node [(27, .node [])]
theorem tree9866 : Closed state9866 := by
  apply closeTree state9866 [] cert9866
  · simp
  · decide
def state9892 := stateFrom [21, 9, 2, 0] 277350532 2363904
def cert9892 : SearchTree := .node [(14, .node []), (16, .node [])]
theorem tree9892 : Closed state9892 := by
  apply closeTree state9892 [] cert9892
  · simp
  · decide
def state9903 := stateFrom [22, 9, 2, 0] 277873796 6431488
def cert9903 : SearchTree := .node [(24, .node []), (29, .node [])]
theorem tree9903 : Closed state9903 := by
  apply closeTree state9903 [] cert9903
  · simp
  · decide
def state9940 := stateFrom [24, 9, 2, 0] 281018756 18907712
def cert9940 : SearchTree := .node [(1, .node []), (11, .node []), (16, .node []), (17, .node []), (26, .node [])]
theorem tree9940 : Closed state9940 := by
  apply closeTree state9940 [] cert9940
  · simp
  · decide
def state9968 := stateFrom [25, 9, 2, 0] 276824196 35734048
def cert9968 : SearchTree := .node [(10, .node []), (17, .node []), (24, .node []), (27, .node [])]
theorem tree9968 : Closed state9968 := by
  apply closeTree state9968 [] cert9968
  · simp
  · decide
def state9992 := stateFrom [26, 9, 2, 0] 293601476 69345808
def cert9992 : SearchTree := .node [(3, .node []), (11, .node []), (15, .node [])]
theorem tree9992 : Closed state9992 := by
  apply closeTree state9992 [] cert9992
  · simp
  · decide
def state10016 := stateFrom [27, 9, 2, 0] 310378660 136581640
def cert10016 : SearchTree := .node [(11, .node []), (16, .node [])]
theorem tree10016 : Closed state10016 := by
  apply closeTree state10016 [] cert10016
  · simp
  · decide
def state10036 := stateFrom [29, 9, 2, 0] 411041932 540018178
def cert10036 : SearchTree := .node [(6, .node [])]
theorem tree10036 : Closed state10036 := by
  apply closeTree state10036 [] cert10036
  · simp
  · decide
def state10037 := stateFrom [9, 2, 0] 276824196 2097664
def cert10037 : SearchTree := .node [(10, .node [(17, .node [])]), (12, .node [(14, .node []), (19, .node [])]), (13, .node [(20, .node []), (24, .node [])]), (14, .hole 0), (15, .hole 1), (17, .hole 2), (18, .hole 3), (19, .hole 4), (20, .hole 5), (21, .hole 6), (22, .hole 7), (24, .hole 8), (25, .hole 9), (26, .hole 10), (27, .hole 11), (29, .hole 12)]
theorem tree10037 : Closed state10037 := by
  apply closeTree state10037 [state9754, state9774, state9816, state9838, state9853, state9866, state9892, state9903, state9940, state9968, state9992, state10016, state10036] cert10037
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree9754
    · exact tree9774
    · exact tree9816
    · exact tree9838
    · exact tree9853
    · exact tree9866
    · exact tree9892
    · exact tree9903
    · exact tree9940
    · exact tree9968
    · exact tree9992
    · exact tree10016
    · exact tree10036
  · decide
def state10130 := stateFrom [17, 10, 2, 0] 272662788 9577600
def cert10130 : SearchTree := .node [(9, .node []), (12, .node []), (18, .node []), (19, .node []), (25, .node [])]
theorem tree10130 : Closed state10130 := by
  apply closeTree state10130 [] cert10130
  · simp
  · decide
def state10142 := stateFrom [19, 10, 2, 0] 272769284 3673600
def cert10142 : SearchTree := .node []
theorem tree10142 : Closed state10142 := by
  apply closeTree state10142 [] cert10142
  · simp
  · decide
def state10159 := stateFrom [20, 10, 2, 0] 272896260 1049600
def cert10159 : SearchTree := .node [(16, .node [])]
theorem tree10159 : Closed state10159 := by
  apply closeTree state10159 [] cert10159
  · simp
  · decide
def state10177 := stateFrom [23, 10, 2, 0] 274727684 9577600
def cert10177 : SearchTree := .node [(1, .node [])]
theorem tree10177 : Closed state10177 := by
  apply closeTree state10177 [] cert10177
  · simp
  · decide
def state10192 := stateFrom [24, 10, 2, 0] 272630020 17908800
def cert10192 : SearchTree := .node [(9, .node []), (17, .node []), (25, .node [])]
theorem tree10192 : Closed state10192 := by
  apply closeTree state10192 [] cert10192
  · simp
  · decide
def state10220 := stateFrom [25, 10, 2, 0] 281018756 34636832
def cert10220 : SearchTree := .node [(3, .node []), (17, .node []), (18, .node [])]
theorem tree10220 : Closed state10220 := by
  apply closeTree state10220 [] cert10220
  · simp
  · decide
def state10236 := stateFrom [26, 10, 2, 0] 289407300 68240400
def cert10236 : SearchTree := .node [(18, .node [])]
theorem tree10236 : Closed state10236 := by
  apply closeTree state10236 [] cert10236
  · simp
  · decide
def state10252 := stateFrom [27, 10, 2, 0] 306184484 135406600
def cert10252 : SearchTree := .node [(12, .node []), (29, .node [])]
theorem tree10252 : Closed state10252 := by
  apply closeTree state10252 [] cert10252
  · simp
  · decide
def state10268 := stateFrom [29, 10, 2, 0] 406847756 538446850
def cert10268 : SearchTree := .node [(7, .node [])]
theorem tree10268 : Closed state10268 := by
  apply closeTree state10268 [] cert10268
  · simp
  · decide
def state10269 := stateFrom [10, 2, 0] 272630020 1049600
def cert10269 : SearchTree := .node [(11, .node [(19, .node [])]), (13, .node []), (14, .node [(16, .node [])]), (15, .node [(7, .node []), (23, .node [])]), (17, .hole 0), (19, .hole 1), (20, .hole 2), (23, .hole 3), (24, .hole 4), (25, .hole 5), (26, .hole 6), (27, .hole 7), (29, .hole 8)]
theorem tree10269 : Closed state10269 := by
  apply closeTree state10269 [state10130, state10142, state10159, state10177, state10192, state10220, state10236, state10252, state10268] cert10269
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree10130
    · exact tree10142
    · exact tree10159
    · exact tree10177
    · exact tree10192
    · exact tree10220
    · exact tree10236
    · exact tree10252
    · exact tree10268
  · decide
def state10357 := stateFrom [17, 11, 2, 0] 270565892 17442880
def cert10357 : SearchTree := .node [(8, .node []), (13, .node []), (14, .node []), (19, .node []), (20, .node []), (26, .node []), (29, .node [])]
theorem tree10357 : Closed state10357 := by
  apply closeTree state10357 [] cert10357
  · simp
  · decide
def state10373 := stateFrom [18, 11, 2, 0] 270615044 9181312
def cert10373 : SearchTree := .node [(13, .node []), (20, .node []), (27, .node [])]
theorem tree10373 : Closed state10373 := by
  apply closeTree state10373 [] cert10373
  · simp
  · decide
def state10426 := stateFrom [22, 11, 2, 0] 271582724 4720896
def cert10426 : SearchTree := .node [(1, .node [(13, .node [])]), (13, .node [])]
theorem tree10426 : Closed state10426 := by
  apply closeTree state10426 [] cert10426
  · simp
  · decide
def state10480 := stateFrom [25, 23, 11, 2, 0] 270615044 42735776
def cert10480 : SearchTree := .node []
theorem tree10480 : Closed state10480 := by
  apply closeTree state10480 [] cert10480
  · simp
  · decide
def state10481 := stateFrom [26, 23, 11, 2, 0] 404783628 93067472
def cert10481 : SearchTree := .node []
theorem tree10481 : Closed state10481 := by
  apply closeTree state10481 [] cert10481
  · simp
  · decide
def state10483 := stateFrom [23, 11, 2, 0] 270533124 9181312
def cert10483 : SearchTree := .node [(1, .node []), (3, .node [(13, .node [])]), (8, .node []), (13, .node []), (14, .node []), (17, .node []), (20, .node []), (25, .hole 0), (26, .hole 1)]
theorem tree10483 : Closed state10483 := by
  apply closeTree state10483 [state10480, state10481] cert10483
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree10480
    · exact tree10481
  · decide
def state10500 := stateFrom [24, 11, 2, 0] 274727684 17442880
def cert10500 : SearchTree := .node [(15, .node []), (26, .node [])]
theorem tree10500 : Closed state10500 := by
  apply closeTree state10500 [] cert10500
  · simp
  · decide
def state10520 := stateFrom [25, 11, 2, 0] 278921860 34162720
def cert10520 : SearchTree := .node [(13, .node []), (18, .node [])]
theorem tree10520 : Closed state10520 := by
  apply closeTree state10520 [] cert10520
  · simp
  · decide
def state10545 := stateFrom [26, 11, 2, 0] 287310404 67667984
def cert10545 : SearchTree := .node [(5, .node []), (17, .node []), (20, .node [])]
theorem tree10545 : Closed state10545 := by
  apply closeTree state10545 [] cert10545
  · simp
  · decide
end E34C.Sorted30

namespace E34C.Sorted30
set_option maxRecDepth 10000
def state10579 := stateFrom [27, 11, 2, 0] 304087588 134825992
def cert10579 : SearchTree := .node [(6, .node []), (18, .node [(20, .node [(21, .node [(14, .node [])]), (28, .node [])])]), (20, .node [])]
theorem tree10579 : Closed state10579 := by
  apply closeTree state10579 [] cert10579
  · simp
  · decide
def state10602 := stateFrom [29, 11, 2, 0] 404750860 537663490
def cert10602 : SearchTree := .node [(8, .node []), (14, .node []), (20, .node []), (26, .node [])]
theorem tree10602 : Closed state10602 := by
  apply closeTree state10602 [] cert10602
  · simp
  · decide
def state10603 := stateFrom [11, 2, 0] 270533124 526336
def cert10603 : SearchTree := .node [(12, .node [(3, .node [])]), (14, .node [(26, .node []), (29, .node [])]), (15, .node [(24, .node [])]), (17, .hole 0), (18, .hole 1), (19, .node []), (22, .hole 2), (23, .hole 3), (24, .hole 4), (25, .hole 5), (26, .hole 6), (27, .hole 7), (29, .hole 8)]
theorem tree10603 : Closed state10603 := by
  apply closeTree state10603 [state10357, state10373, state10426, state10483, state10500, state10520, state10545, state10579, state10602] cert10603
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree10357
    · exact tree10373
    · exact tree10426
    · exact tree10483
    · exact tree10500
    · exact tree10520
    · exact tree10545
    · exact tree10579
    · exact tree10602
  · decide
def state10656 := stateFrom [17, 12, 2, 0] 269517828 33959968
def cert10656 : SearchTree := .node [(14, .node []), (19, .node []), (27, .node [])]
theorem tree10656 : Closed state10656 := by
  apply closeTree state10656 [] cert10656
  · simp
  · decide
def state10678 := stateFrom [18, 12, 2, 0] 269566980 17043520
def cert10678 : SearchTree := .node [(8, .node []), (26, .node [])]
theorem tree10678 : Closed state10678 := by
  apply closeTree state10678 [] cert10678
  · simp
  · decide
def state10724 := stateFrom [21, 12, 2, 0] 270011396 2363904
def cert10724 : SearchTree := .node [(1, .node [(23, .node [])]), (23, .node [])]
theorem tree10724 : Closed state10724 := by
  apply closeTree state10724 [] cert10724
  · simp
  · decide
def state10761 := stateFrom [23, 12, 2, 0] 271582724 9181312
def cert10761 : SearchTree := .node [(3, .node []), (13, .node [(14, .node [(20, .node [(19, .node [])])])]), (14, .node [])]
theorem tree10761 : Closed state10761 := by
  apply closeTree state10761 [] cert10761
  · simp
  · decide
def state10796 := stateFrom [24, 12, 2, 0] 273679620 17043520
def cert10796 : SearchTree := .node [(14, .node [(16, .node [])]), (16, .node []), (26, .node [])]
theorem tree10796 : Closed state10796 := by
  apply closeTree state10796 [] cert10796
  · simp
  · decide
def state10814 := stateFrom [25, 12, 2, 0] 277873796 33959968
def cert10814 : SearchTree := .node [(5, .node []), (27, .node [])]
theorem tree10814 : Closed state10814 := by
  apply closeTree state10814 [] cert10814
  · simp
  · decide
def state10830 := stateFrom [26, 12, 2, 0] 286262340 67457040
def cert10830 : SearchTree := .node [(18, .node [])]
theorem tree10830 : Closed state10830 := by
  apply closeTree state10830 [] cert10830
  · simp
  · decide
def state10850 := stateFrom [27, 12, 2, 0] 303039524 134516744
def cert10850 : SearchTree := .node [(14, .node []), (17, .node []), (29, .node [])]
theorem tree10850 : Closed state10850 := by
  apply closeTree state10850 [] cert10850
  · simp
  · decide
def state10865 := stateFrom [29, 12, 2, 0] 403702796 537276418
def cert10865 : SearchTree := .node [(9, .node []), (14, .node [])]
theorem tree10865 : Closed state10865 := by
  apply closeTree state10865 [] cert10865
  · simp
  · decide
def state10866 := stateFrom [12, 2, 0] 269485060 266240
def cert10866 : SearchTree := .node [(13, .node [(3, .node []), (23, .node [])]), (15, .node [(5, .node []), (25, .node [])]), (17, .hole 0), (18, .hole 1), (19, .node [(29, .node [])]), (21, .hole 2), (23, .hole 3), (24, .hole 4), (25, .hole 5), (26, .hole 6), (27, .hole 7), (29, .hole 8)]
theorem tree10866 : Closed state10866 := by
  apply closeTree state10866 [state10656, state10678, state10724, state10761, state10796, state10814, state10830, state10850, state10865] cert10866
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree10656
    · exact tree10678
    · exact tree10724
    · exact tree10761
    · exact tree10796
    · exact tree10814
    · exact tree10830
    · exact tree10850
    · exact tree10865
  · decide
def state10994 := stateFrom [23, 21, 13, 2, 0] 270011396 14820224
def cert10994 : SearchTree := .node []
theorem tree10994 : Closed state10994 := by
  apply closeTree state10994 [] cert10994
  · simp
  · decide
def state10996 := stateFrom [24, 21, 13, 2, 0] 403179532 23208768
def cert10996 : SearchTree := .node []
theorem tree10996 : Closed state10996 := by
  apply closeTree state10996 [] cert10996
  · simp
  · decide
def state10999 := stateFrom [21, 13, 2, 0] 268961796 6431488
def cert10999 : SearchTree := .node [(1, .node []), (3, .node [(23, .node [])]), (6, .node []), (10, .node []), (15, .node [(17, .node [])]), (17, .node []), (23, .hole 0), (24, .hole 1)]
theorem tree10999 : Closed state10999 := by
  apply closeTree state10999 [state10994, state10996] cert10999
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree10994
    · exact tree10996
  · decide
def state11029 := stateFrom [22, 13, 2, 0] 270011396 6431488
def cert11029 : SearchTree := .node [(3, .node []), (23, .node [(24, .node [(10, .node [(9, .node [])])])]), (24, .node [])]
theorem tree11029 : Closed state11029 := by
  apply closeTree state11029 [] cert11029
  · simp
  · decide
def state11067 := stateFrom [23, 13, 2, 0] 271059460 9577600
def cert11067 : SearchTree := .node [(12, .node [(14, .node [])]), (14, .node []), (22, .node [(24, .node [])]), (24, .node [])]
theorem tree11067 : Closed state11067 := by
  apply closeTree state11067 [] cert11067
  · simp
  · decide
def state11086 := stateFrom [25, 13, 2, 0] 277350532 33959968
def cert11086 : SearchTree := .node [(6, .node []), (27, .node [])]
theorem tree11086 : Closed state11086 := by
  apply closeTree state11086 [] cert11086
  · simp
  · decide
def state11112 := stateFrom [26, 13, 2, 0] 285739076 67248144
def cert11112 : SearchTree := .node [(7, .node []), (15, .node [])]
theorem tree11112 : Closed state11112 := by
  apply closeTree state11112 [] cert11112
  · simp
  · decide
def state11131 := stateFrom [27, 13, 2, 0] 302516260 134438920
def cert11131 : SearchTree := .node [(8, .node [])]
theorem tree11131 : Closed state11131 := by
  apply closeTree state11131 [] cert11131
  · simp
  · decide
def state11148 := stateFrom [29, 13, 2, 0] 403179532 537092098
def cert11148 : SearchTree := .node [(10, .node [])]
theorem tree11148 : Closed state11148 := by
  apply closeTree state11148 [] cert11148
  · simp
  · decide
def state11149 := stateFrom [13, 2, 0] 268961796 139264
def cert11149 : SearchTree := .node [(14, .node []), (17, .node [(6, .node []), (24, .node [])]), (18, .node [(29, .node [])]), (20, .node [(1, .node [])]), (21, .hole 0), (22, .hole 1), (23, .hole 2), (25, .hole 3), (26, .hole 4), (27, .hole 5), (29, .hole 6)]
theorem tree11149 : Closed state11149 := by
  apply closeTree state11149 [state10999, state11029, state11067, state11086, state11112, state11131, state11148] cert11149
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree10999
    · exact tree11029
    · exact tree11067
    · exact tree11086
    · exact tree11112
    · exact tree11131
    · exact tree11148
  · decide
def state11207 := stateFrom [19, 14, 2, 0] 268840964 34162720
def cert11207 : SearchTree := .node [(1, .node [])]
theorem tree11207 : Closed state11207 := by
  apply closeTree state11207 [] cert11207
  · simp
  · decide
def state11230 := stateFrom [20, 14, 2, 0] 268701700 17908800
def cert11230 : SearchTree := .node [(5, .node []), (16, .node []), (17, .node []), (29, .node [])]
theorem tree11230 : Closed state11230 := by
  apply closeTree state11230 [] cert11230
  · simp
  · decide
def state11250 := stateFrom [21, 14, 2, 0] 269228036 10568320
def cert11250 : SearchTree := .node [(9, .node [])]
theorem tree11250 : Closed state11250 := by
  apply closeTree state11250 [] cert11250
  · simp
  · decide
def state11271 := stateFrom [22, 14, 2, 0] 269751300 4276480
def cert11271 : SearchTree := .node [(16, .node []), (24, .node [])]
theorem tree11271 : Closed state11271 := by
  apply closeTree state11271 [] cert11271
  · simp
  · decide
def state11298 := stateFrom [24, 14, 2, 0] 272896260 17908800
def cert11298 : SearchTree := .node [(6, .node []), (16, .node []), (26, .node [])]
theorem tree11298 : Closed state11298 := by
  apply closeTree state11298 [] cert11298
  · simp
  · decide
def state11314 := stateFrom [25, 14, 2, 0] 277090436 34162720
def cert11314 : SearchTree := .node [(16, .node [])]
theorem tree11314 : Closed state11314 := by
  apply closeTree state11314 [] cert11314
  · simp
  · decide
end E34C.Sorted30
