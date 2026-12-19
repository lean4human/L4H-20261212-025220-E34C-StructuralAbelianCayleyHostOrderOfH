import Sorted35Compact20Bundle

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state12267 := stateFrom [16, 7, 1, 0] 17717821506 336134784
def cert12267 : SearchTree := .node [(10, .node []), (11, .node [(12, .node [])]), (12, .node []), (13, .node []), (17, .node []), (22, .node []), (28, .node []), (31, .hole 0)]
theorem tree12267 : Closed state12267 := by
  apply closeTree state12267 [state12266] cert12267
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree12266
  · decide
def state12296 := stateFrom [17, 7, 1, 0] 17717329986 302384256
def cert12296 : SearchTree := .node [(8, .node []), (12, .node []), (18, .node []), (23, .node []), (33, .node [])]
theorem tree12296 : Closed state12296 := by
  apply closeTree state12296 [] cert12296
  · simp
  · decide
def state12338 := stateFrom [20, 19, 7, 1, 0] 17721335874 278499456
def cert12338 : SearchTree := .node []
theorem tree12338 : Closed state12338 := by
  apply closeTree state12338 [] cert12338
  · simp
  · decide
def state12364 := stateFrom [17, 25, 24, 19, 7, 1, 0] 18790875234 9051905412
def cert12364 : SearchTree := .node [(11, .node [(22, .node [])]), (16, .node []), (22, .node [])]
theorem tree12364 : Closed state12364 := by
  apply closeTree state12364 [] cert12364
  · simp
  · decide
def state12373 := stateFrom [34, 25, 24, 19, 7, 1, 0] 18790875234 9120096132
def cert12373 : SearchTree := .node [(28, .node []), (33, .node [])]
theorem tree12373 : Closed state12373 := by
  apply closeTree state12373 [] cert12373
  · simp
  · decide
def state12374 := stateFrom [25, 24, 19, 7, 1, 0] 18790875234 327752832
def cert12374 : SearchTree := .node [(5, .node [(4, .node []), (10, .node []), (11, .node [(22, .node [])]), (22, .node [])]), (17, .hole 0), (34, .hole 1)]
theorem tree12374 : Closed state12374 := by
  apply closeTree state12374 [state12364, state12373] cert12374
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree12364
    · exact tree12373
  · decide
def state12378 := stateFrom [24, 19, 7, 1, 0] 18790875234 294197376
def cert12378 : SearchTree := .node [(25, .hole 0)]
theorem tree12378 : Closed state12378 := by
  apply closeTree state12378 [state12374] cert12378
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree12374
  · decide
def state12381 := stateFrom [25, 19, 7, 1, 0] 17717133378 327752832
def cert12381 : SearchTree := .node []
theorem tree12381 : Closed state12381 := by
  apply closeTree state12381 [] cert12381
  · simp
  · decide
def state12385 := stateFrom [19, 7, 1, 0] 17717133378 277418112
def cert12385 : SearchTree := .node [(8, .node [(13, .node [(11, .node []), (17, .node [(23, .node [])]), (29, .node [(23, .node [])])])]), (13, .node []), (20, .hole 0), (24, .hole 1), (25, .hole 2)]
theorem tree12385 : Closed state12385 := by
  apply closeTree state12385 [state12338, state12378, state12381] cert12385
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree12338
    · exact tree12378
    · exact tree12381
  · decide
def state12421 := stateFrom [20, 7, 1, 0] 17717329986 273719424
def cert12421 : SearchTree := .node [(8, .node []), (23, .node [(26, .node [(3, .node [(9, .node [])]), (16, .node [])])]), (26, .node [])]
theorem tree12421 : Closed state12421 := by
  apply closeTree state12421 [] cert12421
  · simp
  · decide
def state12483 := stateFrom [34, 27, 22, 21, 7, 1, 0] 18791563362 9074406276
def cert12483 : SearchTree := .node [(14, .node [])]
theorem tree12483 : Closed state12483 := by
  apply closeTree state12483 [] cert12483
  · simp
  · decide
def state12484 := stateFrom [27, 22, 21, 7, 1, 0] 18791563362 476078976
def cert12484 : SearchTree := .node [(5, .node [(10, .node []), (11, .node [(25, .node [])]), (25, .node [])]), (29, .node [(9, .node []), (14, .node [])]), (34, .hole 0)]
theorem tree12484 : Closed state12484 := by
  apply closeTree state12484 [state12483] cert12484
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree12483
  · decide
def state12488 := stateFrom [22, 21, 7, 1, 0] 17717821506 274751616
def cert12488 : SearchTree := .node [(27, .hole 0)]
theorem tree12488 : Closed state12488 := by
  apply closeTree state12488 [state12484] cert12488
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree12484
  · decide
def state12500 := stateFrom [21, 7, 1, 0] 17717821506 270549120
def cert12500 : SearchTree := .node [(8, .node []), (13, .node []), (22, .hole 0), (26, .node []), (27, .node []), (31, .node []), (33, .node [])]
theorem tree12500 : Closed state12500 := by
  apply closeTree state12500 [state12488] cert12500
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree12488
  · decide
def state12553 := stateFrom [22, 7, 1, 0] 17718853698 273719424
def cert12553 : SearchTree := .node [(8, .node []), (13, .node []), (16, .node []), (23, .node []), (28, .node [])]
theorem tree12553 : Closed state12553 := by
  apply closeTree state12553 [] cert12553
  · simp
  · decide
def state12609 := stateFrom [23, 7, 1, 0] 17720942658 277418112
def cert12609 : SearchTree := .node [(8, .node []), (10, .node []), (15, .node []), (17, .node []), (18, .node []), (20, .node []), (24, .node []), (33, .node [])]
theorem tree12609 : Closed state12609 := by
  apply closeTree state12609 [] cert12609
  · simp
  · decide
def state12671 := stateFrom [23, 31, 19, 25, 7, 1, 0] 17741912130 12252554676
def cert12671 : SearchTree := .node [(17, .node [(22, .node [])]), (22, .node [])]
theorem tree12671 : Closed state12671 := by
  apply closeTree state12671 [] cert12671
  · simp
  · decide
def state12679 := stateFrom [29, 31, 19, 25, 7, 1, 0] 17741912130 12118336692
def cert12679 : SearchTree := .node [(5, .node []), (17, .node []), (28, .node [])]
theorem tree12679 : Closed state12679 := by
  apply closeTree state12679 [] cert12679
  · simp
  · decide
def state12691 := stateFrom [34, 31, 19, 25, 7, 1, 0] 17741912130 16611510204
def cert12691 : SearchTree := .node [(5, .node []), (10, .node []), (22, .node []), (33, .node [])]
theorem tree12691 : Closed state12691 := by
  apply closeTree state12691 [] cert12691
  · simp
  · decide
def state12692 := stateFrom [31, 19, 25, 7, 1, 0] 17741912130 3524199600
def cert12692 : SearchTree := .node [(11, .node [(5, .node []), (10, .node []), (17, .node [(22, .node [])]), (22, .node [])]), (23, .hole 0), (29, .hole 1), (34, .hole 2)]
theorem tree12692 : Closed state12692 := by
  apply closeTree state12692 [state12671, state12679, state12691] cert12692
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree12671
    · exact tree12679
    · exact tree12691
  · decide
def state12694 := stateFrom [19, 25, 7, 1, 0] 17741912130 302974080
def cert12694 : SearchTree := .node [(31, .hole 0)]
theorem tree12694 : Closed state12694 := by
  apply closeTree state12694 [state12692] cert12694
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree12692
  · decide
def state12703 := stateFrom [25, 7, 1, 0] 17733519426 302384256
def cert12703 : SearchTree := .node [(19, .hole 0), (31, .node [])]
theorem tree12703 : Closed state12703 := by
  apply closeTree state12703 [state12694] cert12703
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree12694
  · decide
def state12726 := stateFrom [26, 7, 1, 0] 17750295618 336134784
def cert12726 : SearchTree := .node [(8, .node []), (20, .node []), (27, .node []), (32, .node [])]
theorem tree12726 : Closed state12726 := by
  apply closeTree state12726 [] cert12726
  · simp
  · decide
def state12759 := stateFrom [27, 7, 1, 0] 17783849538 403734912
def cert12759 : SearchTree := .node [(8, .node []), (13, .node []), (17, .node []), (18, .node []), (28, .node []), (33, .node [])]
theorem tree12759 : Closed state12759 := by
  apply closeTree state12759 [] cert12759
  · simp
  · decide
def state12804 := stateFrom [28, 7, 1, 0] 17850958146 270549120
def cert12804 : SearchTree := .node [(13, .node []), (15, .node []), (20, .node []), (22, .node [])]
theorem tree12804 : Closed state12804 := by
  apply closeTree state12804 [] cert12804
  · simp
  · decide
end E34C.Sorted35

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state12877 := stateFrom [17, 31, 13, 30, 7, 1, 0] 17733912642 3538515120
def cert12877 : SearchTree := .node [(16, .node [(23, .node [])]), (23, .node [(28, .node [])]), (28, .node [])]
theorem tree12877 : Closed state12877 := by
  apply closeTree state12877 [] cert12877
  · simp
  · decide
def state12899 := stateFrom [34, 31, 13, 30, 7, 1, 0] 17733912642 16523489724
def cert12899 : SearchTree := .node [(5, .node [(28, .node [])]), (16, .node [(23, .node [])]), (23, .node [(28, .node [])]), (28, .node [])]
theorem tree12899 : Closed state12899 := by
  apply closeTree state12899 [] cert12899
  · simp
  · decide
def state12900 := stateFrom [31, 13, 30, 7, 1, 0] 17733912642 3502256304
def cert12900 : SearchTree := .node [(11, .node [(5, .node [(28, .node [])]), (10, .node []), (22, .node []), (28, .node [])]), (17, .hole 0), (34, .hole 1)]
theorem tree12900 : Closed state12900 := by
  apply closeTree state12900 [state12877, state12899] cert12900
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree12877
    · exact tree12899
  · decide
def state12902 := stateFrom [13, 30, 7, 1, 0] 17717133378 1354772640
def cert12902 : SearchTree := .node [(31, .hole 0)]
theorem tree12902 : Closed state12902 := by
  apply closeTree state12902 [state12900] cert12902
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree12900
  · decide
def state12920 := stateFrom [22, 30, 7, 1, 0] 17852039490 1356886176
def cert12920 : SearchTree := .node []
theorem tree12920 : Closed state12920 := by
  apply closeTree state12920 [] cert12920
  · simp
  · decide
def state12925 := stateFrom [24, 30, 7, 1, 0] 17717133378 1367349408
def cert12925 : SearchTree := .node []
theorem tree12925 : Closed state12925 := by
  apply closeTree state12925 [] cert12925
  · simp
  · decide
def state12928 := stateFrom [27, 30, 7, 1, 0] 22012788810 1551897504
def cert12928 : SearchTree := .node []
theorem tree12928 : Closed state12928 := by
  apply closeTree state12928 [] cert12928
  · simp
  · decide
def state12930 := stateFrom [28, 30, 7, 1, 0] 26308788294 1484788128
def cert12930 : SearchTree := .node []
theorem tree12930 : Closed state12930 := by
  apply closeTree state12930 [] cert12930
  · simp
  · decide
def state12932 := stateFrom [31, 30, 7, 1, 0] 17733519426 3498053808
def cert12932 : SearchTree := .node []
theorem tree12932 : Closed state12932 := by
  apply closeTree state12932 [] cert12932
  · simp
  · decide
def state12933 := stateFrom [32, 30, 7, 1, 0] 26340230214 7793021112
def cert12933 : SearchTree := .node []
theorem tree12933 : Closed state12933 := by
  apply closeTree state12933 [] cert12933
  · simp
  · decide
def state12934 := stateFrom [30, 7, 1, 0] 17716740162 1350570144
def cert12934 : SearchTree := .node [(3, .node []), (5, .node []), (8, .node []), (9, .node []), (10, .node []), (13, .hole 0), (16, .node []), (17, .node []), (20, .node []), (22, .hole 1), (24, .hole 2), (27, .hole 3), (28, .hole 4), (31, .hole 5), (32, .hole 6)]
theorem tree12934 : Closed state12934 := by
  apply closeTree state12934 [state12902, state12920, state12925, state12928, state12930, state12932, state12933] cert12934
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree12902
    · exact tree12920
    · exact tree12925
    · exact tree12928
    · exact tree12930
    · exact tree12932
    · exact tree12933
  · decide
def state12980 := stateFrom [12, 31, 7, 1, 0] 18791071842 2441091216
def cert12980 : SearchTree := .node [(13, .node [])]
theorem tree12980 : Closed state12980 := by
  apply closeTree state12980 [] cert12980
  · simp
  · decide
def state12986 := stateFrom [13, 31, 7, 1, 0] 18790875234 2445293712
def cert12986 : SearchTree := .node []
theorem tree12986 : Closed state12986 := by
  apply closeTree state12986 [] cert12986
  · simp
  · decide
def state12992 := stateFrom [19, 31, 7, 1, 0] 18798874722 2433681552
def cert12992 : SearchTree := .node []
theorem tree12992 : Closed state12992 := by
  apply closeTree state12992 [] cert12992
  · simp
  · decide
def state12997 := stateFrom [25, 31, 7, 1, 0] 18790875234 2466253968
def cert12997 : SearchTree := .node []
theorem tree12997 : Closed state12997 := by
  apply closeTree state12997 [] cert12997
  · simp
  · decide
def state12999 := stateFrom [26, 31, 7, 1, 0] 18791071842 2533363344
def cert12999 : SearchTree := .node []
theorem tree12999 : Closed state12999 := by
  apply closeTree state12999 [] cert12999
  · simp
  · decide
def state13001 := stateFrom [32, 31, 7, 1, 0] 18824037474 6727665816
def cert13001 : SearchTree := .node []
theorem tree13001 : Closed state13001 := by
  apply closeTree state13001 [] cert13001
  · simp
  · decide
def state13002 := stateFrom [31, 7, 1, 0] 18790482018 2432698512
def cert13002 : SearchTree := .node [(8, .node [(25, .node [(17, .node [(11, .node [])]), (23, .node [(11, .node [])]), (29, .node [(11, .node [])])])]), (12, .hole 0), (13, .hole 1), (19, .hole 2), (25, .hole 3), (26, .hole 4), (32, .hole 5)]
theorem tree13002 : Closed state13002 := by
  apply closeTree state13002 [state12980, state12986, state12992, state12997, state12999, state13001] cert13002
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree12980
    · exact tree12986
    · exact tree12992
    · exact tree12997
    · exact tree12999
    · exact tree13001
  · decide
def state13044 := stateFrom [32, 7, 1, 0] 19864223826 4596958344
def cert13044 : SearchTree := .node [(3, .node []), (8, .node []), (13, .node []), (28, .node []), (33, .node [])]
theorem tree13044 : Closed state13044 := by
  apply closeTree state13044 [] cert13044
  · simp
  · decide
def state13088 := stateFrom [33, 7, 1, 0] 22011707466 8925479556
def cert13088 : SearchTree := .node [(8, .node []), (10, .node []), (11, .node []), (13, .node []), (20, .node []), (23, .node []), (27, .node [])]
theorem tree13088 : Closed state13088 := by
  apply closeTree state13088 [] cert13088
  · simp
  · decide
def state13089 := stateFrom [7, 1, 0] 17716740162 268435584
def cert13089 : SearchTree := .node [(9, .hole 0), (10, .node [(8, .node []), (16, .node []), (33, .node [])]), (11, .hole 1), (12, .hole 2), (14, .hole 3), (15, .hole 4), (16, .hole 5), (17, .hole 6), (19, .hole 7), (20, .hole 8), (21, .hole 9), (22, .hole 10), (23, .hole 11), (24, .node [(8, .node []), (19, .node []), (33, .node [])]), (25, .hole 12), (26, .hole 13), (27, .hole 14), (28, .hole 15), (30, .hole 16), (31, .hole 17), (32, .hole 18), (33, .hole 19)]
theorem tree13089 : Closed state13089 := by
  apply closeTree state13089 [state11902, state12025, state12086, state12175, state12217, state12267, state12296, state12385, state12421, state12500, state12553, state12609, state12703, state12726, state12759, state12804, state12934, state13002, state13044, state13088] cert13089
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree11902
    · exact tree12025
    · exact tree12086
    · exact tree12175
    · exact tree12217
    · exact tree12267
    · exact tree12296
    · exact tree12385
    · exact tree12421
    · exact tree12500
    · exact tree12553
    · exact tree12609
    · exact tree12703
    · exact tree12726
    · exact tree12759
    · exact tree12804
    · exact tree12934
    · exact tree13002
    · exact tree13044
    · exact tree13088
  · decide
def state13170 := stateFrom [11, 8, 1, 0] 17481860226 4445964552
def cert13170 : SearchTree := .node [(9, .node []), (12, .node []), (15, .node []), (18, .node []), (21, .node []), (27, .node [])]
theorem tree13170 : Closed state13170 := by
  apply closeTree state13170 [] cert13170
  · simp
  · decide
def state13228 := stateFrom [33, 12, 8, 1, 0] 17500753026 15174996252
def cert13228 : SearchTree := .node []
theorem tree13228 : Closed state13228 := by
  apply closeTree state13228 [] cert13228
  · simp
  · decide
def state13229 := stateFrom [12, 8, 1, 0] 17465084034 2290094352
def cert13229 : SearchTree := .node [(5, .node []), (9, .node []), (10, .node []), (13, .node []), (15, .node []), (19, .node []), (23, .node []), (32, .node []), (33, .hole 0)]
theorem tree13229 : Closed state13229 := by
  apply closeTree state13229 [state13228] cert13229
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree13228
  · decide
def state13282 := stateFrom [20, 14, 13, 8, 1, 0] 17993568450 1215947040
def cert13282 : SearchTree := .node [(23, .node [(16, .node []), (22, .node [])]), (28, .node [(22, .node [])]), (34, .node [(5, .node []), (33, .node [])])]
theorem tree13282 : Closed state13282 := by
  apply closeTree state13282 [] cert13282
  · simp
  · decide
def state13293 := stateFrom [14, 13, 8, 1, 0] 17993568450 1214275872
def cert13293 : SearchTree := .node [(20, .hole 0), (31, .node [])]
theorem tree13293 : Closed state13293 := by
  apply closeTree state13293 [state13282] cert13293
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree13282
  · decide
def state13322 := stateFrom [31, 13, 8, 1, 0] 17457090690 3359646000
def cert13322 : SearchTree := .node []
theorem tree13322 : Closed state13322 := by
  apply closeTree state13322 [] cert13322
  · simp
  · decide
def state13325 := stateFrom [13, 8, 1, 0] 17456697474 1212162336
def cert13325 : SearchTree := .node [(6, .node []), (9, .node []), (14, .hole 0), (15, .node []), (19, .node [(20, .node [])]), (20, .node []), (25, .node [(31, .node [])]), (31, .hole 1)]
theorem tree13325 : Closed state13325 := by
  apply closeTree state13325 [state13293, state13322] cert13325
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree13293
    · exact tree13322
  · decide
def state13373 := stateFrom [14, 8, 1, 0] 17452507266 673202496
def cert13373 : SearchTree := .node [(9, .node []), (15, .node []), (21, .node []), (27, .node []), (30, .node [])]
theorem tree13373 : Closed state13373 := by
  apply closeTree state13373 [] cert13373
  · simp
  · decide
def state13408 := stateFrom [20, 23, 9, 16, 8, 1, 0] 17451499650 6673742616
def cert13408 : SearchTree := .node [(6, .node []), (13, .node []), (27, .node [])]
theorem tree13408 : Closed state13408 := by
  apply closeTree state13408 [] cert13408
  · simp
  · decide
def state13422 := stateFrom [34, 23, 9, 16, 8, 1, 0] 17451499650 8855174916
def cert13422 : SearchTree := .node [(6, .node []), (13, .node []), (27, .node [])]
theorem tree13422 : Closed state13422 := by
  apply closeTree state13422 [] cert13422
  · simp
  · decide
end E34C.Sorted35
