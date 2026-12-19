import Sorted34Compact50Bundle

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state30629 := stateFrom [19, 6, 2, 0] 5368840212 271097920
def cert30629 : SearchTree := .node [(5, .node []), (8, .node [(10, .node [])]), (10, .node []), (15, .hole 0), (22, .node []), (23, .node [])]
theorem tree30629 : Closed state30629 := by
  apply closeTree state30629 [state30611] cert30629
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree30611
  · decide
def state30703 := stateFrom [17, 24, 22, 20, 6, 2, 0] 5369167892 3117997288
def cert30703 : SearchTree := .node [(1, .node [(15, .node []), (21, .node [])]), (15, .node [(21, .node [])]), (21, .node [(33, .node [])]), (33, .node [])]
theorem tree30703 : Closed state30703 := by
  apply closeTree state30703 [] cert30703
  · simp
  · decide
def state30752 := stateFrom [30, 24, 22, 20, 6, 2, 0] 5369036820 357586240
def cert30752 : SearchTree := .node [(12, .node [(13, .node [])]), (13, .node [(14, .node [])]), (14, .node [])]
theorem tree30752 : Closed state30752 := by
  apply closeTree state30752 [] cert30752
  · simp
  · decide
def state30761 := stateFrom [33, 24, 22, 20, 6, 2, 0] 13958971414 2616229576
def cert30761 : SearchTree := .node [(17, .node [])]
theorem tree30761 : Closed state30761 := by
  apply closeTree state30761 [] cert30761
  · simp
  · decide
def state30762 := stateFrom [24, 22, 20, 6, 2, 0] 5369036820 290477120
def cert30762 : SearchTree := .node [(9, .node [(7, .node [])]), (17, .hole 0), (19, .node [(23, .node [])]), (25, .node [(7, .node []), (23, .node [])]), (30, .hole 1), (33, .hole 2)]
theorem tree30762 : Closed state30762 := by
  apply closeTree state30762 [state30703, state30752, state30761] cert30762
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree30703
    · exact tree30752
    · exact tree30761
  · decide
def state30771 := stateFrom [22, 20, 6, 2, 0] 5369036820 273698880
def cert30771 : SearchTree := .node [(24, .hole 0), (31, .node [])]
theorem tree30771 : Closed state30771 := by
  apply closeTree state30771 [state30762] cert30771
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree30762
  · decide
def state30778 := stateFrom [24, 20, 6, 2, 0] 5369036820 290477120
def cert30778 : SearchTree := .node []
theorem tree30778 : Closed state30778 := by
  apply closeTree state30778 [] cert30778
  · simp
  · decide
def state30787 := stateFrom [29, 20, 6, 2, 0] 5410982420 940589280
def cert30787 : SearchTree := .node [(31, .node [])]
theorem tree30787 : Closed state30787 := by
  apply closeTree state30787 [] cert30787
  · simp
  · decide
def state30789 := stateFrom [31, 20, 6, 2, 0] 5410982420 2953855080
def cert30789 : SearchTree := .node []
theorem tree30789 : Closed state30789 := by
  apply closeTree state30789 [] cert30789
  · simp
  · decide
def state30791 := stateFrom [20, 6, 2, 0] 5369036820 269500480
def cert30791 : SearchTree := .node [(5, .node [(22, .node [])]), (8, .node []), (13, .node [(22, .node [(25, .node [])])]), (19, .node []), (22, .hole 0), (23, .node []), (24, .hole 1), (29, .hole 2), (31, .hole 3)]
theorem tree30791 : Closed state30791 := by
  apply closeTree state30791 [state30771, state30778, state30787, state30789] cert30791
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree30771
    · exact tree30778
    · exact tree30787
    · exact tree30789
  · decide
def state30827 := stateFrom [22, 6, 2, 0] 5369774100 272961600
def cert30827 : SearchTree := .node [(5, .node []), (8, .node []), (13, .node []), (26, .node []), (31, .node [])]
theorem tree30827 : Closed state30827 := by
  apply closeTree state30827 [] cert30827
  · simp
  · decide
def state30864 := stateFrom [30, 10, 8, 23, 6, 2, 0] 5371371540 500325824
def cert30864 : SearchTree := .node [(9, .node [(26, .node [])]), (11, .node [(28, .node [])]), (26, .node []), (28, .node [])]
theorem tree30864 : Closed state30864 := by
  apply closeTree state30864 [] cert30864
  · simp
  · decide
def state30866 := stateFrom [10, 8, 23, 6, 2, 0] 5371371540 360844608
def cert30866 : SearchTree := .node [(13, .node [(9, .node [(26, .node [])]), (11, .node [(28, .node [])]), (26, .node []), (28, .node [])]), (30, .hole 0)]
theorem tree30866 : Closed state30866 := by
  apply closeTree state30866 [state30864] cert30866
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree30864
  · decide
def state30901 := stateFrom [30, 27, 8, 23, 6, 2, 0] 5371371540 2680299464
def cert30901 : SearchTree := .node [(9, .node [(26, .node [])]), (11, .node [(28, .node [])]), (26, .node []), (28, .node [])]
theorem tree30901 : Closed state30901 := by
  apply closeTree state30901 [] cert30901
  · simp
  · decide
def state30903 := stateFrom [27, 8, 23, 6, 2, 0] 5371371540 511839168
def cert30903 : SearchTree := .node [(13, .node [(9, .node [(26, .node [])]), (11, .node [(28, .node [])]), (26, .node []), (28, .node [])]), (30, .hole 0)]
theorem tree30903 : Closed state30903 := by
  apply closeTree state30903 [state30901] cert30903
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree30901
  · decide
def state30906 := stateFrom [8, 23, 6, 2, 0] 5371371540 344066368
def cert30906 : SearchTree := .node [(10, .hole 0), (27, .hole 1)]
theorem tree30906 : Closed state30906 := by
  apply closeTree state30906 [state30866, state30903] cert30906
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree30866
    · exact tree30903
  · decide
def state30926 := stateFrom [30, 19, 10, 23, 6, 2, 0] 5404369428 496684480
def cert30926 : SearchTree := .node [(5, .node []), (26, .node [])]
theorem tree30926 : Closed state30926 := by
  apply closeTree state30926 [] cert30926
  · simp
  · decide
def state30928 := stateFrom [19, 10, 23, 6, 2, 0] 5404369428 361401664
def cert30928 : SearchTree := .node [(9, .node [(5, .node []), (18, .node [])]), (13, .node [(22, .node []), (26, .node [])]), (30, .hole 0)]
theorem tree30928 : Closed state30928 := by
  apply closeTree state30928 [state30926] cert30928
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree30926
  · decide
def state30959 := stateFrom [30, 25, 10, 23, 6, 2, 0] 5371371540 1066553312
def cert30959 : SearchTree := .node [(9, .node [(26, .node [])]), (11, .node [(28, .node [])]), (26, .node []), (28, .node [])]
theorem tree30959 : Closed state30959 := by
  apply closeTree state30959 [] cert30959
  · simp
  · decide
def state30961 := stateFrom [25, 10, 23, 6, 2, 0] 5371371540 394399552
def cert30961 : SearchTree := .node [(13, .node [(9, .node [(26, .node [])]), (11, .node [(28, .node [])]), (26, .node []), (28, .node [])]), (30, .hole 0)]
theorem tree30961 : Closed state30961 := by
  apply closeTree state30961 [state30959] cert30961
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree30959
  · decide
def state30964 := stateFrom [10, 23, 6, 2, 0] 5370814484 360844608
def cert30964 : SearchTree := .node [(19, .hole 0), (25, .hole 1)]
theorem tree30964 : Closed state30964 := by
  apply closeTree state30964 [state30928, state30961] cert30964
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree30928
    · exact tree30961
  · decide
def state30991 := stateFrom [30, 27, 19, 23, 6, 2, 0] 5437923604 2609549000
def cert30991 : SearchTree := .node [(9, .node []), (22, .node [])]
theorem tree30991 : Closed state30991 := by
  apply closeTree state30991 [] cert30991
  · simp
  · decide
def state30993 := stateFrom [27, 19, 23, 6, 2, 0] 5437923604 445287104
def cert30993 : SearchTree := .node [(13, .node [(5, .node []), (9, .node [])]), (26, .node [(18, .node []), (22, .node [])]), (30, .hole 0)]
theorem tree30993 : Closed state30993 := by
  apply closeTree state30993 [state30991] cert30993
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree30991
  · decide
def state30997 := stateFrom [19, 23, 6, 2, 0] 5370814484 277514304
def cert30997 : SearchTree := .node [(27, .hole 0)]
theorem tree30997 : Closed state30997 := by
  apply closeTree state30997 [state30993] cert30997
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree30993
  · decide
def state31036 := stateFrom [30, 27, 25, 23, 6, 2, 0] 5371371540 3145862888
def cert31036 : SearchTree := .node [(9, .node [(26, .node [])]), (11, .node [(28, .node [])]), (26, .node []), (28, .node [])]
theorem tree31036 : Closed state31036 := by
  apply closeTree state31036 [] cert31036
  · simp
  · decide
end E34C.Sorted34

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state31038 := stateFrom [27, 25, 23, 6, 2, 0] 5371371540 444730048
def cert31038 : SearchTree := .node [(13, .node [(9, .node [(26, .node [])]), (11, .node [(28, .node [])]), (26, .node []), (28, .node [])]), (30, .hole 0)]
theorem tree31038 : Closed state31038 := by
  apply closeTree state31038 [state31036] cert31038
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree31036
  · decide
def state31041 := stateFrom [25, 23, 6, 2, 0] 5371371540 310512192
def cert31041 : SearchTree := .node [(27, .hole 0)]
theorem tree31041 : Closed state31041 := by
  apply closeTree state31041 [state31038] cert31041
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree31038
  · decide
def state31048 := stateFrom [23, 6, 2, 0] 5370814484 276957248
def cert31048 : SearchTree := .node [(8, .hole 0), (10, .hole 1), (19, .hole 2), (25, .hole 3), (27, .node [])]
theorem tree31048 : Closed state31048 := by
  apply closeTree state31048 [state30906, state30964, state30997, state31041] cert31048
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree30906
    · exact tree30964
    · exact tree30997
    · exact tree31041
  · decide
def state31089 := stateFrom [24, 6, 2, 0] 5372907540 285541440
def cert31089 : SearchTree := .node [(10, .node []), (26, .node [(28, .node [])]), (28, .node [])]
theorem tree31089 : Closed state31089 := by
  apply closeTree state31089 [] cert31089
  · simp
  · decide
def state31141 := stateFrom [27, 25, 6, 2, 0] 5379205140 436765376
def cert31141 : SearchTree := .node [(29, .node [(11, .node []), (30, .node [(28, .node [])])])]
theorem tree31141 : Closed state31141 := by
  apply closeTree state31141 [] cert31141
  · simp
  · decide
def state31145 := stateFrom [25, 6, 2, 0] 5377099796 302547520
def cert31145 : SearchTree := .node [(8, .node [(29, .node [(30, .node [])])]), (14, .node []), (17, .node []), (27, .hole 0), (29, .node [])]
theorem tree31145 : Closed state31145 := by
  apply closeTree state31145 [state31141] cert31145
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree31141
  · decide
def state31203 := stateFrom [26, 6, 2, 0] 5385487380 336609600
def cert31203 : SearchTree := .node [(8, .node []), (9, .node []), (16, .node [(28, .node [])]), (22, .node []), (28, .node []), (33, .node [])]
theorem tree31203 : Closed state31203 := by
  apply closeTree state31203 [] cert31203
  · simp
  · decide
def state31240 := stateFrom [10, 27, 6, 2, 0] 5402395156 488646080
def cert31240 : SearchTree := .node []
theorem tree31240 : Closed state31240 := by
  apply closeTree state31240 [] cert31240
  · simp
  · decide
def state31247 := stateFrom [18, 27, 6, 2, 0] 5406462484 405086400
def cert31247 : SearchTree := .node []
theorem tree31247 : Closed state31247 := by
  apply closeTree state31247 [] cert31247
  · simp
  · decide
def state31253 := stateFrom [23, 27, 6, 2, 0] 5402395156 413149376
def cert31253 : SearchTree := .node []
theorem tree31253 : Closed state31253 := by
  apply closeTree state31253 [] cert31253
  · simp
  · decide
def state31274 := stateFrom [29, 27, 6, 2, 0] 5410654740 941629664
def cert31274 : SearchTree := .node [(31, .node [(9, .node [(5, .node []), (7, .node [])])])]
theorem tree31274 : Closed state31274 := by
  apply closeTree state31274 [] cert31274
  · simp
  · decide
def state31275 := stateFrom [31, 27, 6, 2, 0] 5402264084 3089113320
def cert31275 : SearchTree := .node []
theorem tree31275 : Closed state31275 := by
  apply closeTree state31275 [] cert31275
  · simp
  · decide
def state31276 := stateFrom [27, 6, 2, 0] 5402264084 404758720
def cert31276 : SearchTree := .node [(8, .node [(10, .node [(30, .node [(13, .node [])])]), (23, .node [(30, .node [(13, .node []), (28, .node [])])])]), (10, .hole 0), (18, .hole 1), (23, .hole 2), (29, .hole 3), (31, .hole 4)]
theorem tree31276 : Closed state31276 := by
  apply closeTree state31276 [state31240, state31247, state31253, state31274, state31275] cert31276
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree31240
    · exact tree31247
    · exact tree31253
    · exact tree31274
    · exact tree31275
  · decide
def state31301 := stateFrom [28, 6, 2, 0] 5435818260 272633920
def cert31301 : SearchTree := .node [(17, .node []), (19, .node []), (24, .node [])]
theorem tree31301 : Closed state31301 := by
  apply closeTree state31301 [] cert31301
  · simp
  · decide
def state31351 := stateFrom [13, 29, 6, 2, 0] 5503254676 815802464
def cert31351 : SearchTree := .node [(22, .node [(16, .node [])]), (31, .node [(16, .node [])])]
theorem tree31351 : Closed state31351 := by
  apply closeTree state31351 [] cert31351
  · simp
  · decide
def state31368 := stateFrom [22, 29, 6, 2, 0] 5503254676 818960480
def cert31368 : SearchTree := .node [(31, .node [(16, .node [])])]
theorem tree31368 : Closed state31368 := by
  apply closeTree state31368 [] cert31368
  · simp
  · decide
def state31400 := stateFrom [31, 29, 6, 2, 0] 5536481940 2961180776
def cert31400 : SearchTree := .node [(33, .node [(7, .node [(5, .node []), (16, .node [])]), (30, .node [(28, .node [])])])]
theorem tree31400 : Closed state31400 := by
  apply closeTree state31400 [] cert31400
  · simp
  · decide
def state31402 := stateFrom [29, 6, 2, 0] 5502926996 813697120
def cert31402 : SearchTree := .node [(8, .node []), (10, .node [(25, .node [(15, .node [(11, .node [])]), (19, .node [])])]), (13, .hole 0), (22, .hole 1), (25, .node []), (31, .hole 2), (33, .node [])]
theorem tree31402 : Closed state31402 := by
  apply closeTree state31402 [state31351, state31368, state31400] cert31402
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree31351
    · exact tree31368
    · exact tree31400
  · decide
def state31464 := stateFrom [27, 31, 6, 2, 0] 5907685428 2583691976
def cert31464 : SearchTree := .node []
theorem tree31464 : Closed state31464 := by
  apply closeTree state31464 [] cert31464
  · simp
  · decide
def state31465 := stateFrom [33, 31, 6, 2, 0] 6039797940 11039408714
def cert31465 : SearchTree := .node []
theorem tree31465 : Closed state31465 := by
  apply closeTree state31465 [] cert31465
  · simp
  · decide
def state31466 := stateFrom [31, 6, 2, 0] 5905580084 2449474120
def cert31466 : SearchTree := .node [(1, .node [(33, .node [])]), (8, .node []), (10, .node []), (11, .node []), (13, .node []), (23, .node []), (26, .node []), (27, .hole 0), (33, .hole 1)]
theorem tree31466 : Closed state31466 := by
  apply closeTree state31466 [state31464, state31465] cert31466
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree31464
    · exact tree31465
  · decide
def state31522 := stateFrom [33, 6, 2, 0] 7516192796 8992587970
def cert31522 : SearchTree := .node [(1, .node []), (8, .node []), (9, .node []), (10, .node []), (16, .node []), (29, .node [])]
theorem tree31522 : Closed state31522 := by
  apply closeTree state31522 [] cert31522
  · simp
  · decide
def state31523 := stateFrom [6, 2, 0] 5368709140 268435520
def cert31523 : SearchTree := .node [(7, .hole 0), (9, .hole 1), (11, .hole 2), (12, .hole 3), (13, .hole 4), (14, .node [(10, .node []), (16, .node [(18, .node [])]), (18, .node [])]), (15, .hole 5), (16, .hole 6), (17, .hole 7), (19, .hole 8), (20, .hole 9), (22, .hole 10), (23, .hole 11), (24, .hole 12), (25, .hole 13), (26, .hole 14), (27, .hole 15), (28, .hole 16), (29, .hole 17), (31, .hole 18), (33, .hole 19)]
theorem tree31523 : Closed state31523 := by
  apply closeTree state31523 [state30022, state30128, state30206, state30299, state30373, state30484, state30513, state30550, state30629, state30791, state30827, state31048, state31089, state31145, state31203, state31276, state31301, state31402, state31466, state31522] cert31523
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree30022
    · exact tree30128
    · exact tree30206
    · exact tree30299
    · exact tree30373
    · exact tree30484
    · exact tree30513
    · exact tree30550
    · exact tree30629
    · exact tree30791
    · exact tree30827
    · exact tree31048
    · exact tree31089
    · exact tree31145
    · exact tree31203
    · exact tree31276
    · exact tree31301
    · exact tree31402
    · exact tree31466
    · exact tree31522
  · decide
def state31577 := stateFrom [13, 8, 7, 2, 0] 5100273764 8801757570
def cert31577 : SearchTree := .node []
theorem tree31577 : Closed state31577 := by
  apply closeTree state31577 [] cert31577
  · simp
  · decide
def state31587 := stateFrom [8, 7, 2, 0] 5100273764 8791261570
def cert31587 : SearchTree := .node [(3, .node []), (10, .node [(12, .node []), (13, .node [(32, .node [])])]), (11, .node [(13, .node [])]), (12, .node []), (13, .hole 0)]
theorem tree31587 : Closed state31587 := by
  apply closeTree state31587 [state31577] cert31587
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree31577
  · decide
def state31683 := stateFrom [20, 11, 7, 2, 0] 4867498532 1217742992
def cert31683 : SearchTree := .node []
theorem tree31683 : Closed state31683 := by
  apply closeTree state31683 [] cert31683
  · simp
  · decide
def state31690 := stateFrom [11, 7, 2, 0] 4865393188 1216350352
def cert31690 : SearchTree := .node [(6, .node [(8, .node [])]), (8, .node [(10, .node [])]), (10, .node []), (12, .node []), (13, .node []), (16, .node []), (20, .hole 0)]
theorem tree31690 : Closed state31690 := by
  apply closeTree state31690 [state31683] cert31690
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree31683
  · decide
def state31741 := stateFrom [30, 13, 7, 2, 0] 4840359972 1478500560
def cert31741 : SearchTree := .node []
theorem tree31741 : Closed state31741 := by
  apply closeTree state31741 [] cert31741
  · simp
  · decide
end E34C.Sorted34
