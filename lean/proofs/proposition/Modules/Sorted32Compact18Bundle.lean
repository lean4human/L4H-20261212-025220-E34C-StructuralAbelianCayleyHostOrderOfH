import Sorted32Compact16Bundle

namespace E34C.Sorted32
set_option maxRecDepth 10000
def state11389 := stateFrom [29, 21, 1, 0] 2416971794 555747592
def cert11389 : SearchTree := .node [(9, .node [(25, .node [(4, .node [(3, .node [])]), (12, .node [(11, .node [])]), (16, .node [])])]), (17, .node []), (25, .hole 0), (30, .hole 1)]
theorem tree11389 : Closed state11389 := by
  apply closeTree state11389 [state11387, state11388] cert11389
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree11387
    · exact tree11388
  · decide
def state11406 := stateFrom [30, 21, 1, 0] 2685407242 1084230148
def cert11406 : SearchTree := .node [(18, .node []), (22, .node []), (24, .node [])]
theorem tree11406 : Closed state11406 := by
  apply closeTree state11406 [] cert11406
  · simp
  · decide
def state11407 := stateFrom [21, 1, 0] 2148536322 2099200
def cert11407 : SearchTree := .node [(23, .node [(3, .node []), (9, .node []), (24, .node [])]), (24, .node [(22, .node []), (25, .node []), (30, .node [])]), (25, .hole 0), (26, .hole 1), (28, .hole 2), (29, .hole 3), (30, .hole 4)]
theorem tree11407 : Closed state11407 := by
  apply closeTree state11407 [state11296, state11315, state11342, state11389, state11406] cert11407
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree11296
    · exact tree11315
    · exact tree11342
    · exact tree11389
    · exact tree11406
  · decide
def state11465 := stateFrom [26, 22, 1, 0] 2183137410 339739728
def cert11465 : SearchTree := .node [(15, .node []), (19, .node []), (23, .node [])]
theorem tree11465 : Closed state11465 := by
  apply closeTree state11465 [] cert11465
  · simp
  · decide
def state11499 := stateFrom [27, 22, 1, 0] 2216691778 138413088
def cert11499 : SearchTree := .node [(16, .node [(28, .node [])]), (23, .node []), (28, .node [])]
theorem tree11499 : Closed state11499 := by
  apply closeTree state11499 [] cert11499
  · simp
  · decide
def state11529 := stateFrom [28, 22, 1, 0] 2283800610 339739728
def cert11529 : SearchTree := .node [(7, .node [(23, .node [])]), (17, .node []), (23, .node [])]
theorem tree11529 : Closed state11529 := by
  apply closeTree state11529 [] cert11529
  · simp
  · decide
def state11554 := stateFrom [29, 22, 1, 0] 2418018322 574620808
def cert11554 : SearchTree := .node [(8, .node []), (18, .node []), (30, .node [])]
theorem tree11554 : Closed state11554 := by
  apply closeTree state11554 [] cert11554
  · simp
  · decide
def state11574 := stateFrom [30, 22, 1, 0] 2686453770 1094714628
def cert11574 : SearchTree := .node [(10, .node []), (19, .node []), (26, .node [])]
theorem tree11574 : Closed state11574 := by
  apply closeTree state11574 [] cert11574
  · simp
  · decide
def state11575 := stateFrom [22, 1, 0] 2149582850 4195328
def cert11575 : SearchTree := .node [(24, .node [(3, .node []), (13, .node [])]), (25, .node [(14, .node []), (23, .node []), (26, .node [])]), (26, .hole 0), (27, .hole 1), (28, .hole 2), (29, .hole 3), (30, .hole 4)]
theorem tree11575 : Closed state11575 := by
  apply closeTree state11575 [state11465, state11499, state11529, state11554, state11574] cert11575
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree11465
    · exact tree11499
    · exact tree11529
    · exact tree11554
    · exact tree11574
  · decide
def state11612 := stateFrom [26, 23, 1, 0] 2185233538 612368968
def cert11612 : SearchTree := .node [(16, .node []), (24, .node []), (27, .node []), (30, .node [])]
theorem tree11612 : Closed state11612 := by
  apply closeTree state11612 [] cert11612
  · simp
  · decide
def state11663 := stateFrom [29, 23, 1, 0] 2420114450 612368968
def cert11663 : SearchTree := .node [(7, .node []), (19, .node []), (24, .node []), (25, .node [(27, .node [])]), (27, .node []), (30, .node [])]
theorem tree11663 : Closed state11663 := by
  apply closeTree state11663 [] cert11663
  · simp
  · decide
def state11689 := stateFrom [30, 23, 1, 0] 2688549898 1115685508
def cert11689 : SearchTree := .node [(20, .node []), (26, .node [(27, .node [(3, .node [(6, .node []), (7, .node [])])])]), (27, .node [])]
theorem tree11689 : Closed state11689 := by
  apply closeTree state11689 [] cert11689
  · simp
  · decide
def state11690 := stateFrom [23, 1, 0] 2151678978 8389120
def cert11690 : SearchTree := .node [(25, .node [(3, .node []), (15, .node []), (17, .node [])]), (26, .hole 0), (27, .node [(17, .node []), (25, .node []), (29, .node [])]), (29, .hole 1), (30, .hole 2)]
theorem tree11690 : Closed state11690 := by
  apply closeTree state11690 [state11612, state11663, state11689] cert11690
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree11612
    · exact tree11663
    · exact tree11689
  · decide
def state11748 := stateFrom [28, 24, 1, 0] 2290090530 285212944
def cert11748 : SearchTree := .node [(15, .node []), (19, .node [(29, .node [])]), (25, .node []), (26, .node []), (29, .node [])]
theorem tree11748 : Closed state11748 := by
  apply closeTree state11748 [] cert11748
  · simp
  · decide
def state11780 := stateFrom [29, 24, 1, 0] 2424308242 687866152
def cert11780 : SearchTree := .node [(6, .node [(20, .node [(14, .node [])])]), (20, .node []), (25, .node []), (30, .node [])]
theorem tree11780 : Closed state11780 := by
  apply closeTree state11780 [] cert11780
  · simp
  · decide
def state11800 := stateFrom [30, 24, 1, 0] 2692743690 1157628228
def cert11800 : SearchTree := .node [(7, .node []), (21, .node []), (27, .node [])]
theorem tree11800 : Closed state11800 := by
  apply closeTree state11800 [] cert11800
  · simp
  · decide
def state11801 := stateFrom [24, 1, 0] 2155872770 16777472
def cert11801 : SearchTree := .node [(26, .node [(17, .node []), (27, .node [])]), (27, .node [(18, .node []), (25, .node [])]), (28, .hole 0), (29, .hole 1), (30, .hole 2)]
theorem tree11801 : Closed state11801 := by
  apply closeTree state11801 [state11748, state11780, state11800] cert11801
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree11748
    · exact tree11780
    · exact tree11800
  · decide
def state11853 := stateFrom [30, 25, 1, 0] 2701132042 1241514148
def cert11853 : SearchTree := .node [(22, .node [(26, .node [(3, .node [])])]), (26, .node [])]
theorem tree11853 : Closed state11853 := by
  apply closeTree state11853 [] cert11853
  · simp
  · decide
def state11854 := stateFrom [25, 1, 0] 2164261122 33554560
def cert11854 : SearchTree := .node [(27, .node [(10, .node []), (19, .node []), (28, .node [])]), (28, .node [(20, .node []), (23, .node []), (26, .node [])]), (30, .hole 0)]
theorem tree11854 : Closed state11854 := by
  apply closeTree state11854 [state11853] cert11854
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree11853
  · decide
end E34C.Sorted32

namespace E34C.Sorted32
set_option maxRecDepth 10000
def state11903 := stateFrom [29, 26, 1, 0] 2449473682 603979848
def cert11903 : SearchTree := .node [(22, .node [(30, .node [(7, .node [(3, .node []), (11, .node [])])])]), (24, .node []), (27, .node []), (30, .node [])]
theorem tree11903 : Closed state11903 := by
  apply closeTree state11903 [] cert11903
  · simp
  · decide
def state11928 := stateFrom [30, 26, 1, 0] 2717909130 1409286228
def cert11928 : SearchTree := .node [(5, .node []), (12, .node []), (23, .node []), (27, .node [])]
theorem tree11928 : Closed state11928 := by
  apply closeTree state11928 [] cert11928
  · simp
  · decide
def state11929 := stateFrom [26, 1, 0] 2181038210 67108928
def cert11929 : SearchTree := .node [(28, .node [(3, .node []), (21, .node []), (23, .node [])]), (29, .hole 0), (30, .hole 1)]
theorem tree11929 : Closed state11929 := by
  apply closeTree state11929 [state11903, state11928] cert11929
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree11903
    · exact tree11928
  · decide
def state11977 := stateFrom [28, 1, 0] 2281701410 268435472
def cert11977 : SearchTree := .node [(30, .node [(13, .node []), (23, .node []), (25, .node [])])]
theorem tree11977 : Closed state11977 := by
  apply closeTree state11977 [] cert11977
  · simp
  · decide
def state11980 := stateFrom [1, 0] 2147483650 0
def cert11980 : SearchTree := .node [(2, .hole 0), (3, .hole 1), (4, .hole 2), (5, .hole 3), (6, .hole 4), (7, .hole 5), (8, .hole 6), (9, .hole 7), (10, .hole 8), (11, .hole 9), (12, .hole 10), (13, .hole 11), (14, .hole 12), (15, .hole 13), (16, .hole 14), (17, .hole 15), (18, .hole 16), (19, .hole 17), (20, .hole 18), (21, .hole 19), (22, .hole 20), (23, .hole 21), (24, .hole 22), (25, .hole 23), (26, .hole 24), (27, .node [(29, .node [(3, .node []), (23, .node [])])]), (28, .hole 25), (29, .node []), (30, .node [])]
theorem tree11980 : Closed state11980 := by
  apply closeTree state11980 [state2106, state3287, state3942, state4646, state5240, state5795, state6363, state6849, state7484, state7943, state8440, state8840, state9227, state9562, state9901, state10405, state10737, state10995, state11236, state11407, state11575, state11690, state11801, state11854, state11929, state11977] cert11980
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2106
    · exact tree3287
    · exact tree3942
    · exact tree4646
    · exact tree5240
    · exact tree5795
    · exact tree6363
    · exact tree6849
    · exact tree7484
    · exact tree7943
    · exact tree8440
    · exact tree8840
    · exact tree9227
    · exact tree9562
    · exact tree9901
    · exact tree10405
    · exact tree10737
    · exact tree10995
    · exact tree11236
    · exact tree11407
    · exact tree11575
    · exact tree11690
    · exact tree11801
    · exact tree11854
    · exact tree11929
    · exact tree11977
  · decide
def state11996 := stateFrom [15, 16, 7, 5, 6, 3, 2, 0] 3489726486 805240808
def cert11996 : SearchTree := .node [(20, .node [])]
theorem tree11996 : Closed state11996 := by
  apply closeTree state11996 [] cert11996
  · simp
  · decide
def state11998 := stateFrom [17, 16, 7, 5, 6, 3, 2, 0] 3489726486 788463336
def cert11998 : SearchTree := .node [(20, .node [])]
theorem tree11998 : Closed state11998 := by
  apply closeTree state11998 [] cert11998
  · simp
  · decide
def state12000 := stateFrom [16, 7, 5, 6, 3, 2, 0] 3489726486 787246824
def cert12000 : SearchTree := .node [(12, .node [(15, .node []), (17, .node [])]), (14, .node [(17, .node [(13, .node [])]), (20, .node [])]), (15, .hole 0), (17, .hole 1), (20, .node [])]
theorem tree12000 : Closed state12000 := by
  apply closeTree state12000 [state11996, state11998] cert12000
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree11996
    · exact tree11998
  · decide
def state12024 := stateFrom [26, 28, 7, 5, 6, 3, 2, 0] 3489660950 804798440
def cert12024 : SearchTree := .node [(29, .node [(25, .node [])])]
theorem tree12024 : Closed state12024 := by
  apply closeTree state12024 [] cert12024
  · simp
  · decide
def state12026 := stateFrom [29, 28, 7, 5, 6, 3, 2, 0] 3489660950 803213288
def cert12026 : SearchTree := .node []
theorem tree12026 : Closed state12026 := by
  apply closeTree state12026 [] cert12026
  · simp
  · decide
def state12027 := stateFrom [28, 7, 5, 6, 3, 2, 0] 3489660950 786435816
def cert12027 : SearchTree := .node [(24, .node [(27, .node [(23, .node [(25, .node [])]), (25, .node [])]), (29, .node [(25, .node [])])]), (26, .hole 0), (27, .node []), (29, .hole 1)]
theorem tree12027 : Closed state12027 := by
  apply closeTree state12027 [state12024, state12026] cert12027
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree12024
    · exact tree12026
  · decide
def state12028 := stateFrom [7, 5, 6, 3, 2, 0] 3489660950 771752168
def cert12028 : SearchTree := .node [(16, .hole 0), (18, .node [(22, .node [])]), (28, .hole 1)]
theorem tree12028 : Closed state12028 := by
  apply closeTree state12028 [state12000, state12027] cert12028
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree12000
    · exact tree12027
  · decide
def state12042 := stateFrom [5, 6, 3, 2, 0] 3489660950 738197608
def cert12042 : SearchTree := .node [(7, .hole 0)]
theorem tree12042 : Closed state12042 := by
  apply closeTree state12042 [state12028] cert12042
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree12028
  · decide
def state12090 := stateFrom [6, 3, 2, 0] 3489660950 603979848
def cert12090 : SearchTree := .node [(5, .hole 0), (7, .node []), (8, .node [(10, .node [])]), (10, .node [])]
theorem tree12090 : Closed state12090 := by
  apply closeTree state12090 [state12042] cert12090
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree12042
  · decide
def state12217 := stateFrom [9, 3, 2, 0] 3254780038 612368968
def cert12217 : SearchTree := .node [(5, .node []), (8, .node [(10, .node [(31, .node [])])]), (10, .node []), (11, .node []), (28, .node [])]
theorem tree12217 : Closed state12217 := by
  apply closeTree state12217 [] cert12217
  · simp
  · decide
def state12249 := stateFrom [10, 3, 2, 0] 3238002950 574620808
def cert12249 : SearchTree := .node [(9, .node []), (11, .node []), (12, .node []), (18, .node []), (27, .node [])]
theorem tree12249 : Closed state12249 := by
  apply closeTree state12249 [] cert12249
  · simp
  · decide
def state12297 := stateFrom [11, 3, 2, 0] 3229614598 555747592
def cert12297 : SearchTree := .node [(5, .node []), (7, .node []), (10, .node []), (12, .node []), (13, .node []), (26, .node [])]
theorem tree12297 : Closed state12297 := by
  apply closeTree state12297 [] cert12297
  · simp
  · decide
def state12348 := stateFrom [12, 3, 2, 0] 3225420806 546312712
def cert12348 : SearchTree := .node [(5, .node []), (11, .node []), (13, .node []), (14, .node [(25, .node [])]), (25, .node [])]
theorem tree12348 : Closed state12348 := by
  apply closeTree state12348 [] cert12348
  · simp
  · decide
def state12398 := stateFrom [15, 13, 3, 2, 0] 3224377350 541762568
def cert12398 : SearchTree := .node []
theorem tree12398 : Closed state12398 := by
  apply closeTree state12398 [] cert12398
  · simp
  · decide
def state12403 := stateFrom [24, 13, 3, 2, 0] 3223324678 558376200
def cert12403 : SearchTree := .node []
theorem tree12403 : Closed state12403 := by
  apply closeTree state12403 [] cert12403
  · simp
  · decide
def state12407 := stateFrom [13, 3, 2, 0] 3223324678 541598728
def cert12407 : SearchTree := .node [(5, .node []), (12, .node [(14, .node [(9, .node [(7, .node [])]), (31, .node [(20, .node [])])])]), (14, .node []), (15, .hole 0), (24, .hole 1)]
theorem tree12407 : Closed state12407 := by
  apply closeTree state12407 [state12398, state12403] cert12407
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree12398
    · exact tree12403
  · decide
def state12443 := stateFrom [14, 3, 2, 0] 3222278150 539248648
def cert12443 : SearchTree := .node [(5, .node []), (13, .node [(15, .node [(10, .node [])])]), (15, .node []), (16, .node [])]
theorem tree12443 : Closed state12443 := by
  apply closeTree state12443 [] cert12443
  · simp
  · decide
def state12469 := stateFrom [15, 3, 2, 0] 3221757958 538087432
def cert12469 : SearchTree := .node [(14, .node []), (16, .node []), (17, .node [])]
theorem tree12469 : Closed state12469 := by
  apply closeTree state12469 [] cert12469
  · simp
  · decide
def state12510 := stateFrom [16, 3, 2, 0] 3221504006 537468936
def cert12510 : SearchTree := .node [(5, .node []), (15, .node [(17, .node [])]), (17, .node []), (21, .node [])]
theorem tree12510 : Closed state12510 := by
  apply closeTree state12510 [] cert12510
  · simp
  · decide
def state12538 := stateFrom [18, 3, 2, 0] 3221291014 537313288
def cert12538 : SearchTree := .node [(5, .node []), (19, .node [])]
theorem tree12538 : Closed state12538 := by
  apply closeTree state12538 [] cert12538
  · simp
  · decide
end E34C.Sorted32
