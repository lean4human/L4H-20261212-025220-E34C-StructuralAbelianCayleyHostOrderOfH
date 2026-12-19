import Sorted35Compact54Bundle

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state31588 := stateFrom [11, 3, 5, 0] 10200547428 4445964552
def cert31588 : SearchTree := .node [(1, .node []), (9, .node []), (12, .node []), (13, .node []), (16, .node []), (32, .node [])]
theorem tree31588 : Closed state31588 := by
  apply closeTree state31588 [] cert31588
  · simp
  · decide
def state31663 := stateFrom [30, 31, 17, 12, 3, 5, 0] 9934815396 23870191386
def cert31663 : SearchTree := .node [(9, .node []), (23, .node [])]
theorem tree31663 : Closed state31663 := by
  apply closeTree state31663 [] cert31663
  · simp
  · decide
def state31665 := stateFrom [31, 17, 12, 3, 5, 0] 9934815396 6518346264
def cert31665 : SearchTree := .node [(2, .node [(9, .node []), (23, .node [])]), (16, .node [(9, .node []), (23, .node [])]), (30, .hole 0)]
theorem tree31665 : Closed state31665 := by
  apply closeTree state31665 [state31663] cert31665
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree31663
  · decide
def state31667 := stateFrom [17, 12, 3, 5, 0] 9934225572 4370862600
def cert31667 : SearchTree := .node [(31, .hole 0)]
theorem tree31667 : Closed state31667 := by
  apply closeTree state31667 [state31665] cert31667
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree31665
  · decide
def state31679 := stateFrom [12, 3, 5, 0] 9932112036 4370469384
def cert31679 : SearchTree := .node [(1, .node []), (8, .node []), (11, .node []), (13, .node []), (14, .node []), (17, .hole 0), (25, .node []), (31, .node [])]
theorem tree31679 : Closed state31679 := by
  apply closeTree state31679 [state31667] cert31679
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree31667
  · decide
def state31712 := stateFrom [13, 3, 5, 0] 9797894436 4332725256
def cert31712 : SearchTree := .node [(11, .node []), (15, .node []), (18, .node []), (20, .node []), (21, .node [])]
theorem tree31712 : Closed state31712 := by
  apply closeTree state31712 [] cert31712
  · simp
  · decide
def state31756 := stateFrom [14, 3, 5, 0] 9730785828 4313860104
def cert31756 : SearchTree := .node [(1, .node []), (8, .node []), (12, .node []), (16, .node []), (21, .node []), (23, .node []), (29, .node []), (34, .node [])]
theorem tree31756 : Closed state31756 := by
  apply closeTree state31756 [] cert31756
  · simp
  · decide
def state31801 := stateFrom [9, 15, 3, 5, 0] 10234102884 6519034392
def cert31801 : SearchTree := .node []
theorem tree31801 : Closed state31801 := by
  apply closeTree state31801 [] cert31801
  · simp
  · decide
def state31811 := stateFrom [13, 15, 3, 5, 0] 9697231908 4442861832
def cert31811 : SearchTree := .node []
theorem tree31811 : Closed state31811 := by
  apply closeTree state31811 [] cert31811
  · simp
  · decide
def state31818 := stateFrom [17, 15, 3, 5, 0] 9699345444 4304834568
def cert31818 : SearchTree := .node []
theorem tree31818 : Closed state31818 := by
  apply closeTree state31818 [] cert31818
  · simp
  · decide
def state31825 := stateFrom [20, 15, 3, 5, 0] 9697625124 4304441352
def cert31825 : SearchTree := .node []
theorem tree31825 : Closed state31825 := by
  apply closeTree state31825 [] cert31825
  · simp
  · decide
def state31831 := stateFrom [28, 15, 3, 5, 0] 9701434404 4572876936
def cert31831 : SearchTree := .node []
theorem tree31831 : Closed state31831 := by
  apply closeTree state31831 [] cert31831
  · simp
  · decide
def state31834 := stateFrom [31, 15, 3, 5, 0] 9966257316 6519034392
def cert31834 : SearchTree := .node []
theorem tree31834 : Closed state31834 := by
  apply closeTree state31834 [] cert31834
  · simp
  · decide
def state31837 := stateFrom [15, 3, 5, 0] 9697231908 4304441352
def cert31837 : SearchTree := .node [(1, .node []), (8, .node [(13, .node [(2, .node [(4, .node [(27, .node [])]), (27, .node []), (32, .node [])])])]), (9, .hole 0), (13, .hole 1), (17, .hole 2), (20, .hole 3), (28, .hole 4), (31, .hole 5)]
theorem tree31837 : Closed state31837 := by
  apply closeTree state31837 [state31801, state31811, state31818, state31825, state31831, state31834] cert31837
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree31801
    · exact tree31811
    · exact tree31818
    · exact tree31825
    · exact tree31831
    · exact tree31834
  · decide
def state31873 := stateFrom [16, 3, 5, 0] 9680455716 4299759624
def cert31873 : SearchTree := .node [(1, .node []), (14, .node []), (18, .node []), (21, .node []), (23, .node []), (27, .node []), (31, .node [])]
theorem tree31873 : Closed state31873 := by
  apply closeTree state31873 [] cert31873
  · simp
  · decide
def state31901 := stateFrom [17, 3, 5, 0] 9672069156 4297474056
def cert31901 : SearchTree := .node [(1, .node []), (8, .node []), (15, .node []), (22, .node []), (29, .node [])]
theorem tree31901 : Closed state31901 := by
  apply closeTree state31901 [] cert31901
  · simp
  · decide
def state31931 := stateFrom [18, 3, 5, 0] 9667878948 4296441864
def cert31931 : SearchTree := .node [(8, .node []), (16, .node []), (25, .node []), (28, .node []), (31, .node [])]
theorem tree31931 : Closed state31931 := by
  apply closeTree state31931 [] cert31931
  · simp
  · decide
def state31994 := stateFrom [28, 24, 17, 19, 3, 5, 0] 9934225572 6569270808
def cert31994 : SearchTree := .node [(23, .node [])]
theorem tree31994 : Closed state31994 := by
  apply closeTree state31994 [] cert31994
  · simp
  · decide
def state32006 := stateFrom [30, 24, 17, 19, 3, 5, 0] 9934225572 5029969224
def cert32006 : SearchTree := .node [(9, .node []), (16, .node []), (23, .node [])]
theorem tree32006 : Closed state32006 := by
  apply closeTree state32006 [] cert32006
  · simp
  · decide
def state32008 := stateFrom [24, 17, 19, 3, 5, 0] 9934225572 4321122312
def cert32008 : SearchTree := .node [(2, .node [(9, .node []), (16, .node []), (23, .node [])]), (9, .node [(16, .node []), (23, .node [])]), (28, .hole 0), (30, .hole 1)]
theorem tree32008 : Closed state32008 := by
  apply closeTree state32008 [state31994, state32006] cert32008
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree31994
    · exact tree32006
  · decide
def state32012 := stateFrom [17, 19, 3, 5, 0] 9665789988 4304343048
def cert32012 : SearchTree := .node [(24, .hole 0)]
theorem tree32012 : Closed state32012 := by
  apply closeTree state32012 [state32008] cert32012
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree32008
  · decide
def state32065 := stateFrom [30, 31, 24, 19, 3, 5, 0] 9942618276 24411443034
def cert32065 : SearchTree := .node [(9, .node []), (16, .node [])]
theorem tree32065 : Closed state32065 := by
  apply closeTree state32065 [] cert32065
  · simp
  · decide
def state32067 := stateFrom [31, 24, 19, 3, 5, 0] 9942618276 6526929432
def cert32067 : SearchTree := .node [(2, .node [(9, .node []), (16, .node [])]), (23, .node [(9, .node []), (16, .node [])]), (30, .hole 0)]
theorem tree32067 : Closed state32067 := by
  apply closeTree state32067 [state32065] cert32067
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree32065
  · decide
def state32069 := stateFrom [24, 19, 3, 5, 0] 9665789988 4312336392
def cert32069 : SearchTree := .node [(31, .hole 0)]
theorem tree32069 : Closed state32069 := by
  apply closeTree state32069 [state32067] cert32069
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree32067
  · decide
def state32079 := stateFrom [19, 3, 5, 0] 9665789988 4295557128
def cert32079 : SearchTree := .node [(1, .node []), (8, .node []), (11, .node []), (17, .hole 0), (18, .node []), (20, .node []), (23, .node []), (24, .hole 1), (28, .node []), (31, .node [])]
theorem tree32079 : Closed state32079 := by
  apply closeTree state32079 [state32012, state32069] cert32079
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree32012
    · exact tree32069
  · decide
def state32139 := stateFrom [21, 3, 5, 0] 9664266276 4297474056
def cert32139 : SearchTree := .node [(1, .node []), (8, .node []), (12, .node []), (22, .node [(23, .node [])]), (23, .node []), (26, .node []), (27, .node [])]
theorem tree32139 : Closed state32139 := by
  apply closeTree state32139 [] cert32139
  · simp
  · decide
def state32192 := stateFrom [26, 22, 3, 5, 0] 11819946036 4368982536
def cert32192 : SearchTree := .node []
theorem tree32192 : Closed state32192 := by
  apply closeTree state32192 [] cert32192
  · simp
  · decide
def state32196 := stateFrom [27, 22, 3, 5, 0] 9680848932 4433977608
def cert32196 : SearchTree := .node []
theorem tree32196 : Closed state32196 := by
  apply closeTree state32196 [] cert32196
  · simp
  · decide
end E34C.Sorted35

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state32201 := stateFrom [22, 3, 5, 0] 9664069668 4299759624
def cert32201 : SearchTree := .node [(1, .node []), (8, .node []), (20, .node [(21, .node [(34, .node [(32, .node [])])])]), (21, .node []), (24, .node []), (26, .hole 0), (27, .hole 1)]
theorem tree32201 : Closed state32201 := by
  apply closeTree state32201 [state32192, state32196] cert32201
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree32192
    · exact tree32196
  · decide
def state32235 := stateFrom [23, 3, 5, 0] 9664069668 4304441352
def cert32235 : SearchTree := .node [(1, .node []), (13, .node []), (21, .node []), (24, .node []), (25, .node []), (28, .node [])]
theorem tree32235 : Closed state32235 := by
  apply closeTree state32235 [] cert32235
  · simp
  · decide
def state32323 := stateFrom [26, 24, 3, 5, 0] 9672658980 4380969480
def cert32323 : SearchTree := .node [(31, .node [(2, .node [(9, .node [])]), (16, .node [(9, .node [])]), (23, .node []), (30, .node [])])]
theorem tree32323 : Closed state32323 := by
  apply closeTree state32323 [] cert32323
  · simp
  · decide
def state32327 := stateFrom [31, 24, 3, 5, 0] 9932701860 6528453144
def cert32327 : SearchTree := .node []
theorem tree32327 : Closed state32327 := by
  apply closeTree state32327 [] cert32327
  · simp
  · decide
def state32329 := stateFrom [24, 3, 5, 0] 9664266276 4313860104
def cert32329 : SearchTree := .node [(1, .node [(31, .node [])]), (8, .node [(31, .node [])]), (11, .node []), (22, .node []), (23, .node []), (26, .hole 0), (29, .node []), (31, .hole 1)]
theorem tree32329 : Closed state32329 := by
  apply closeTree state32329 [state32323, state32327] cert32329
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree32323
    · exact tree32327
  · decide
def state32390 := stateFrom [18, 25, 3, 5, 0] 9933193380 4333118472
def cert32390 : SearchTree := .node [(23, .node [(2, .node [(9, .node []), (17, .node []), (22, .node [])]), (15, .node [(17, .node []), (22, .node [])])])]
theorem tree32390 : Closed state32390 := by
  apply closeTree state32390 [] cert32390
  · simp
  · decide
def state32408 := stateFrom [25, 3, 5, 0] 9664757796 4332725256
def cert32408 : SearchTree := .node [(1, .node []), (8, .node []), (14, .node []), (18, .hole 0), (23, .node []), (27, .node []), (29, .node [])]
theorem tree32408 : Closed state32408 := by
  apply closeTree state32408 [state32390] cert32408
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree32390
  · decide
def state32454 := stateFrom [14, 31, 24, 26, 3, 5, 0] 9934225572 6569270808
def cert32454 : SearchTree := .node [(9, .node []), (16, .node [])]
theorem tree32454 : Closed state32454 := by
  apply closeTree state32454 [] cert32454
  · simp
  · decide
def state32470 := stateFrom [30, 31, 24, 26, 3, 5, 0] 9934225572 24419835738
def cert32470 : SearchTree := .node [(9, .node []), (16, .node []), (23, .node [(32, .node [])]), (25, .node []), (32, .node [])]
theorem tree32470 : Closed state32470 := by
  apply closeTree state32470 [] cert32470
  · simp
  · decide
def state32472 := stateFrom [31, 24, 26, 3, 5, 0] 9934225572 6535322136
def cert32472 : SearchTree := .node [(2, .node [(4, .node [(23, .node [])]), (9, .node []), (16, .node []), (23, .node [(32, .node [])]), (32, .node [])]), (14, .hole 0), (30, .hole 1)]
theorem tree32472 : Closed state32472 := by
  apply closeTree state32472 [state32454, state32470] cert32472
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree32454
    · exact tree32470
  · decide
def state32474 := stateFrom [24, 26, 3, 5, 0] 9665789988 4387838472
def cert32474 : SearchTree := .node [(31, .hole 0)]
theorem tree32474 : Closed state32474 := by
  apply closeTree state32474 [state32472] cert32474
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree32472
  · decide
def state32483 := stateFrom [26, 3, 5, 0] 9665789988 4370469384
def cert32483 : SearchTree := .node [(1, .node []), (24, .hole 0), (28, .node []), (31, .node [])]
theorem tree32483 : Closed state32483 := by
  apply closeTree state32483 [state32474] cert32483
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree32474
  · decide
def state32526 := stateFrom [27, 3, 5, 0] 9667878948 4445964552
def cert32526 : SearchTree := .node [(1, .node []), (8, .node []), (15, .node []), (25, .node []), (29, .node []), (32, .node [])]
theorem tree32526 : Closed state32526 := by
  apply closeTree state32526 [] cert32526
  · simp
  · decide
def state32562 := stateFrom [28, 3, 5, 0] 9672069156 4596958344
def cert32562 : SearchTree := .node [(1, .node []), (8, .node []), (15, .node []), (20, .node []), (26, .node [])]
theorem tree32562 : Closed state32562 := by
  apply closeTree state32562 [] cert32562
  · simp
  · decide
def state32597 := stateFrom [30, 31, 1, 29, 3, 5, 0] 9948891300 24394073946
def cert32597 : SearchTree := .node [(19, .node [(23, .node [(21, .node [])])]), (23, .node [(32, .node [(21, .node [])])]), (32, .node [])]
theorem tree32597 : Closed state32597 := by
  apply closeTree state32597 [] cert32597
  · simp
  · decide
def state32598 := stateFrom [31, 1, 29, 3, 5, 0] 9948891300 24226300506
def cert32598 : SearchTree := .node [(11, .node [(4, .node [(13, .node [])]), (9, .node [(13, .node [])]), (13, .node [])]), (30, .hole 0)]
theorem tree32598 : Closed state32598 := by
  apply closeTree state32598 [state32597] cert32598
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree32597
  · decide
def state32599 := stateFrom [1, 29, 3, 5, 0] 9948891300 24226300506
def cert32599 : SearchTree := .node [(31, .hole 0)]
theorem tree32599 : Closed state32599 := by
  apply closeTree state32599 [state32598] cert32599
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree32598
  · decide
def state32622 := stateFrom [29, 3, 5, 0] 9680455716 4898947656
def cert32622 : SearchTree := .node [(1, .hole 0), (14, .node []), (18, .node []), (27, .node []), (31, .node []), (34, .node [])]
theorem tree32622 : Closed state32622 := by
  apply closeTree state32622 [state32599] cert32622
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree32599
  · decide
def state32689 := stateFrom [12, 31, 3, 5, 0] 9731375652 6719279256
def cert32689 : SearchTree := .node [(17, .node [(2, .node [(23, .node [])]), (9, .node [(23, .node [])]), (16, .node []), (30, .node [])])]
theorem tree32689 : Closed state32689 := by
  apply closeTree state32689 [] cert32689
  · simp
  · decide
def state32715 := stateFrom [32, 31, 3, 5, 0] 27447525990 6845104536
def cert32715 : SearchTree := .node []
theorem tree32715 : Closed state32715 := by
  apply closeTree state32715 [] cert32715
  · simp
  · decide
def state32716 := stateFrom [31, 3, 5, 0] 9730785828 6710886552
def cert32716 : SearchTree := .node [(1, .node [(17, .node [])]), (8, .node []), (12, .hole 0), (16, .node []), (17, .node [(22, .node [])]), (22, .node []), (29, .node []), (32, .hole 1)]
theorem tree32716 : Closed state32716 := by
  apply closeTree state32716 [state32689, state32715] cert32716
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree32689
    · exact tree32715
  · decide
end E34C.Sorted35
