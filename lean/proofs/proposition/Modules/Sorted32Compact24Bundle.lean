import Sorted32Compact22Bundle

namespace E34C.Sorted32
set_option maxRecDepth 10000
def state15011 := stateFrom [18, 6, 2, 0] 1342242836 68440128
def cert15011 : SearchTree := .node [(8, .node []), (14, .node [(22, .node [(28, .node [])])]), (22, .node [])]
theorem tree15011 : Closed state15011 := by
  apply closeTree state15011 [] cert15011
  · simp
  · decide
def state15063 := stateFrom [26, 22, 6, 2, 0] 1343229972 88147264
def cert15063 : SearchTree := .node []
theorem tree15063 : Closed state15063 := by
  apply closeTree state15063 [] cert15063
  · simp
  · decide
def state15064 := stateFrom [22, 6, 2, 0] 1343229972 71369792
def cert15064 : SearchTree := .node [(8, .node [(10, .node []), (26, .node [])]), (10, .node [(24, .node [])]), (18, .node []), (24, .node [(26, .node [])]), (26, .hole 0)]
theorem tree15064 : Closed state15064 := by
  apply closeTree state15064 [state15063] cert15064
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree15063
  · decide
def state15076 := stateFrom [24, 6, 2, 0] 1346372628 84164928
def cert15076 : SearchTree := .node [(8, .node []), (26, .node [])]
theorem tree15076 : Closed state15076 := by
  apply closeTree state15076 [] cert15076
  · simp
  · decide
def state15085 := stateFrom [26, 6, 2, 0] 1358954772 68161600
def cert15085 : SearchTree := .node [(16, .node []), (22, .node [])]
theorem tree15085 : Closed state15085 := by
  apply closeTree state15085 [] cert15085
  · simp
  · decide
def state15086 := stateFrom [6, 2, 0] 1342177300 67108928
def cert15086 : SearchTree := .node [(7, .node [(9, .node [(11, .node [(27, .node []), (28, .node [(26, .node [])])])]), (10, .node []), (11, .node [])]), (9, .hole 0), (11, .hole 1), (12, .hole 2), (13, .hole 3), (14, .hole 4), (15, .hole 5), (16, .hole 6), (18, .hole 7), (22, .hole 8), (24, .hole 9), (26, .hole 10)]
theorem tree15086 : Closed state15086 := by
  apply closeTree state15086 [state14792, state14835, state14866, state14899, state14945, state14976, state14983, state15011, state15064, state15076, state15085] cert15086
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree14792
    · exact tree14835
    · exact tree14866
    · exact tree14899
    · exact tree14945
    · exact tree14976
    · exact tree14983
    · exact tree15011
    · exact tree15064
    · exact tree15076
    · exact tree15085
  · decide
def state15151 := stateFrom [10, 7, 2, 0] 1224737060 574620808
def cert15151 : SearchTree := .node [(9, .node []), (12, .node []), (15, .node []), (18, .node []), (31, .node [])]
theorem tree15151 : Closed state15151 := by
  apply closeTree state15151 [] cert15151
  · simp
  · decide
def state15178 := stateFrom [11, 7, 2, 0] 1216348708 304089232
def cert15178 : SearchTree := .node [(6, .node []), (8, .node []), (16, .node [])]
theorem tree15178 : Closed state15178 := by
  apply closeTree state15178 [] cert15178
  · simp
  · decide
def state15211 := stateFrom [13, 7, 2, 0] 1210058788 101195968
def cert15211 : SearchTree := .node [(9, .node []), (10, .node []), (15, .node []), (18, .node []), (24, .node []), (28, .node [])]
theorem tree15211 : Closed state15211 := by
  apply closeTree state15211 [] cert15211
  · simp
  · decide
def state15256 := stateFrom [14, 7, 2, 0] 1209012260 33833088
def cert15256 : SearchTree := .node [(9, .node [(19, .node [(10, .node [(15, .node [])])])]), (16, .node []), (17, .node [(19, .node [])]), (19, .node [])]
theorem tree15256 : Closed state15256 := by
  apply closeTree state15256 [] cert15256
  · simp
  · decide
def state15285 := stateFrom [15, 7, 2, 0] 1208492068 50495872
def cert15285 : SearchTree := .node [(10, .node []), (12, .node []), (17, .node []), (20, .node []), (26, .node []), (28, .node [])]
theorem tree15285 : Closed state15285 := by
  apply closeTree state15285 [] cert15285
  · simp
  · decide
def state15314 := stateFrom [16, 7, 2, 0] 1208238116 42009216
def cert15314 : SearchTree := .node [(11, .node []), (12, .node []), (21, .node [])]
theorem tree15314 : Closed state15314 := by
  apply closeTree state15314 [] cert15314
  · simp
  · decide
def state15346 := stateFrom [18, 7, 2, 0] 1208025124 35932288
def cert15346 : SearchTree := .node [(12, .node []), (13, .node []), (15, .node []), (20, .node []), (23, .node []), (31, .node [])]
theorem tree15346 : Closed state15346 := by
  apply closeTree state15346 [] cert15346
  · simp
  · decide
def state15378 := stateFrom [19, 7, 2, 0] 1208123428 35139712
def cert15378 : SearchTree := .node [(9, .node []), (22, .node [(24, .node [(15, .node [])])]), (24, .node [])]
theorem tree15378 : Closed state15378 := by
  apply closeTree state15378 [] cert15378
  · simp
  · decide
def state15398 := stateFrom [20, 7, 2, 0] 1208238116 35139712
def cert15398 : SearchTree := .node [(22, .node []), (25, .node [])]
theorem tree15398 : Closed state15398 := by
  apply closeTree state15398 [] cert15398
  · simp
  · decide
def state15426 := stateFrom [21, 7, 2, 0] 1208492068 35932288
def cert15426 : SearchTree := .node [(9, .node []), (16, .node []), (23, .node []), (26, .node [])]
theorem tree15426 : Closed state15426 := by
  apply closeTree state15426 [] cert15426
  · simp
  · decide
def state15453 := stateFrom [22, 7, 2, 0] 1209012260 37913728
def cert15453 : SearchTree := .node [(9, .node []), (10, .node []), (19, .node [])]
theorem tree15453 : Closed state15453 := by
  apply closeTree state15453 [] cert15453
  · simp
  · decide
def state15497 := stateFrom [23, 7, 2, 0] 1210058788 42009216
def cert15497 : SearchTree := .node [(9, .node []), (12, .node []), (18, .node []), (25, .node []), (28, .node [])]
theorem tree15497 : Closed state15497 := by
  apply closeTree state15497 [] cert15497
  · simp
  · decide
def state15542 := stateFrom [25, 7, 2, 0] 1216348708 33833088
def cert15542 : SearchTree := .node [(16, .node []), (20, .node [])]
theorem tree15542 : Closed state15542 := by
  apply closeTree state15542 [] cert15542
  · simp
  · decide
def state15566 := stateFrom [26, 7, 2, 0] 1224737060 101195968
def cert15566 : SearchTree := .node [(15, .node []), (18, .node []), (23, .node []), (31, .node [])]
theorem tree15566 : Closed state15566 := by
  apply closeTree state15566 [] cert15566
  · simp
  · decide
def state15594 := stateFrom [28, 7, 2, 0] 1275068516 304089232
def cert15594 : SearchTree := .node [(1, .node []), (12, .node []), (13, .node []), (23, .node [])]
theorem tree15594 : Closed state15594 := by
  apply closeTree state15594 [] cert15594
  · simp
  · decide
def state15670 := stateFrom [9, 29, 7, 2, 0] 1209012260 583009928
def cert15670 : SearchTree := .node [(24, .node [(15, .node [(10, .node [])]), (20, .node [(3, .node [])])])]
theorem tree15670 : Closed state15670 := by
  apply closeTree state15670 [] cert15670
  · simp
  · decide
def state15692 := stateFrom [24, 29, 7, 2, 0] 1208123428 591398280
def cert15692 : SearchTree := .node []
theorem tree15692 : Closed state15692 := by
  apply closeTree state15692 [] cert15692
  · simp
  · decide
def state15694 := stateFrom [28, 29, 7, 2, 0] 3357542438 910165208
def cert15694 : SearchTree := .node []
theorem tree15694 : Closed state15694 := by
  apply closeTree state15694 [] cert15694
  · simp
  · decide
def state15695 := stateFrom [31, 29, 7, 2, 0] 1224737060 2722104458
def cert15695 : SearchTree := .node []
theorem tree15695 : Closed state15695 := by
  apply closeTree state15695 [] cert15695
  · simp
  · decide
end E34C.Sorted32

namespace E34C.Sorted32
set_option maxRecDepth 10000
def state15696 := stateFrom [29, 7, 2, 0] 1207959588 574620808
def cert15696 : SearchTree := .node [(1, .node [(3, .node [(26, .node [])])]), (3, .node []), (6, .node []), (8, .node []), (9, .hole 0), (12, .node []), (18, .node []), (24, .hole 1), (28, .hole 2), (31, .hole 3)]
theorem tree15696 : Closed state15696 := by
  apply closeTree state15696 [state15670, state15692, state15694, state15695] cert15696
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree15670
    · exact tree15692
    · exact tree15694
    · exact tree15695
  · decide
def state15739 := stateFrom [31, 7, 2, 0] 1744830508 2197815682
def cert15739 : SearchTree := .node [(1, .node []), (9, .node []), (10, .node []), (26, .node []), (28, .node [])]
theorem tree15739 : Closed state15739 := by
  apply closeTree state15739 [] cert15739
  · simp
  · decide
def state15740 := stateFrom [7, 2, 0] 1207959588 33554560
def cert15740 : SearchTree := .node [(8, .node [(3, .node []), (10, .node []), (11, .node []), (12, .node []), (13, .node [])]), (10, .hole 0), (11, .hole 1), (13, .hole 2), (14, .hole 3), (15, .hole 4), (16, .hole 5), (18, .hole 6), (19, .hole 7), (20, .hole 8), (21, .hole 9), (22, .hole 10), (23, .hole 11), (24, .node [(19, .node [])]), (25, .hole 12), (26, .hole 13), (28, .hole 14), (29, .hole 15), (31, .hole 16)]
theorem tree15740 : Closed state15740 := by
  apply closeTree state15740 [state15151, state15178, state15211, state15256, state15285, state15314, state15346, state15378, state15398, state15426, state15453, state15497, state15542, state15566, state15594, state15696, state15739] cert15740
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree15151
    · exact tree15178
    · exact tree15211
    · exact tree15256
    · exact tree15285
    · exact tree15314
    · exact tree15346
    · exact tree15378
    · exact tree15398
    · exact tree15426
    · exact tree15453
    · exact tree15497
    · exact tree15542
    · exact tree15566
    · exact tree15594
    · exact tree15696
    · exact tree15739
  · decide
def state15787 := stateFrom [12, 8, 2, 0] 1145046084 286265616
def cert15787 : SearchTree := .node [(14, .node []), (18, .node [])]
theorem tree15787 : Closed state15787 := by
  apply closeTree state15787 [] cert15787
  · simp
  · decide
def state15814 := stateFrom [13, 8, 2, 0] 1142949956 151527712
def cert15814 : SearchTree := .node [(10, .node []), (19, .node []), (24, .node []), (29, .node [])]
theorem tree15814 : Closed state15814 := by
  apply closeTree state15814 [] cert15814
  · simp
  · decide
def state15839 := stateFrom [15, 8, 2, 0] 1141383236 50495872
def cert15839 : SearchTree := .node [(9, .node []), (14, .node []), (17, .node [])]
theorem tree15839 : Closed state15839 := by
  apply closeTree state15839 [] cert15839
  · simp
  · decide
def state15867 := stateFrom [16, 8, 2, 0] 1141129284 16843008
def cert15867 : SearchTree := .node [(10, .node [(12, .node [])]), (12, .node []), (22, .node [])]
theorem tree15867 : Closed state15867 := by
  apply closeTree state15867 [] cert15867
  · simp
  · decide
def state15902 := stateFrom [18, 8, 2, 0] 1140916292 21251328
def cert15902 : SearchTree := .node [(12, .node [(14, .node [(26, .node [])])]), (14, .node []), (24, .node [])]
theorem tree15902 : Closed state15902 := by
  apply closeTree state15902 [] cert15902
  · simp
  · decide
def state15924 := stateFrom [20, 8, 2, 0] 1141129284 17830144
def cert15924 : SearchTree := .node [(22, .node [(24, .node [])]), (24, .node [])]
theorem tree15924 : Closed state15924 := by
  apply closeTree state15924 [] cert15924
  · simp
  · decide
def state15935 := stateFrom [22, 8, 2, 0] 1141903428 21251328
def cert15935 : SearchTree := .node [(10, .node []), (24, .node [])]
theorem tree15935 : Closed state15935 := by
  apply closeTree state15935 [] cert15935
  · simp
  · decide
def state15956 := stateFrom [24, 8, 2, 0] 1145046084 16843008
def cert15956 : SearchTree := .node [(14, .node [(18, .node [])]), (18, .node [])]
theorem tree15956 : Closed state15956 := by
  apply closeTree state15956 [] cert15956
  · simp
  · decide
def state15992 := stateFrom [28, 8, 2, 0] 1140850756 286265616
def cert15992 : SearchTree := .node [(1, .node []), (3, .node []), (9, .node []), (10, .node []), (11, .node []), (18, .node []), (22, .node [])]
theorem tree15992 : Closed state15992 := by
  apply closeTree state15992 [] cert15992
  · simp
  · decide
def state15993 := stateFrom [8, 2, 0] 1140850756 16777472
def cert15993 : SearchTree := .node [(9, .node [(3, .node []), (15, .node [])]), (11, .node [(17, .node []), (31, .node [])]), (12, .hole 0), (13, .hole 1), (15, .hole 2), (16, .hole 3), (18, .hole 4), (20, .hole 5), (22, .hole 6), (24, .hole 7), (28, .hole 8)]
theorem tree15993 : Closed state15993 := by
  apply closeTree state15993 [state15787, state15814, state15839, state15867, state15902, state15924, state15935, state15956, state15992] cert15993
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree15787
    · exact tree15814
    · exact tree15839
    · exact tree15867
    · exact tree15902
    · exact tree15924
    · exact tree15935
    · exact tree15956
    · exact tree15992
  · decide
def state16057 := stateFrom [13, 9, 2, 0] 1109395588 277357072
def cert16057 : SearchTree := .node [(20, .node []), (24, .node [])]
theorem tree16057 : Closed state16057 := by
  apply closeTree state16057 [] cert16057
  · simp
  · decide
def state16078 := stateFrom [14, 9, 2, 0] 1108349060 142885408
def cert16078 : SearchTree := .node [(16, .node []), (21, .node []), (29, .node [])]
theorem tree16078 : Closed state16078 := by
  apply closeTree state16078 [] cert16078
  · simp
  · decide
def state16108 := stateFrom [15, 9, 2, 0] 1107828868 75661888
def cert16108 : SearchTree := .node [(8, .node []), (11, .node []), (22, .node []), (28, .node [])]
theorem tree16108 : Closed state16108 := by
  apply closeTree state16108 [] cert16108
  · simp
  · decide
def state16174 := stateFrom [18, 9, 2, 0] 1107361924 8667648
def cert16174 : SearchTree := .node [(1, .node []), (11, .node [(13, .node [])]), (13, .node []), (17, .node []), (20, .node []), (29, .node [])]
theorem tree16174 : Closed state16174 := by
  apply closeTree state16174 [] cert16174
  · simp
  · decide
def state16204 := stateFrom [19, 9, 2, 0] 1107460228 13116928
def cert16204 : SearchTree := .node [(11, .node []), (14, .node []), (24, .node [(26, .node [])]), (26, .node [])]
theorem tree16204 : Closed state16204 := by
  apply closeTree state16204 [] cert16204
  · simp
  · decide
def state16222 := stateFrom [20, 9, 2, 0] 1107574916 11540992
def cert16222 : SearchTree := .node [(13, .node [])]
theorem tree16222 : Closed state16222 := by
  apply closeTree state16222 [] cert16222
  · simp
  · decide
def state16249 := stateFrom [21, 9, 2, 0] 1107828868 11540992
def cert16249 : SearchTree := .node [(14, .node []), (16, .node []), (23, .node []), (28, .node [])]
theorem tree16249 : Closed state16249 := by
  apply closeTree state16249 [] cert16249
  · simp
  · decide
def state16264 := stateFrom [22, 9, 2, 0] 1108349060 13116928
def cert16264 : SearchTree := .node [(24, .node []), (29, .node [])]
theorem tree16264 : Closed state16264 := by
  apply closeTree state16264 [] cert16264
  · simp
  · decide
def state16293 := stateFrom [23, 9, 2, 0] 1109395588 8667648
def cert16293 : SearchTree := .node [(16, .node []), (20, .node [])]
theorem tree16293 : Closed state16293 := by
  apply closeTree state16293 [] cert16293
  · simp
  · decide
def state16325 := stateFrom [24, 9, 2, 0] 1111491716 25330432
def cert16325 : SearchTree := .node [(14, .node [(19, .node [(5, .node [(15, .node [])]), (10, .node [(15, .node [])])])]), (19, .node []), (31, .node [])]
theorem tree16325 : Closed state16325 := by
  apply closeTree state16325 [] cert16325
  · simp
  · decide
def state16349 := stateFrom [26, 9, 2, 0] 1124073860 75661888
def cert16349 : SearchTree := .node [(1, .node []), (19, .node [])]
theorem tree16349 : Closed state16349 := by
  apply closeTree state16349 [] cert16349
  · simp
  · decide
end E34C.Sorted32
