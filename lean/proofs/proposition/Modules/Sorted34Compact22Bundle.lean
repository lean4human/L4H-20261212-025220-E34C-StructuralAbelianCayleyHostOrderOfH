import Sorted34Compact20Bundle

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state12879 := stateFrom [9, 1, 0] 8657043714 33554944
def cert12879 : SearchTree := .node [(11, .node [(3, .node []), (12, .node []), (17, .node []), (19, .node []), (21, .node [])]), (12, .hole 0), (13, .hole 1), (14, .hole 2), (15, .hole 3), (16, .hole 4), (18, .hole 5), (19, .hole 6), (20, .hole 7), (21, .hole 8), (23, .hole 9), (24, .hole 10), (25, .hole 11), (27, .hole 12), (28, .hole 13), (29, .hole 14), (30, .hole 15), (31, .hole 16), (32, .hole 17)]
theorem tree12879 : Closed state12879 := by
  apply closeTree state12879 [state12082, state12118, state12149, state12215, state12254, state12362, state12398, state12416, state12449, state12517, state12579, state12613, state12709, state12750, state12774, state12804, state12846, state12878] cert12879
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree12082
    · exact tree12118
    · exact tree12149
    · exact tree12215
    · exact tree12254
    · exact tree12362
    · exact tree12398
    · exact tree12416
    · exact tree12449
    · exact tree12517
    · exact tree12579
    · exact tree12613
    · exact tree12709
    · exact tree12750
    · exact tree12774
    · exact tree12804
    · exact tree12846
    · exact tree12878
  · decide
def state12954 := stateFrom [13, 10, 1, 0] 8627687938 2166367240
def cert12954 : SearchTree := .node [(4, .node []), (11, .node []), (14, .node []), (19, .node []), (32, .node [])]
theorem tree12954 : Closed state12954 := by
  apply closeTree state12954 [] cert12954
  · simp
  · decide
def state12995 := stateFrom [14, 10, 1, 0] 8625594882 1091585040
def cert12995 : SearchTree := .node [(12, .node []), (15, .node []), (23, .node [(31, .node [(17, .node [])])]), (27, .node []), (31, .node [])]
theorem tree12995 : Closed state12995 := by
  apply closeTree state12995 [] cert12995
  · simp
  · decide
def state13044 := stateFrom [15, 10, 1, 0] 8624554498 554206240
def cert13044 : SearchTree := .node [(6, .node []), (11, .node []), (16, .node []), (19, .node []), (24, .node [])]
theorem tree13044 : Closed state13044 := by
  apply closeTree state13044 [] cert13044
  · simp
  · decide
def state13091 := stateFrom [16, 10, 1, 0] 8624046594 285541440
def cert13091 : SearchTree := .node [(7, .node []), (11, .node []), (13, .node []), (17, .node []), (18, .node []), (30, .node [])]
theorem tree13091 : Closed state13091 := by
  apply closeTree state13091 [] cert13091
  · simp
  · decide
def state13126 := stateFrom [17, 10, 1, 0] 8623817218 151127168
def cert13126 : SearchTree := .node [(8, .node []), (11, .node []), (28, .node [])]
theorem tree13126 : Closed state13126 := by
  apply closeTree state13126 [] cert13126
  · simp
  · decide
def state13177 := stateFrom [18, 10, 1, 0] 8623620610 84215040
def cert13177 : SearchTree := .node [(3, .node []), (11, .node []), (14, .node []), (19, .node []), (27, .node []), (31, .node [])]
theorem tree13177 : Closed state13177 := by
  apply closeTree state13177 [] cert13177
  · simp
  · decide
def state13217 := stateFrom [11, 20, 10, 1, 0] 8624046594 26233856
def cert13217 : SearchTree := .node [(28, .node []), (29, .node [(15, .node [(6, .node []), (24, .node []), (31, .node [])]), (18, .node [(3, .node [])])])]
theorem tree13217 : Closed state13217 := by
  apply closeTree state13217 [] cert13217
  · simp
  · decide
def state13238 := stateFrom [20, 10, 1, 0] 8624046594 17843200
def cert13238 : SearchTree := .node [(11, .hole 0), (18, .node []), (21, .node []), (28, .node []), (29, .node []), (32, .node [])]
theorem tree13238 : Closed state13238 := by
  apply closeTree state13238 [state13217] cert13238
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree13217
  · decide
def state13265 := stateFrom [21, 10, 1, 0] 8624554498 27274240
def cert13265 : SearchTree := .node [(6, .node []), (12, .node []), (30, .node [])]
theorem tree13265 : Closed state13265 := by
  apply closeTree state13265 [] cert13265
  · simp
  · decide
def state13312 := stateFrom [31, 22, 10, 1, 0] 8625594882 3242202136
def cert13312 : SearchTree := .node []
theorem tree13312 : Closed state13312 := by
  apply closeTree state13312 [] cert13312
  · simp
  · decide
def state13313 := stateFrom [22, 10, 1, 0] 8625594882 20976640
def cert13313 : SearchTree := .node [(16, .node []), (18, .node []), (19, .node []), (23, .node [(31, .node [(17, .node [])])]), (24, .node []), (27, .node []), (31, .hole 0)]
theorem tree13313 : Closed state13313 := by
  apply closeTree state13313 [state13312] cert13313
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree13312
  · decide
def state13350 := stateFrom [23, 10, 1, 0] 8627687938 27274240
def cert13350 : SearchTree := .node [(11, .node []), (14, .node []), (24, .node []), (32, .node [])]
theorem tree13350 : Closed state13350 := by
  apply closeTree state13350 [] cert13350
  · simp
  · decide
def state13387 := stateFrom [24, 10, 1, 0] 8631880194 17843200
def cert13387 : SearchTree := .node [(13, .node []), (15, .node []), (17, .node []), (21, .node [])]
theorem tree13387 : Closed state13387 := by
  apply closeTree state13387 [] cert13387
  · simp
  · decide
def state13447 := stateFrom [17, 26, 10, 1, 0] 8757707394 84346112
def cert13447 : SearchTree := .node [(19, .node [(7, .node [(5, .node []), (14, .node [])])])]
theorem tree13447 : Closed state13447 := by
  apply closeTree state13447 [] cert13447
  · simp
  · decide
def state13461 := stateFrom [27, 26, 10, 1, 0] 8623620610 218432896
def cert13461 : SearchTree := .node []
theorem tree13461 : Closed state13461 := by
  apply closeTree state13461 [] cert13461
  · simp
  · decide
def state13462 := stateFrom [29, 26, 10, 1, 0] 10771530250 889521504
def cert13462 : SearchTree := .node []
theorem tree13462 : Closed state13462 := by
  apply closeTree state13462 [] cert13462
  · simp
  · decide
def state13464 := stateFrom [31, 26, 10, 1, 0] 9162465826 3305440536
def cert13464 : SearchTree := .node []
theorem tree13464 : Closed state13464 := by
  apply closeTree state13464 [] cert13464
  · simp
  · decide
def state13465 := stateFrom [32, 26, 10, 1, 0] 8896123458 6526665996
def cert13465 : SearchTree := .node []
theorem tree13465 : Closed state13465 := by
  apply closeTree state13465 [] cert13465
  · simp
  · decide
def state13466 := stateFrom [26, 10, 1, 0] 8623489538 84215040
def cert13466 : SearchTree := .node [(3, .node []), (6, .node []), (7, .node []), (11, .node []), (12, .node []), (14, .node []), (17, .hole 0), (19, .node []), (23, .node []), (27, .hole 1), (29, .hole 2), (31, .hole 3), (32, .hole 4)]
theorem tree13466 : Closed state13466 := by
  apply closeTree state13466 [state13447, state13461, state13462, state13464, state13465] cert13466
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree13447
    · exact tree13461
    · exact tree13462
    · exact tree13464
    · exact tree13465
  · decide
def state13512 := stateFrom [21, 19, 18, 27, 10, 1, 0] 8692704002 6872353996
def cert13512 : SearchTree := .node [(30, .node [])]
theorem tree13512 : Closed state13512 := by
  apply closeTree state13512 [] cert13512
  · simp
  · decide
def state13528 := stateFrom [25, 19, 18, 27, 10, 1, 0] 8690598658 4715414724
def cert13528 : SearchTree := .node [(12, .node []), (16, .node []), (24, .node []), (29, .node [])]
theorem tree13528 : Closed state13528 := by
  apply closeTree state13528 [] cert13528
  · simp
  · decide
def state13532 := stateFrom [30, 19, 18, 27, 10, 1, 0] 9764340498 2850020520
def cert13532 : SearchTree := .node [(21, .node []), (29, .node [])]
theorem tree13532 : Closed state13532 := by
  apply closeTree state13532 [] cert13532
  · simp
  · decide
def state13550 := stateFrom [33, 19, 18, 27, 10, 1, 0] 8690598658 4724870340
def cert13550 : SearchTree := .node [(7, .node [(24, .node [(15, .node [(16, .node [])]), (16, .node [])])]), (24, .node []), (32, .node [])]
theorem tree13550 : Closed state13550 := by
  apply closeTree state13550 [] cert13550
  · simp
  · decide
def state13551 := stateFrom [19, 18, 27, 10, 1, 0] 8690598658 152011904
def cert13551 : SearchTree := .node [(8, .node [(7, .node []), (16, .node []), (22, .node [])]), (13, .node [(4, .node []), (12, .node [])]), (21, .hole 0), (25, .hole 1), (30, .hole 2), (33, .hole 3)]
theorem tree13551 : Closed state13551 := by
  apply closeTree state13551 [state13512, state13528, state13532, state13550] cert13551
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree13512
    · exact tree13528
    · exact tree13532
    · exact tree13550
  · decide
end E34C.Sorted34

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state13558 := stateFrom [18, 27, 10, 1, 0] 8690598658 151454848
def cert13558 : SearchTree := .node [(19, .hole 0)]
theorem tree13558 : Closed state13558 := by
  apply closeTree state13558 [state13551] cert13558
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree13551
  · decide
def state13576 := stateFrom [27, 10, 1, 0] 8690598658 151127168
def cert13576 : SearchTree := .node [(11, .node []), (12, .node []), (18, .hole 0), (19, .node []), (28, .node []), (29, .node [])]
theorem tree13576 : Closed state13576 := by
  apply closeTree state13576 [state13558] cert13576
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree13558
  · decide
def state13629 := stateFrom [33, 19, 11, 28, 10, 1, 0] 8824947586 5131590756
def cert13629 : SearchTree := .node [(16, .node []), (24, .node [])]
theorem tree13629 : Closed state13629 := by
  apply closeTree state13629 [] cert13629
  · simp
  · decide
def state13630 := stateFrom [19, 11, 28, 10, 1, 0] 8824947586 294489152
def cert13630 : SearchTree := .node [(7, .node [(15, .node []), (16, .node [])]), (25, .node [(16, .node []), (24, .node [])]), (33, .hole 0)]
theorem tree13630 : Closed state13630 := by
  apply closeTree state13630 [state13629] cert13630
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree13629
  · decide
def state13634 := stateFrom [11, 28, 10, 1, 0] 8757838466 293932096
def cert13634 : SearchTree := .node [(19, .hole 0)]
theorem tree13634 : Closed state13634 := by
  apply closeTree state13634 [state13630] cert13634
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree13630
  · decide
def state13648 := stateFrom [19, 28, 10, 1, 0] 8757707394 286098496
def cert13648 : SearchTree := .node []
theorem tree13648 : Closed state13648 := by
  apply closeTree state13648 [] cert13648
  · simp
  · decide
def state13653 := stateFrom [29, 28, 10, 1, 0] 8758264450 822412384
def cert13653 : SearchTree := .node []
theorem tree13653 : Closed state13653 := by
  apply closeTree state13653 [] cert13653
  · simp
  · decide
def state13656 := stateFrom [28, 10, 1, 0] 8757707394 285541440
def cert13656 : SearchTree := .node [(3, .node [(11, .node [(25, .node [(16, .node []), (24, .node [])]), (33, .node [(16, .node [])])])]), (11, .hole 0), (17, .node []), (19, .hole 1), (29, .hole 2)]
theorem tree13656 : Closed state13656 := by
  apply closeTree state13656 [state13634, state13648, state13653] cert13656
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree13634
    · exact tree13648
    · exact tree13653
  · decide
def state13685 := stateFrom [29, 10, 1, 0] 8891925058 554206240
def cert13685 : SearchTree := .node [(4, .node []), (11, .node []), (30, .node [])]
theorem tree13685 : Closed state13685 := by
  apply closeTree state13685 [] cert13685
  · simp
  · decide
def state13708 := stateFrom [30, 10, 1, 0] 9160360482 1091585040
def cert13708 : SearchTree := .node [(11, .node []), (21, .node []), (31, .node [])]
theorem tree13708 : Closed state13708 := by
  apply closeTree state13708 [] cert13708
  · simp
  · decide
def state13749 := stateFrom [31, 10, 1, 0] 9697231378 2166367240
def cert13749 : SearchTree := .node [(6, .node [(14, .node [(17, .node [])])]), (11, .node []), (14, .node []), (27, .node []), (32, .node [])]
theorem tree13749 : Closed state13749 := by
  apply closeTree state13749 [] cert13749
  · simp
  · decide
def state13794 := stateFrom [32, 10, 1, 0] 10770973194 4315943940
def cert13794 : SearchTree := .node [(7, .node []), (11, .node []), (13, .node []), (19, .node []), (21, .node []), (23, .node []), (29, .node [])]
theorem tree13794 : Closed state13794 := by
  apply closeTree state13794 [] cert13794
  · simp
  · decide
def state13795 := stateFrom [10, 1, 0] 8623489538 16778240
def cert13795 : SearchTree := .node [(12, .node [(3, .node []), (13, .node []), (19, .node []), (21, .node []), (28, .node [])]), (13, .hole 0), (14, .hole 1), (15, .hole 2), (16, .hole 3), (17, .hole 4), (18, .hole 5), (20, .hole 6), (21, .hole 7), (22, .hole 8), (23, .hole 9), (24, .hole 10), (26, .hole 11), (27, .hole 12), (28, .hole 13), (29, .hole 14), (30, .hole 15), (31, .hole 16), (32, .hole 17)]
theorem tree13795 : Closed state13795 := by
  apply closeTree state13795 [state12954, state12995, state13044, state13091, state13126, state13177, state13238, state13265, state13313, state13350, state13387, state13466, state13576, state13656, state13685, state13708, state13749, state13794] cert13795
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree12954
    · exact tree12995
    · exact tree13044
    · exact tree13091
    · exact tree13126
    · exact tree13177
    · exact tree13238
    · exact tree13265
    · exact tree13313
    · exact tree13350
    · exact tree13387
    · exact tree13466
    · exact tree13576
    · exact tree13656
    · exact tree13685
    · exact tree13708
    · exact tree13749
    · exact tree13794
  · decide
def state13869 := stateFrom [14, 11, 1, 0] 8608818178 2156939272
def cert13869 : SearchTree := .node [(4, .node []), (12, .node []), (15, .node []), (18, .node []), (32, .node [])]
theorem tree13869 : Closed state13869 := by
  apply closeTree state13869 [] cert13869
  · simp
  · decide
def state13904 := stateFrom [15, 11, 1, 0] 8607777794 1082689552
def cert13904 : SearchTree := .node [(5, .node []), (12, .node []), (13, .node []), (16, .node []), (29, .node []), (31, .node []), (32, .node [])]
theorem tree13904 : Closed state13904 := by
  apply closeTree state13904 [] cert13904
  · simp
  · decide
def state13939 := stateFrom [19, 31, 30, 16, 11, 1, 0] 8608334850 3838122296
def cert13939 : SearchTree := .node [(5, .node [(9, .node []), (18, .node [])]), (9, .node []), (18, .node [])]
theorem tree13939 : Closed state13939 := by
  apply closeTree state13939 [] cert13939
  · simp
  · decide
def state13964 := stateFrom [33, 31, 30, 16, 11, 1, 0] 8608334850 8066111548
def cert13964 : SearchTree := .node [(9, .node []), (13, .node [])]
theorem tree13964 : Closed state13964 := by
  apply closeTree state13964 [] cert13964
  · simp
  · decide
def state13965 := stateFrom [31, 30, 16, 11, 1, 0] 8608334850 3766814776
def cert13965 : SearchTree := .node [(14, .node [(13, .node []), (28, .node [])]), (19, .hole 0), (24, .node [(4, .node []), (5, .node [(9, .node [])]), (9, .node [])]), (33, .hole 1)]
theorem tree13965 : Closed state13965 := by
  apply closeTree state13965 [state13939, state13964] cert13965
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree13939
    · exact tree13964
  · decide
def state13966 := stateFrom [30, 16, 11, 1, 0] 8608334850 1619331120
def cert13966 : SearchTree := .node [(31, .hole 0)]
theorem tree13966 : Closed state13966 := by
  apply closeTree state13966 [state13965] cert13966
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree13965
  · decide
def state13968 := stateFrom [16, 11, 1, 0] 8607269890 545589280
def cert13968 : SearchTree := .node [(12, .node []), (26, .node []), (30, .hole 0), (31, .node [])]
theorem tree13968 : Closed state13968 := by
  apply closeTree state13968 [state13966] cert13968
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree13966
  · decide
def state13999 := stateFrom [17, 11, 1, 0] 8607040514 276957248
def cert13999 : SearchTree := .node [(12, .node []), (21, .node []), (27, .node []), (29, .node []), (31, .node [])]
theorem tree13999 : Closed state13999 := by
  apply closeTree state13999 [] cert13999
  · simp
  · decide
def state14058 := stateFrom [19, 18, 11, 1, 0] 8673953026 143493248
def cert14058 : SearchTree := .node [(20, .node []), (28, .node [(33, .node [(7, .node []), (16, .node [])])])]
theorem tree14058 : Closed state14058 := by
  apply closeTree state14058 [] cert14058
  · simp
  · decide
def state14075 := stateFrom [31, 18, 11, 1, 0] 8610014210 3364161688
def cert14075 : SearchTree := .node [(32, .node [(20, .node [])])]
theorem tree14075 : Closed state14075 := by
  apply closeTree state14075 [] cert14075
  · simp
  · decide
def state14077 := stateFrom [18, 11, 1, 0] 8606843906 142936192
def cert14077 : SearchTree := .node [(8, .node []), (12, .node []), (14, .node []), (15, .node []), (19, .hole 0), (20, .node []), (21, .node []), (28, .node []), (31, .hole 1), (32, .node [])]
theorem tree14077 : Closed state14077 := by
  apply closeTree state14077 [state14058, state14075] cert14077
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree14058
    · exact tree14075
  · decide
end E34C.Sorted34
