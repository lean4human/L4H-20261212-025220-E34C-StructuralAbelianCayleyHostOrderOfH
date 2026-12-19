import Sorted32Compact32Bundle

namespace E34C.Sorted32
set_option maxRecDepth 10000
def state21815 := stateFrom [22, 7, 4, 0] 805584920 37913728
def cert21815 : SearchTree := .node [(21, .node [(25, .node [(14, .node [(15, .node [])])])]), (25, .node []), (26, .node [])]
theorem tree21815 : Closed state21815 := by
  apply closeTree state21815 [] cert21815
  · simp
  · decide
def state21858 := stateFrom [23, 7, 4, 0] 805838872 42009216
def cert21858 : SearchTree := .node [(10, .node []), (11, .node []), (15, .node []), (20, .node []), (26, .node []), (27, .node []), (31, .node [])]
theorem tree21858 : Closed state21858 := by
  apply closeTree state21858 [] cert21858
  · simp
  · decide
def state21878 := stateFrom [24, 7, 4, 0] 806359064 50495872
def cert21878 : SearchTree := .node [(21, .node []), (23, .node []), (27, .node [])]
theorem tree21878 : Closed state21878 := by
  apply closeTree state21878 [] cert21878
  · simp
  · decide
def state21907 := stateFrom [25, 7, 4, 0] 807405592 33833088
def cert21907 : SearchTree := .node [(10, .node []), (22, .node [])]
theorem tree21907 : Closed state21907 := by
  apply closeTree state21907 [] cert21907
  · simp
  · decide
def state21934 := stateFrom [26, 7, 4, 0] 809501720 101195968
def cert21934 : SearchTree := .node [(11, .node []), (17, .node []), (23, .node []), (30, .node [])]
theorem tree21934 : Closed state21934 := by
  apply closeTree state21934 [] cert21934
  · simp
  · decide
def state21954 := stateFrom [27, 7, 4, 0] 813695512 168824992
def cert21954 : SearchTree := .node [(11, .node []), (30, .node []), (31, .node [])]
theorem tree21954 : Closed state21954 := by
  apply closeTree state21954 [] cert21954
  · simp
  · decide
def state21982 := stateFrom [30, 7, 4, 0] 872415320 1115685508
def cert21982 : SearchTree := .node [(2, .node []), (11, .node []), (13, .node []), (20, .node [])]
theorem tree21982 : Closed state21982 := by
  apply closeTree state21982 [] cert21982
  · simp
  · decide
def state22006 := stateFrom [31, 7, 4, 0] 939524152 2197815682
def cert22006 : SearchTree := .node [(2, .node [])]
theorem tree22006 : Closed state22006 := by
  apply closeTree state22006 [] cert22006
  · simp
  · decide
def state22007 := stateFrom [7, 4, 0] 805306392 33554560
def cert22007 : SearchTree := .node [(8, .hole 0), (9, .hole 1), (12, .node [(9, .node []), (10, .node []), (11, .node [(15, .node [])]), (15, .node []), (16, .node []), (20, .node [])]), (13, .hole 2), (14, .hole 3), (15, .hole 4), (16, .hole 5), (17, .hole 6), (19, .hole 7), (20, .hole 8), (21, .hole 9), (22, .hole 10), (23, .hole 11), (24, .hole 12), (25, .hole 13), (26, .hole 14), (27, .hole 15), (30, .hole 16), (31, .hole 17)]
theorem tree22007 : Closed state22007 := by
  apply closeTree state22007 [state21434, state21487, state21578, state21615, state21632, state21655, state21691, state21713, state21747, state21778, state21815, state21858, state21878, state21907, state21934, state21954, state21982, state22006] cert22007
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree21434
    · exact tree21487
    · exact tree21578
    · exact tree21615
    · exact tree21632
    · exact tree21655
    · exact tree21691
    · exact tree21713
    · exact tree21747
    · exact tree21778
    · exact tree21815
    · exact tree21858
    · exact tree21878
    · exact tree21907
    · exact tree21934
    · exact tree21954
    · exact tree21982
    · exact tree22006
  · decide
def state22071 := stateFrom [30, 14, 8, 4, 0] 272696336 1157906756
def cert22071 : SearchTree := .node []
theorem tree22071 : Closed state22071 := by
  apply closeTree state22071 [] cert22071
  · simp
  · decide
def state22072 := stateFrom [14, 8, 4, 0] 272630800 84164928
def cert22072 : SearchTree := .node [(11, .node []), (12, .node []), (13, .node [(18, .node [(27, .node [])])]), (18, .node [(30, .node [])]), (24, .node []), (30, .hole 0)]
theorem tree22072 : Closed state22072 := by
  apply closeTree state22072 [state22071] cert22072
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree22071
  · decide
def state22111 := stateFrom [16, 8, 4, 0] 269488144 16843008
def cert22111 : SearchTree := .node [(1, .node []), (2, .node []), (3, .node []), (5, .node []), (7, .node []), (14, .node [])]
theorem tree22111 : Closed state22111 := by
  apply closeTree state22111 [] cert22111
  · simp
  · decide
def state22170 := stateFrom [20, 8, 4, 0] 268501008 17830144
def cert22170 : SearchTree := .node [(1, .node []), (2, .node [(24, .node [])]), (3, .node []), (5, .node []), (7, .node []), (14, .node []), (24, .node [])]
theorem tree22170 : Closed state22170 := by
  apply closeTree state22170 [] cert22170
  · simp
  · decide
def state22211 := stateFrom [24, 8, 4, 0] 269488144 16843008
def cert22211 : SearchTree := .node [(1, .node []), (2, .node []), (3, .node []), (5, .node []), (7, .node []), (10, .node [])]
theorem tree22211 : Closed state22211 := by
  apply closeTree state22211 [] cert22211
  · simp
  · decide
def state22212 := stateFrom [8, 4, 0] 268435472 16777472
def cert22212 : SearchTree := .node [(10, .node [(9, .node []), (11, .node []), (14, .node []), (24, .node [])]), (14, .hole 0), (16, .hole 1), (20, .hole 2), (24, .hole 3)]
theorem tree22212 : Closed state22212 := by
  apply closeTree state22212 [state22072, state22111, state22170, state22211] cert22212
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree22072
    · exact tree22111
    · exact tree22170
    · exact tree22211
  · decide
def state22283 := stateFrom [15, 10, 4, 0] 337643600 138576928
def cert22283 : SearchTree := .node [(9, .node []), (14, .node []), (19, .node []), (31, .node [])]
theorem tree22283 : Closed state22283 := by
  apply closeTree state22283 [] cert22283
  · simp
  · decide
def state22336 := stateFrom [18, 20, 10, 4, 0] 1426129236 5526528
def cert22336 : SearchTree := .node []
theorem tree22336 : Closed state22336 := by
  apply closeTree state22336 [] cert22336
  · simp
  · decide
def state22337 := stateFrom [24, 20, 10, 4, 0] 335888464 22025472
def cert22337 : SearchTree := .node []
theorem tree22337 : Closed state22337 := by
  apply closeTree state22337 [] cert22337
  · simp
  · decide
def state22338 := stateFrom [20, 10, 4, 0] 335609936 5248000
def cert22338 : SearchTree := .node [(1, .node [(14, .node [])]), (2, .node []), (9, .node []), (13, .node []), (14, .node [(18, .node [])]), (15, .node []), (18, .hole 0), (24, .hole 1)]
theorem tree22338 : Closed state22338 := by
  apply closeTree state22338 [state22336, state22337] cert22338
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree22336
    · exact tree22337
  · decide
def state22345 := stateFrom [22, 10, 4, 0] 335822928 5248000
def cert22345 : SearchTree := .node [(16, .node []), (24, .node [])]
theorem tree22345 : Closed state22345 := by
  apply closeTree state22345 [] cert22345
  · simp
  · decide
def state22353 := stateFrom [24, 10, 4, 0] 336597072 21251328
def cert22353 : SearchTree := .node [(22, .node [])]
theorem tree22353 : Closed state22353 := by
  apply closeTree state22353 [] cert22353
  · simp
  · decide
def state22380 := stateFrom [30, 10, 4, 0] 335544400 1078989828
def cert22380 : SearchTree := .node [(2, .node [(16, .node [])]), (13, .node []), (14, .node []), (16, .node []), (24, .node [])]
theorem tree22380 : Closed state22380 := by
  apply closeTree state22380 [] cert22380
  · simp
  · decide
def state22381 := stateFrom [10, 4, 0] 335544400 4195328
def cert22381 : SearchTree := .node [(11, .node [(14, .node []), (17, .node [])]), (12, .node [(16, .node []), (18, .node [])]), (13, .node [(19, .node [])]), (15, .hole 0), (20, .hole 1), (22, .hole 2), (24, .hole 3), (30, .hole 4)]
theorem tree22381 : Closed state22381 := by
  apply closeTree state22381 [state22283, state22338, state22345, state22353, state22380] cert22381
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree22283
    · exact tree22338
    · exact tree22345
    · exact tree22353
    · exact tree22380
  · decide
def state22438 := stateFrom [20, 14, 4, 0] 272696336 68440128
def cert22438 : SearchTree := .node [(1, .node []), (18, .node []), (24, .node []), (30, .node [])]
theorem tree22438 : Closed state22438 := by
  apply closeTree state22438 [] cert22438
  · simp
  · decide
end E34C.Sorted32

namespace E34C.Sorted32
set_option maxRecDepth 10000
def state22462 := stateFrom [26, 14, 4, 0] 272630800 68440128
def cert22462 : SearchTree := .node [(5, .node []), (16, .node [(18, .node [])]), (18, .node []), (24, .node []), (30, .node [])]
theorem tree22462 : Closed state22462 := by
  apply closeTree state22462 [] cert22462
  · simp
  · decide
def state22513 := stateFrom [22, 24, 20, 30, 14, 4, 0] 339739728 1091916036
def cert22513 : SearchTree := .node [(12, .node [])]
theorem tree22513 : Closed state22513 := by
  apply closeTree state22513 [] cert22513
  · simp
  · decide
def state22518 := stateFrom [29, 24, 20, 30, 14, 4, 0] 876610648 3415724966
def cert22518 : SearchTree := .node [(25, .node [])]
theorem tree22518 : Closed state22518 := by
  apply closeTree state22518 [] cert22518
  · simp
  · decide
def state22519 := stateFrom [24, 20, 30, 14, 4, 0] 339739728 1091916036
def cert22519 : SearchTree := .node [(5, .node [(1, .node [])]), (6, .node [(12, .node [])]), (13, .node [(9, .node [])]), (21, .node [(17, .node [])]), (22, .hole 0), (29, .hole 1)]
theorem tree22519 : Closed state22519 := by
  apply closeTree state22519 [state22513, state22518] cert22519
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree22513
    · exact tree22518
  · decide
def state22520 := stateFrom [20, 30, 14, 4, 0] 339739728 1075138564
def cert22520 : SearchTree := .node [(24, .hole 0)]
theorem tree22520 : Closed state22520 := by
  apply closeTree state22520 [state22519] cert22520
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree22519
  · decide
def state22522 := stateFrom [30, 14, 4, 0] 339739728 1074085892
def cert22522 : SearchTree := .node [(2, .node []), (18, .node []), (20, .hole 0), (24, .node [])]
theorem tree22522 : Closed state22522 := by
  apply closeTree state22522 [state22520] cert22522
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree22520
  · decide
def state22523 := stateFrom [14, 4, 0] 272630800 278528
def cert22523 : SearchTree := .node [(15, .node [(5, .node []), (18, .node []), (19, .node []), (20, .node [])]), (16, .node [(6, .node [])]), (20, .hole 0), (26, .hole 1), (30, .hole 2)]
theorem tree22523 : Closed state22523 := by
  apply closeTree state22523 [state22438, state22462, state22522] cert22523
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree22438
    · exact tree22462
    · exact tree22522
  · decide
def state22582 := stateFrom [16, 4, 0] 269488144 65536
def cert22582 : SearchTree := .node [(24, .node [(1, .node []), (2, .node [(6, .node [])]), (3, .node []), (5, .node []), (6, .node []), (7, .node [])])]
theorem tree22582 : Closed state22582 := by
  apply closeTree state22582 [] cert22582
  · simp
  · decide
def state22585 := stateFrom [4, 0] 268435472 0
def cert22585 : SearchTree := .node [(1, .hole 0), (3, .hole 1), (5, .hole 2), (6, .hole 3), (7, .hole 4), (8, .hole 5), (10, .hole 6), (12, .node [(14, .node [(18, .node []), (20, .node [])])]), (14, .hole 7), (16, .hole 8), (20, .node []), (24, .node [])]
theorem tree22585 : Closed state22585 := by
  apply closeTree state22585 [state19355, state20194, state20897, state21338, state22007, state22212, state22381, state22523, state22582] cert22585
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree19355
    · exact tree20194
    · exact tree20897
    · exact tree21338
    · exact tree22007
    · exact tree22212
    · exact tree22381
    · exact tree22523
    · exact tree22582
  · decide
def state22651 := stateFrom [3, 1, 8, 0] 184549792 3758096398
def cert22651 : SearchTree := .node [(9, .node []), (18, .node []), (28, .node [])]
theorem tree22651 : Closed state22651 := by
  apply closeTree state22651 [] cert22651
  · simp
  · decide
def state22673 := stateFrom [5, 1, 8, 0] 587202952 2550136882
def cert22673 : SearchTree := .node [(12, .node []), (26, .node []), (30, .node [])]
theorem tree22673 : Closed state22673 := by
  apply closeTree state22673 [] cert22673
  · simp
  · decide
def state22693 := stateFrom [6, 1, 8, 0] 1124073860 2348810338
def cert22693 : SearchTree := .node [(9, .node []), (31, .node [])]
theorem tree22693 : Closed state22693 := by
  apply closeTree state22693 [] cert22693
  · simp
  · decide
def state22722 := stateFrom [10, 1, 8, 0] 1124073860 2160068098
def cert22722 : SearchTree := .node [(3, .node []), (17, .node []), (18, .node []), (26, .node [])]
theorem tree22722 : Closed state22722 := by
  apply closeTree state22722 [] cert22722
  · simp
  · decide
def state22762 := stateFrom [11, 1, 8, 0] 587202952 2153778178
def cert22762 : SearchTree := .node [(4, .node []), (6, .node []), (18, .node []), (19, .node []), (26, .node [])]
theorem tree22762 : Closed state22762 := by
  apply closeTree state22762 [] cert22762
  · simp
  · decide
def state22791 := stateFrom [12, 1, 8, 0] 318767504 2150635522
def cert22791 : SearchTree := .node [(5, .node []), (9, .node []), (19, .node []), (20, .node []), (29, .node [])]
theorem tree22791 : Closed state22791 := by
  apply closeTree state22791 [] cert22791
  · simp
  · decide
def state22815 := stateFrom [13, 1, 8, 0] 184549792 2149068802
def cert22815 : SearchTree := .node [(6, .node []), (18, .node []), (28, .node [])]
theorem tree22815 : Closed state22815 := by
  apply closeTree state22815 [] cert22815
  · simp
  · decide
def state22838 := stateFrom [14, 1, 8, 0] 117440960 2148294658
def cert22838 : SearchTree := .node [(9, .node []), (21, .node [])]
theorem tree22838 : Closed state22838 := by
  apply closeTree state22838 [] cert22838
  · simp
  · decide
def state22916 := stateFrom [21, 15, 1, 8, 0] 118493632 2150557698
def cert22916 : SearchTree := .node [(27, .node [])]
theorem tree22916 : Closed state22916 := by
  apply closeTree state22916 [] cert22916
  · simp
  · decide
def state22923 := stateFrom [22, 15, 1, 8, 0] 52431232 2152121346
def cert22923 : SearchTree := .node [(26, .node [])]
theorem tree22923 : Closed state22923 := by
  apply closeTree state22923 [] cert22923
  · simp
  · decide
def state22928 := stateFrom [23, 15, 1, 8, 0] 54527360 2156315138
def cert22928 : SearchTree := .node []
theorem tree22928 : Closed state22928 := by
  apply closeTree state22928 [] cert22928
  · simp
  · decide
def state22931 := stateFrom [26, 15, 1, 8, 0] 52431232 2215034946
def cert22931 : SearchTree := .node []
theorem tree22931 : Closed state22931 := by
  apply closeTree state22931 [] cert22931
  · simp
  · decide
def state22933 := stateFrom [27, 15, 1, 8, 0] 118493632 2282676258
def cert22933 : SearchTree := .node []
theorem tree22933 : Closed state22933 := by
  apply closeTree state22933 [] cert22933
  · simp
  · decide
def state22935 := stateFrom [31, 15, 1, 8, 0] 1124139396 2156315138
def cert22935 : SearchTree := .node []
theorem tree22935 : Closed state22935 := by
  apply closeTree state22935 [] cert22935
  · simp
  · decide
def state22936 := stateFrom [15, 1, 8, 0] 50332032 2147926018
def cert22936 : SearchTree := .node [(4, .node [(12, .node [])]), (5, .node []), (9, .node [(21, .node [])]), (11, .node []), (12, .node []), (17, .node []), (21, .hole 0), (22, .hole 1), (23, .hole 2), (26, .hole 3), (27, .hole 4), (31, .hole 5)]
theorem tree22936 : Closed state22936 := by
  apply closeTree state22936 [state22916, state22923, state22928, state22931, state22933, state22935] cert22936
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree22916
    · exact tree22923
    · exact tree22928
    · exact tree22931
    · exact tree22933
    · exact tree22935
  · decide
def state22993 := stateFrom [16, 1, 8, 0] 50332032 2147713026
def cert22993 : SearchTree := .node [(4, .node []), (5, .node []), (9, .node []), (10, .node []), (20, .node []), (21, .node []), (23, .node []), (26, .node [])]
theorem tree22993 : Closed state22993 := by
  apply closeTree state22993 [] cert22993
  · simp
  · decide
def state23032 := stateFrom [17, 1, 8, 0] 58721152 2147713026
def cert23032 : SearchTree := .node [(5, .node []), (10, .node []), (13, .node []), (21, .node []), (26, .node []), (29, .node [])]
theorem tree23032 : Closed state23032 := by
  apply closeTree state23032 [] cert23032
  · simp
  · decide
def state23054 := stateFrom [18, 1, 8, 0] 54527360 2147926018
def cert23054 : SearchTree := .node [(11, .node []), (23, .node []), (26, .node [])]
theorem tree23054 : Closed state23054 := by
  apply closeTree state23054 [] cert23054
  · simp
  · decide
def state23088 := stateFrom [19, 1, 8, 0] 52431232 2148294658
def cert23088 : SearchTree := .node [(12, .node []), (22, .node [(30, .node [(3, .node [])])]), (26, .node []), (30, .node [])]
theorem tree23088 : Closed state23088 := by
  apply closeTree state23088 [] cert23088
  · simp
  · decide
end E34C.Sorted32
