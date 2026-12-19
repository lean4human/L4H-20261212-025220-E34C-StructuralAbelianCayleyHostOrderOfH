import Sorted30Compact28Bundle

namespace E34C.Sorted30
set_option maxRecDepth 10000
def state21775 := stateFrom [19, 9, 6, 0] 151134280 3673600
def cert21775 : SearchTree := .node [(2, .node [(26, .node [])]), (16, .node [(22, .node [])]), (22, .node []), (26, .node [])]
theorem tree21775 : Closed state21775 := by
  apply closeTree state21775 [] cert21775
  · simp
  · decide
def state21787 := stateFrom [9, 6, 0] 150995016 2097664
def cert21787 : SearchTree := .node [(10, .node [(7, .node []), (13, .node [])]), (13, .node [(16, .node []), (19, .node [])]), (16, .hole 0), (19, .hole 1), (21, .node [])]
theorem tree21787 : Closed state21787 := by
  apply closeTree state21787 [state21745, state21775] cert21787
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree21745
    · exact tree21775
  · decide
def state21837 := stateFrom [12, 10, 6, 0] 83886160 269751300
def cert21837 : SearchTree := .node [(11, .node []), (16, .node []), (18, .node []), (25, .node [])]
theorem tree21837 : Closed state21837 := by
  apply closeTree state21837 [] cert21837
  · simp
  · decide
def state21875 := stateFrom [15, 10, 6, 0] 85983824 34636832
def cert21875 : SearchTree := .node [(11, .node []), (19, .node [])]
theorem tree21875 : Closed state21875 := by
  apply closeTree state21875 [] cert21875
  · simp
  · decide
def state21901 := stateFrom [19, 10, 6, 0] 84025424 3673600
def cert21901 : SearchTree := .node [(25, .node [])]
theorem tree21901 : Closed state21901 := by
  apply closeTree state21901 [] cert21901
  · simp
  · decide
def state21917 := stateFrom [20, 10, 6, 0] 83968080 1049600
def cert21917 : SearchTree := .node [(18, .node [])]
theorem tree21917 : Closed state21917 := by
  apply closeTree state21917 [] cert21917
  · simp
  · decide
def state21940 := stateFrom [21, 10, 6, 0] 83918928 3673600
def cert21940 : SearchTree := .node [(16, .node []), (17, .node []), (25, .node []), (27, .node [])]
theorem tree21940 : Closed state21940 := by
  apply closeTree state21940 [] cert21940
  · simp
  · decide
def state21952 := stateFrom [22, 10, 6, 0] 83968080 5510400
def cert21952 : SearchTree := .node []
theorem tree21952 : Closed state21952 := by
  apply closeTree state21952 [] cert21952
  · simp
  · decide
def state21973 := stateFrom [25, 10, 6, 0] 84412496 34636832
def cert21973 : SearchTree := .node [(14, .node []), (21, .node []), (29, .node [])]
theorem tree21973 : Closed state21973 := by
  apply closeTree state21973 [] cert21973
  · simp
  · decide
def state21984 := stateFrom [27, 10, 6, 0] 85983824 135406600
def cert21984 : SearchTree := .node []
theorem tree21984 : Closed state21984 := by
  apply closeTree state21984 [] cert21984
  · simp
  · decide
def state21996 := stateFrom [28, 10, 6, 0] 88080720 269751300
def cert21996 : SearchTree := .node []
theorem tree21996 : Closed state21996 := by
  apply closeTree state21996 [] cert21996
  · simp
  · decide
def state22011 := stateFrom [29, 10, 6, 0] 92274896 538446850
def cert22011 : SearchTree := .node [(3, .node [])]
theorem tree22011 : Closed state22011 := by
  apply closeTree state22011 [] cert22011
  · simp
  · decide
def state22012 := stateFrom [10, 6, 0] 83886160 1049600
def cert22012 : SearchTree := .node [(11, .node [(7, .node []), (15, .node []), (16, .node [])]), (12, .hole 0), (13, .node [(17, .node [])]), (15, .hole 1), (17, .node [(21, .node [])]), (19, .hole 2), (20, .hole 3), (21, .hole 4), (22, .hole 5), (25, .hole 6), (27, .hole 7), (28, .hole 8), (29, .hole 9)]
theorem tree22012 : Closed state22012 := by
  apply closeTree state22012 [state21837, state21875, state21901, state21917, state21940, state21952, state21973, state21984, state21996, state22011] cert22012
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree21837
    · exact tree21875
    · exact tree21901
    · exact tree21917
    · exact tree21940
    · exact tree21952
    · exact tree21973
    · exact tree21984
    · exact tree21996
    · exact tree22011
  · decide
def state22050 := stateFrom [13, 12, 6, 0] 25166016 537276418
def cert22050 : SearchTree := .node [(5, .node [(20, .node [(15, .node []), (22, .node [])])]), (18, .node []), (19, .node []), (20, .node []), (28, .node [])]
theorem tree22050 : Closed state22050 := by
  apply closeTree state22050 [] cert22050
  · simp
  · decide
def state22120 := stateFrom [19, 12, 6, 0] 16916544 9181312
def cert22120 : SearchTree := .node [(2, .node []), (18, .node []), (25, .node []), (29, .node [])]
theorem tree22120 : Closed state22120 := by
  apply closeTree state22120 [] cert22120
  · simp
  · decide
def state22181 := stateFrom [13, 21, 12, 6, 0] 557875522 10891904
def cert22181 : SearchTree := .node []
theorem tree22181 : Closed state22181 := by
  apply closeTree state22181 [] cert22181
  · simp
  · decide
def state22188 := stateFrom [16, 21, 12, 6, 0] 117473392 3495424
def cert22188 : SearchTree := .node []
theorem tree22188 : Closed state22188 := by
  apply closeTree state22188 [] cert22188
  · simp
  · decide
def state22190 := stateFrom [18, 21, 12, 6, 0] 151027784 2363904
def cert22190 : SearchTree := .node []
theorem tree22190 : Closed state22190 := by
  apply closeTree state22190 [] cert22190
  · simp
  · decide
def state22192 := stateFrom [27, 21, 12, 6, 0] 16810048 136581640
def cert22192 : SearchTree := .node []
theorem tree22192 : Closed state22192 := by
  apply closeTree state22192 [] cert22192
  · simp
  · decide
def state22193 := stateFrom [21, 12, 6, 0] 16810048 2363904
def cert22193 : SearchTree := .node [(1, .node []), (2, .node []), (4, .node []), (5, .node [(28, .node [])]), (8, .node [(25, .node [])]), (10, .node []), (13, .hole 0), (16, .hole 1), (18, .hole 2), (27, .hole 3)]
theorem tree22193 : Closed state22193 := by
  apply closeTree state22193 [state22181, state22188, state22190, state22192] cert22193
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree22181
    · exact tree22188
    · exact tree22190
    · exact tree22192
  · decide
def state22215 := stateFrom [27, 12, 6, 0] 18874944 134516744
def cert22215 : SearchTree := .node [(3, .node []), (18, .node [])]
theorem tree22215 : Closed state22215 := by
  apply closeTree state22215 [] cert22215
  · simp
  · decide
def state22216 := stateFrom [12, 6, 0] 16777280 266240
def cert22216 : SearchTree := .node [(13, .hole 0), (15, .node []), (16, .node [(1, .node []), (14, .node []), (18, .node []), (19, .node []), (22, .node []), (29, .node [])]), (19, .hole 1), (21, .hole 2), (27, .hole 3)]
theorem tree22216 : Closed state22216 := by
  apply closeTree state22216 [state22050, state22120, state22193, state22215] cert22216
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree22050
    · exact tree22120
    · exact tree22193
    · exact tree22215
  · decide
def state22272 := stateFrom [16, 13, 6, 0] 26215616 134438920
def cert22272 : SearchTree := .node [(9, .node [])]
theorem tree22272 : Closed state22272 := by
  apply closeTree state22272 [] cert22272
  · simp
  · decide
def state22296 := stateFrom [17, 13, 6, 0] 25692352 67248144
def cert22296 : SearchTree := .node [(2, .node [])]
theorem tree22296 : Closed state22296 := by
  apply closeTree state22296 [] cert22296
  · simp
  · decide
def state22331 := stateFrom [19, 21, 13, 6, 0] 293634244 6957824
def cert22331 : SearchTree := .node []
theorem tree22331 : Closed state22331 := by
  apply closeTree state22331 [] cert22331
  · simp
  · decide
def state22332 := stateFrom [20, 21, 13, 6, 0] 562069698 7563008
def cert22332 : SearchTree := .node []
theorem tree22332 : Closed state22332 := by
  apply closeTree state22332 [] cert22332
  · simp
  · decide
def state22335 := stateFrom [27, 21, 13, 6, 0] 25280704 140649224
def cert22335 : SearchTree := .node []
theorem tree22335 : Closed state22335 := by
  apply closeTree state22335 [] cert22335
  · simp
  · decide
def state22336 := stateFrom [28, 21, 13, 6, 0] 25198784 274866948
def cert22336 : SearchTree := .node []
theorem tree22336 : Closed state22336 := by
  apply closeTree state22336 [] cert22336
  · simp
  · decide
def state22337 := stateFrom [21, 13, 6, 0] 25198784 6431488
def cert22337 : SearchTree := .node [(14, .node [(20, .node [(1, .node [(2, .node []), (25, .node [])]), (23, .node [(16, .node []), (17, .node [])])])]), (19, .hole 0), (20, .hole 1), (27, .hole 2), (28, .hole 3)]
theorem tree22337 : Closed state22337 := by
  apply closeTree state22337 [state22331, state22332, state22335, state22336] cert22337
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree22331
    · exact tree22332
    · exact tree22335
    · exact tree22336
  · decide
def state22349 := stateFrom [22, 13, 6, 0] 25247936 6431488
def cert22349 : SearchTree := .node [(28, .node [])]
theorem tree22349 : Closed state22349 := by
  apply closeTree state22349 [] cert22349
  · simp
  · decide
def state22367 := stateFrom [25, 13, 6, 0] 25692352 33959968
def cert22367 : SearchTree := .node [(2, .node [])]
theorem tree22367 : Closed state22367 := by
  apply closeTree state22367 [] cert22367
  · simp
  · decide
def state22401 := stateFrom [26, 13, 6, 0] 26215616 67248144
def cert22401 : SearchTree := .node [(3, .node [(19, .node [])]), (19, .node [])]
theorem tree22401 : Closed state22401 := by
  apply closeTree state22401 [] cert22401
  · simp
  · decide
def state22419 := stateFrom [27, 13, 6, 0] 27263680 134438920
def cert22419 : SearchTree := .node [(4, .node []), (20, .node [])]
theorem tree22419 : Closed state22419 := by
  apply closeTree state22419 [] cert22419
  · simp
  · decide
def state22460 := stateFrom [20, 28, 13, 6, 0] 29360576 269739012
def cert22460 : SearchTree := .node [(21, .node [(8, .node []), (23, .node [(16, .node [])])])]
theorem tree22460 : Closed state22460 := by
  apply closeTree state22460 [] cert22460
  · simp
  · decide
end E34C.Sorted30

namespace E34C.Sorted30
set_option maxRecDepth 10000
def state22466 := stateFrom [28, 13, 6, 0] 29360576 268607492
def cert22466 : SearchTree := .node [(5, .node [(21, .node [(8, .node []), (23, .node [(1, .node [])])])]), (20, .hole 0), (21, .node [])]
theorem tree22466 : Closed state22466 := by
  apply closeTree state22466 [state22460] cert22466
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree22460
  · decide
def state22511 := stateFrom [22, 29, 13, 6, 0] 27263680 541286658
def cert22511 : SearchTree := .node []
theorem tree22511 : Closed state22511 := by
  apply closeTree state22511 [] cert22511
  · simp
  · decide
def state22513 := stateFrom [29, 13, 6, 0] 25166016 537092098
def cert22513 : SearchTree := .node [(3, .node []), (5, .node [(20, .node [])]), (9, .node [(19, .node [])]), (19, .node []), (20, .node []), (21, .node []), (22, .hole 0)]
theorem tree22513 : Closed state22513 := by
  apply closeTree state22513 [state22511] cert22513
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree22511
  · decide
def state22514 := stateFrom [13, 6, 0] 25166016 139264
def cert22514 : SearchTree := .node [(14, .node [(5, .node [(20, .node [])]), (20, .node []), (21, .node [])]), (15, .node [(14, .node []), (22, .node [])]), (16, .hole 0), (17, .hole 1), (21, .hole 2), (22, .hole 3), (25, .hole 4), (26, .hole 5), (27, .hole 6), (28, .hole 7), (29, .hole 8)]
theorem tree22514 : Closed state22514 := by
  apply closeTree state22514 [state22272, state22296, state22337, state22349, state22367, state22401, state22419, state22466, state22513] cert22514
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree22272
    · exact tree22296
    · exact tree22337
    · exact tree22349
    · exact tree22367
    · exact tree22401
    · exact tree22419
    · exact tree22466
    · exact tree22513
  · decide
def state22628 := stateFrom [21, 16, 6, 0] 17859648 35734048
def cert22628 : SearchTree := .node [(1, .node []), (22, .node []), (27, .node [])]
theorem tree22628 : Closed state22628 := by
  apply closeTree state22628 [] cert22628
  · simp
  · decide
def state22659 := stateFrom [23, 16, 6, 0] 17966144 8470656
def cert22659 : SearchTree := .node [(3, .node [(29, .node [])]), (29, .node [])]
theorem tree22659 : Closed state22659 := by
  apply closeTree state22659 [] cert22659
  · simp
  · decide
def state22685 := stateFrom [25, 16, 6, 0] 18353216 35734048
def cert22685 : SearchTree := .node [(1, .node []), (5, .node [])]
theorem tree22685 : Closed state22685 := by
  apply closeTree state22685 [] cert22685
  · simp
  · decide
def state22700 := stateFrom [27, 16, 6, 0] 19924544 134825992
def cert22700 : SearchTree := .node [(7, .node [])]
theorem tree22700 : Closed state22700 := by
  apply closeTree state22700 [] cert22700
  · simp
  · decide
def state22741 := stateFrom [29, 16, 6, 0] 26215616 537092098
def cert22741 : SearchTree := .node [(9, .node []), (19, .node [(22, .node [(20, .node [(17, .node [])])])]), (22, .node [])]
theorem tree22741 : Closed state22741 := by
  apply closeTree state22741 [] cert22741
  · simp
  · decide
def state22742 := stateFrom [16, 6, 0] 17826880 81920
def cert22742 : SearchTree := .node [(17, .node [(5, .node []), (22, .node []), (27, .node [])]), (19, .node [(9, .node []), (29, .node [])]), (21, .hole 0), (23, .hole 1), (25, .hole 2), (27, .hole 3), (28, .node []), (29, .hole 4)]
theorem tree22742 : Closed state22742 := by
  apply closeTree state22742 [state22628, state22659, state22685, state22700, state22741] cert22742
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree22628
    · exact tree22659
    · exact tree22685
    · exact tree22700
    · exact tree22741
  · decide
def state22849 := stateFrom [29, 23, 19, 6, 0] 17966144 612894866
def cert22849 : SearchTree := .node []
theorem tree22849 : Closed state22849 := by
  apply closeTree state22849 [] cert22849
  · simp
  · decide
def state22850 := stateFrom [23, 19, 6, 0] 16916544 76023952
def cert22850 : SearchTree := .node [(2, .node []), (3, .node []), (9, .node [(29, .node [])]), (10, .node [(25, .node [])]), (21, .node []), (25, .node []), (29, .hole 0)]
theorem tree22850 : Closed state22850 := by
  apply closeTree state22850 [state22849] cert22850
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree22849
  · decide
def state22882 := stateFrom [26, 19, 6, 0] 17966144 76023952
def cert22882 : SearchTree := .node [(2, .node [(29, .node [(10, .node [(7, .node [])])])]), (9, .node []), (29, .node [])]
theorem tree22882 : Closed state22882 := by
  apply closeTree state22882 [] cert22882
  · simp
  · decide
def state22919 := stateFrom [28, 19, 6, 0] 21111104 271059460
def cert22919 : SearchTree := .node [(4, .node []), (11, .node [])]
theorem tree22919 : Closed state22919 := by
  apply closeTree state22919 [] cert22919
  · simp
  · decide
def state22954 := stateFrom [29, 19, 6, 0] 25305280 538446850
def cert22954 : SearchTree := .node [(2, .node [(26, .node [])]), (16, .node [(22, .node [])]), (22, .node []), (26, .node [])]
theorem tree22954 : Closed state22954 := by
  apply closeTree state22954 [] cert22954
  · simp
  · decide
def state22955 := stateFrom [19, 6, 0] 16916544 526336
def cert22955 : SearchTree := .node [(20, .node [(3, .node [])]), (21, .node [(4, .node []), (25, .node [])]), (22, .node []), (23, .hole 0), (26, .hole 1), (27, .node [(10, .node [])]), (28, .hole 2), (29, .hole 3)]
theorem tree22955 : Closed state22955 := by
  apply closeTree state22955 [state22850, state22882, state22919, state22954] cert22955
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree22850
    · exact tree22882
    · exact tree22919
    · exact tree22954
  · decide
def state22956 := stateFrom [21, 6, 0] 16810048 2097664
def cert22956 : SearchTree := .node []
theorem tree22956 : Closed state22956 := by
  apply closeTree state22956 [] cert22956
  · simp
  · decide
def state22957 := stateFrom [27, 6, 0] 18874944 134217736
def cert22957 : SearchTree := .node []
theorem tree22957 : Closed state22957 := by
  apply closeTree state22957 [] cert22957
  · simp
  · decide
def state22958 := stateFrom [6, 0] 16777280 0
def cert22958 : SearchTree := .node [(1, .hole 0), (2, .hole 1), (4, .hole 2), (5, .hole 3), (7, .hole 4), (8, .hole 5), (9, .hole 6), (10, .hole 7), (12, .hole 8), (13, .hole 9), (15, .node [(16, .node [(5, .node []), (25, .node [])]), (19, .node [(2, .node []), (28, .node [])]), (27, .node [])]), (16, .hole 10), (19, .hole 11), (21, .hole 12), (27, .hole 13)]
theorem tree22958 : Closed state22958 := by
  apply closeTree state22958 [state19745, state20121, state20528, state20961, state21331, state21686, state21787, state22012, state22216, state22514, state22742, state22955, state22956, state22957] cert22958
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree19745
    · exact tree20121
    · exact tree20528
    · exact tree20961
    · exact tree21331
    · exact tree21686
    · exact tree21787
    · exact tree22012
    · exact tree22216
    · exact tree22514
    · exact tree22742
    · exact tree22955
    · exact tree22956
    · exact tree22957
  · decide
def state23015 := stateFrom [3, 1, 10, 0] 11536000 939524110
def cert23015 : SearchTree := .node [(12, .node []), (22, .node []), (24, .node [])]
theorem tree23015 : Closed state23015 := by
  apply closeTree state23015 [] cert23015
  · simp
  · decide
def state23049 := stateFrom [6, 1, 10, 0] 70256144 587202658
def cert23049 : SearchTree := .node [(15, .node []), (16, .node []), (27, .node [])]
theorem tree23049 : Closed state23049 := by
  apply closeTree state23049 [] cert23049
  · simp
  · decide
def state23073 := stateFrom [7, 1, 10, 0] 137365000 562036930
def cert23073 : SearchTree := .node [(4, .node []), (16, .node []), (22, .node []), (28, .node [])]
theorem tree23073 : Closed state23073 := by
  apply closeTree state23073 [] cert23073
  · simp
  · decide
def state23087 := stateFrom [8, 1, 10, 0] 271582724 549454210
def cert23087 : SearchTree := .node [(29, .node [])]
theorem tree23087 : Closed state23087 := by
  apply closeTree state23087 [] cert23087
  · simp
  · decide
def state23111 := stateFrom [12, 1, 10, 0] 271582724 537663490
def cert23111 : SearchTree := .node [(3, .node []), (22, .node [])]
theorem tree23111 : Closed state23111 := by
  apply closeTree state23111 [] cert23111
  · simp
  · decide
def state23135 := stateFrom [13, 1, 10, 0] 137365000 537276418
def cert23135 : SearchTree := .node [(4, .node []), (16, .node []), (22, .node []), (28, .node [])]
theorem tree23135 : Closed state23135 := by
  apply closeTree state23135 [] cert23135
  · simp
  · decide
def state23152 := stateFrom [14, 1, 10, 0] 70256144 537092098
def cert23152 : SearchTree := .node [(5, .node [])]
theorem tree23152 : Closed state23152 := by
  apply closeTree state23152 [] cert23152
  · simp
  · decide
end E34C.Sorted30
