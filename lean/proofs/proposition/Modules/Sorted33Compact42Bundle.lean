import Sorted33Compact40Bundle

namespace E34C.Sorted33
set_option maxRecDepth 10000
def state25938 := stateFrom [19, 3, 11, 0] 37751040 1074479112
def cert25938 : SearchTree := .node [(4, .node []), (13, .node []), (14, .node []), (24, .node []), (27, .node []), (28, .node []), (29, .node []), (30, .node [])]
theorem tree25938 : Closed state25938 := by
  apply closeTree state25938 [] cert25938
  · simp
  · decide
def state25963 := stateFrom [20, 3, 11, 0] 54528768 1074995208
def cert25963 : SearchTree := .node [(12, .node []), (14, .node []), (28, .node []), (29, .node []), (31, .node [])]
theorem tree25963 : Closed state25963 := by
  apply closeTree state25963 [] cert25963
  · simp
  · decide
def state25991 := stateFrom [21, 3, 11, 0] 46140672 1076137992
def cert25991 : SearchTree := .node [(13, .node []), (14, .node []), (26, .node []), (29, .node []), (31, .node []), (32, .node [])]
theorem tree25991 : Closed state25991 := by
  apply closeTree state25991 [] cert25991
  · simp
  · decide
def state26035 := stateFrom [24, 23, 3, 11, 0] 4334819586 1099965960
def cert26035 : SearchTree := .node []
theorem tree26035 : Closed state26035 := by
  apply closeTree state26035 [] cert26035
  · simp
  · decide
def state26040 := stateFrom [23, 3, 11, 0] 39852288 1083188232
def cert26040 : SearchTree := .node [(1, .node []), (2, .node [(24, .node [(21, .node [(9, .node []), (20, .node [])])])]), (14, .node []), (15, .node []), (24, .hole 0)]
theorem tree26040 : Closed state26040 := by
  apply closeTree state26040 [state26035] cert26040
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree26035
  · decide
def state26071 := stateFrom [24, 3, 11, 0] 38807808 1092620808
def cert26071 : SearchTree := .node [(2, .node []), (14, .node []), (16, .node []), (23, .node []), (28, .node []), (32, .node [])]
theorem tree26071 : Closed state26071 := by
  apply closeTree state26071 [] cert26071
  · simp
  · decide
def state26100 := stateFrom [26, 3, 11, 0] 38045952 1149240456
def cert26100 : SearchTree := .node [(4, .node []), (14, .node []), (21, .node []), (31, .node [])]
theorem tree26100 : Closed state26100 := by
  apply closeTree state26100 [] cert26100
  · simp
  · decide
def state26133 := stateFrom [27, 3, 11, 0] 37947648 1224737352
def cert26133 : SearchTree := .node [(2, .node []), (5, .node []), (10, .node []), (14, .node [])]
theorem tree26133 : Closed state26133 := by
  apply closeTree state26133 [] cert26133
  · simp
  · decide
def state26167 := stateFrom [29, 3, 11, 0] 38045952 1677721752
def cert26167 : SearchTree := .node [(4, .node []), (14, .node []), (21, .node [])]
theorem tree26167 : Closed state26167 := by
  apply closeTree state26167 [] cert26167
  · simp
  · decide
def state26205 := stateFrom [30, 3, 11, 0] 38291712 1207959624
def cert26205 : SearchTree := .node [(5, .node []), (16, .node []), (17, .node []), (28, .node [])]
theorem tree26205 : Closed state26205 := by
  apply closeTree state26205 [] cert26205
  · simp
  · decide
def state26224 := stateFrom [31, 3, 11, 0] 38807808 3489660972
def cert26224 : SearchTree := .node [(14, .node []), (17, .node []), (23, .node [])]
theorem tree26224 : Closed state26224 := by
  apply closeTree state26224 [] cert26224
  · simp
  · decide
def state26247 := stateFrom [32, 3, 11, 0] 39852288 5905580058
def cert26247 : SearchTree := .node [(14, .node []), (15, .node []), (20, .node []), (24, .node [])]
theorem tree26247 : Closed state26247 := by
  apply closeTree state26247 [] cert26247
  · simp
  · decide
def state26248 := stateFrom [3, 11, 0] 37751040 1073741832
def cert26248 : SearchTree := .node [(4, .node [(14, .node []), (15, .node []), (29, .node [])]), (5, .hole 0), (6, .hole 1), (9, .hole 2), (10, .node [(2, .node []), (14, .node []), (21, .node [])]), (12, .hole 3), (13, .hole 4), (15, .hole 5), (16, .hole 6), (17, .hole 7), (18, .hole 8), (19, .hole 9), (20, .hole 10), (21, .hole 11), (23, .hole 12), (24, .hole 13), (26, .hole 14), (27, .hole 15), (29, .hole 16), (30, .hole 17), (31, .hole 18), (32, .hole 19)]
theorem tree26248 : Closed state26248 := by
  apply closeTree state26248 [state25512, state25590, state25638, state25716, state25752, state25774, state25795, state25822, state25893, state25938, state25963, state25991, state26040, state26071, state26100, state26133, state26167, state26205, state26224, state26247] cert26248
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree25512
    · exact tree25590
    · exact tree25638
    · exact tree25716
    · exact tree25752
    · exact tree25774
    · exact tree25795
    · exact tree25822
    · exact tree25893
    · exact tree25938
    · exact tree25963
    · exact tree25991
    · exact tree26040
    · exact tree26071
    · exact tree26100
    · exact tree26133
    · exact tree26167
    · exact tree26205
    · exact tree26224
    · exact tree26247
  · decide
def state26249 := stateFrom [11, 0] 4196352 0
def cert26249 : SearchTree := .node [(1, .hole 0), (2, .hole 1), (3, .hole 2)]
theorem tree26249 : Closed state26249 := by
  apply closeTree state26249 [state24594, state25448, state26248] cert26249
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree24594
    · exact tree25448
    · exact tree26248
  · decide
def state26250 := stateFrom [0] 0 0
def cert26250 : SearchTree := .node [(1, .hole 0), (3, .hole 1), (11, .hole 2)]
theorem tree26250 : Closed state26250 := by
  apply closeTree state26250 [state14998, state23787, state26249] cert26250
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree14998
    · exact tree23787
    · exact tree26249
  · decide
end E34C.Sorted33
