import Sorted16x2Compact32Bundle

namespace E34C.Sorted16x2
set_option maxRecDepth 10000
def state21147 := stateFrom [15, 2, 16, 0] 2147827720 1076404228
def cert21147 : SearchTree := .node [(1, .node []), (5, .node []), (12, .node []), (20, .node []), (29, .node [])]
theorem tree21147 : Closed state21147 := by
  apply closeTree state21147 [] cert21147
  · simp
  · decide
def state21165 := stateFrom [22, 2, 16, 0] 67452992 1078989828
def cert21165 : SearchTree := .node [(8, .node []), (13, .node []), (28, .node [])]
theorem tree21165 : Closed state21165 := by
  apply closeTree state21165 [] cert21165
  · simp
  · decide
def state21176 := stateFrom [26, 2, 16, 0] 4539392 1157628228
def cert21176 : SearchTree := .node [(12, .node [])]
theorem tree21176 : Closed state21176 := by
  apply closeTree state21176 [] cert21176
  · simp
  · decide
def state21188 := stateFrom [28, 2, 16, 0] 1396736 1409286228
def cert21188 : SearchTree := .node [(10, .node []), (13, .node [])]
theorem tree21188 : Closed state21188 := by
  apply closeTree state21188 [] cert21188
  · simp
  · decide
def state21285 := stateFrom [9, 30, 2, 16, 0] 142952576 1375732244
def cert21285 : SearchTree := .node [(25, .node [])]
theorem tree21285 : Closed state21285 := by
  apply closeTree state21285 [] cert21285
  · simp
  · decide
def state21304 := stateFrom [10, 30, 2, 16, 0] 18174208 1413481556
def cert21304 : SearchTree := .node [(22, .node [])]
theorem tree21304 : Closed state21304 := by
  apply closeTree state21304 [] cert21304
  · simp
  · decide
def state21326 := stateFrom [12, 30, 2, 16, 0] 4539392 1343229972
def cert21326 : SearchTree := .node [(20, .node [])]
theorem tree21326 : Closed state21326 := by
  apply closeTree state21326 [] cert21326
  · simp
  · decide
def state21332 := stateFrom [13, 30, 2, 16, 0] 9291776 1881153588
def cert21332 : SearchTree := .node []
theorem tree21332 : Closed state21332 := by
  apply closeTree state21332 [] cert21332
  · simp
  · decide
def state21340 := stateFrom [15, 30, 2, 16, 0] 2580480 3490218012
def cert21340 : SearchTree := .node []
theorem tree21340 : Closed state21340 := by
  apply closeTree state21340 [] cert21340
  · simp
  · decide
def state21341 := stateFrom [20, 30, 2, 16, 0] 4539392 1343229972
def cert21341 : SearchTree := .node []
theorem tree21341 : Closed state21341 := by
  apply closeTree state21341 [] cert21341
  · simp
  · decide
def state21342 := stateFrom [22, 30, 2, 16, 0] 18174208 1413481556
def cert21342 : SearchTree := .node []
theorem tree21342 : Closed state21342 := by
  apply closeTree state21342 [] cert21342
  · simp
  · decide
def state21343 := stateFrom [24, 30, 2, 16, 0] 71648320 1358954772
def cert21343 : SearchTree := .node []
theorem tree21343 : Closed state21343 := by
  apply closeTree state21343 [] cert21343
  · simp
  · decide
def state21344 := stateFrom [30, 2, 16, 0] 344064 1342177300
def cert21344 : SearchTree := .node [(1, .node [(17, .node [])]), (3, .node []), (5, .node []), (7, .node []), (8, .node [(24, .node [])]), (9, .hole 0), (10, .hole 1), (11, .node []), (12, .hole 2), (13, .hole 3), (15, .hole 4), (20, .hole 5), (22, .hole 6), (24, .hole 7)]
theorem tree21344 : Closed state21344 := by
  apply closeTree state21344 [state21285, state21304, state21326, state21332, state21340, state21341, state21342, state21343] cert21344
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree21285
    · exact tree21304
    · exact tree21326
    · exact tree21332
    · exact tree21340
    · exact tree21341
    · exact tree21342
    · exact tree21343
  · decide
def state21345 := stateFrom [2, 16, 0] 344064 1073741828
def cert21345 : SearchTree := .node [(3, .hole 0), (4, .node [(1, .node []), (5, .node []), (13, .node []), (22, .node []), (24, .node [])]), (5, .hole 1), (6, .hole 2), (7, .hole 3), (10, .node [(28, .node [])]), (11, .hole 4), (12, .hole 5), (13, .hole 6), (15, .hole 7), (22, .hole 8), (26, .hole 9), (28, .hole 10), (30, .hole 11)]
theorem tree21345 : Closed state21345 := by
  apply closeTree state21345 [state20928, state20988, state21005, state21041, state21069, state21080, state21108, state21147, state21165, state21176, state21188, state21344] cert21345
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree20928
    · exact tree20988
    · exact tree21005
    · exact tree21041
    · exact tree21069
    · exact tree21080
    · exact tree21108
    · exact tree21147
    · exact tree21165
    · exact tree21176
    · exact tree21188
    · exact tree21344
  · decide
def state21387 := stateFrom [6, 4, 16, 0] 5313536 1409286228
def cert21387 : SearchTree := .node [(14, .node []), (24, .node [])]
theorem tree21387 : Closed state21387 := by
  apply closeTree state21387 [] cert21387
  · simp
  · decide
def state21410 := stateFrom [14, 4, 16, 0] 1074860036 272909328
def cert21410 : SearchTree := .node [(5, .node []), (6, .node [])]
theorem tree21410 : Closed state21410 := by
  apply closeTree state21410 [] cert21410
  · simp
  · decide
def state21451 := stateFrom [28, 4, 16, 0] 1118208 285212944
def cert21451 : SearchTree := .node [(1, .node [(17, .node [])]), (5, .node [(21, .node [])]), (9, .node [(25, .node [])]), (13, .node [(29, .node [])])]
theorem tree21451 : Closed state21451 := by
  apply closeTree state21451 [] cert21451
  · simp
  · decide
def state21452 := stateFrom [4, 16, 0] 1118208 268435472
def cert21452 : SearchTree := .node [(5, .node [(17, .node [(24, .node []), (25, .node [])]), (24, .node []), (25, .node [])]), (6, .hole 0), (13, .node [(1, .node [])]), (14, .hole 1), (28, .hole 2)]
theorem tree21452 : Closed state21452 := by
  apply closeTree state21452 [state21387, state21410, state21451] cert21452
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree21387
    · exact tree21410
    · exact tree21451
  · decide
def state21553 := stateFrom [29, 5, 16, 0] 2170880 553648416
def cert21553 : SearchTree := .node [(1, .node [(17, .node [])]), (4, .node [(20, .node [])]), (9, .node [(25, .node [])]), (12, .node [(28, .node [])])]
theorem tree21553 : Closed state21553 := by
  apply closeTree state21553 [] cert21553
  · simp
  · decide
def state21554 := stateFrom [5, 16, 0] 2170880 536870944
def cert21554 : SearchTree := .node [(6, .node [(15, .node []), (19, .node []), (24, .node []), (27, .node []), (28, .node [])]), (12, .node [(1, .node [])]), (29, .hole 0)]
theorem tree21554 : Closed state21554 := by
  apply closeTree state21554 [state21553] cert21554
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree21553
  · decide
def state21555 := stateFrom [16, 0] 65536 0
def cert21555 : SearchTree := .node [(1, .hole 0), (2, .hole 1), (4, .hole 2), (5, .hole 3)]
theorem tree21555 : Closed state21555 := by
  apply closeTree state21555 [state20820, state21345, state21452, state21554] cert21555
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree20820
    · exact tree21345
    · exact tree21452
    · exact tree21554
  · decide
def state21556 := stateFrom [0] 0 0
def cert21556 : SearchTree := .node [(1, .hole 0), (2, .hole 1), (4, .hole 2), (5, .hole 3), (8, .hole 4), (9, .hole 5), (16, .hole 6)]
theorem tree21556 : Closed state21556 := by
  apply closeTree state21556 [state2193, state11959, state14673, state17696, state19167, state20678, state21555] cert21556
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2193
    · exact tree11959
    · exact tree14673
    · exact tree17696
    · exact tree19167
    · exact tree20678
    · exact tree21555
  · decide
end E34C.Sorted16x2
