import Sorted28Compact10Bundle

namespace E34C.Sorted28
set_option maxRecDepth 10000
def state8921 := stateFrom [9, 1, 14, 0] 8445984 135791362
def cert8921 : SearchTree := .node [(22, .node []), (24, .node [])]
theorem tree8921 : Closed state8921 := by
  apply closeTree state8921 [] cert8921
  · simp
  · decide
def state8932 := stateFrom [10, 1, 14, 0] 16834576 135005698
def cert8932 : SearchTree := .node [(25, .node [])]
theorem tree8932 : Closed state8932 := by
  apply closeTree state8932 [] cert8932
  · simp
  · decide
def state8948 := stateFrom [11, 1, 14, 0] 33611784 134614018
def cert8948 : SearchTree := .node [(4, .node []), (26, .node [])]
theorem tree8948 : Closed state8948 := by
  apply closeTree state8948 [] cert8948
  · simp
  · decide
def state8960 := stateFrom [12, 1, 14, 0] 67166212 134420482
def cert8960 : SearchTree := .node []
theorem tree8960 : Closed state8960 := by
  apply closeTree state8960 [] cert8960
  · simp
  · decide
def state8976 := stateFrom [17, 1, 14, 0] 33611784 134420482
def cert8976 : SearchTree := .node [(4, .node [])]
theorem tree8976 : Closed state8976 := by
  apply closeTree state8976 [] cert8976
  · simp
  · decide
def state8988 := stateFrom [18, 1, 14, 0] 16834576 134614018
def cert8988 : SearchTree := .node [(5, .node []), (25, .node [])]
theorem tree8988 : Closed state8988 := by
  apply closeTree state8988 [] cert8988
  · simp
  · decide
def state9004 := stateFrom [19, 1, 14, 0] 8445984 135005698
def cert9004 : SearchTree := .node [(6, .node []), (24, .node [])]
theorem tree9004 : Closed state9004 := by
  apply closeTree state9004 [] cert9004
  · simp
  · decide
def state9016 := stateFrom [20, 1, 14, 0] 4251712 135791362
def cert9016 : SearchTree := .node [(7, .node [])]
theorem tree9016 : Closed state9016 := by
  apply closeTree state9016 [] cert9016
  · simp
  · decide
def state9029 := stateFrom [22, 1, 14, 0] 1106176 140509378
def cert9029 : SearchTree := .node [(9, .node [])]
theorem tree9029 : Closed state9029 := by
  apply closeTree state9029 [] cert9029
  · simp
  · decide
def state9046 := stateFrom [23, 1, 14, 0] 582144 146800738
def cert9046 : SearchTree := .node [(8, .node []), (10, .node [])]
theorem tree9046 : Closed state9046 := by
  apply closeTree state9046 [] cert9046
  · simp
  · decide
def state9057 := stateFrom [24, 1, 14, 0] 320512 159383602
def cert9057 : SearchTree := .node [(11, .node [])]
theorem tree9057 : Closed state9057 := by
  apply closeTree state9057 [] cert9057
  · simp
  · decide
def state9071 := stateFrom [25, 1, 14, 0] 190464 184549402
def cert9071 : SearchTree := .node [(12, .node []), (18, .node [])]
theorem tree9071 : Closed state9071 := by
  apply closeTree state9071 [] cert9071
  · simp
  · decide
def state9083 := stateFrom [26, 1, 14, 0] 126976 234881038
def cert9083 : SearchTree := .node []
theorem tree9083 : Closed state9083 := by
  apply closeTree state9083 [] cert9083
  · simp
  · decide
def state9129 := stateFrom [27, 1, 14, 0] 57344 201326598
def cert9129 : SearchTree := .node [(7, .node [(21, .node [])]), (12, .node []), (16, .node []), (21, .node [])]
theorem tree9129 : Closed state9129 := by
  apply closeTree state9129 [] cert9129
  · simp
  · decide
def state9130 := stateFrom [1, 14, 0] 57344 134217730
def cert9130 : SearchTree := .node [(2, .node [(17, .node [])]), (3, .node [(16, .node []), (18, .node [])]), (4, .node [(11, .node []), (19, .node [])]), (5, .hole 0), (6, .hole 1), (8, .hole 2), (9, .hole 3), (10, .hole 4), (11, .hole 5), (12, .hole 6), (17, .hole 7), (18, .hole 8), (19, .hole 9), (20, .hole 10), (22, .hole 11), (23, .hole 12), (24, .hole 13), (25, .hole 14), (26, .hole 15), (27, .hole 16)]
theorem tree9130 : Closed state9130 := by
  apply closeTree state9130 [state8887, state8897, state8908, state8921, state8932, state8948, state8960, state8976, state8988, state9004, state9016, state9029, state9046, state9057, state9071, state9083, state9129] cert9130
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree8887
    · exact tree8897
    · exact tree8908
    · exact tree8921
    · exact tree8932
    · exact tree8948
    · exact tree8960
    · exact tree8976
    · exact tree8988
    · exact tree9004
    · exact tree9016
    · exact tree9029
    · exact tree9046
    · exact tree9057
    · exact tree9071
    · exact tree9083
    · exact tree9129
  · decide
def state9175 := stateFrom [9, 2, 14, 0] 8474656 69730948
def cert9175 : SearchTree := .node [(25, .node [])]
theorem tree9175 : Closed state9175 := by
  apply closeTree state9175 [] cert9175
  · simp
  · decide
def state9186 := stateFrom [10, 2, 14, 0] 16863248 68420868
def cert9186 : SearchTree := .node [(6, .node [])]
theorem tree9186 : Closed state9186 := by
  apply closeTree state9186 [] cert9186
  · simp
  · decide
def state9196 := stateFrom [11, 2, 14, 0] 33640456 67766788
def cert9196 : SearchTree := .node [(23, .node []), (27, .node [])]
theorem tree9196 : Closed state9196 := by
  apply closeTree state9196 [] cert9196
  · simp
  · decide
def state9208 := stateFrom [13, 2, 14, 0] 134303746 67282948
def cert9208 : SearchTree := .node []
theorem tree9208 : Closed state9208 := by
  apply closeTree state9208 [] cert9208
  · simp
  · decide
def state9214 := stateFrom [20, 2, 14, 0] 4280384 68420868
def cert9214 : SearchTree := .node []
theorem tree9214 : Closed state9214 := by
  apply closeTree state9214 [] cert9214
  · simp
  · decide
def state9220 := stateFrom [24, 2, 14, 0] 349184 88080468
def cert9220 : SearchTree := .node []
theorem tree9220 : Closed state9220 := by
  apply closeTree state9220 [] cert9220
  · simp
  · decide
def state9253 := stateFrom [26, 2, 14, 0] 86016 83886100
def cert9253 : SearchTree := .node [(7, .node [(21, .node [])]), (10, .node [(18, .node [(8, .node []), (20, .node [])])]), (18, .node [])]
theorem tree9253 : Closed state9253 := by
  apply closeTree state9253 [] cert9253
  · simp
  · decide
def state9254 := stateFrom [2, 14, 0] 86016 67108868
def cert9254 : SearchTree := .node [(3, .node [(19, .node [])]), (4, .node [(20, .node [])]), (5, .node [(21, .node [])]), (6, .node [(18, .node [])]), (9, .hole 0), (10, .hole 1), (11, .hole 2), (13, .hole 3), (20, .hole 4), (24, .hole 5), (26, .hole 6)]
theorem tree9254 : Closed state9254 := by
  apply closeTree state9254 [state9175, state9186, state9196, state9208, state9214, state9220, state9253] cert9254
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree9175
    · exact tree9186
    · exact tree9196
    · exact tree9208
    · exact tree9214
    · exact tree9220
    · exact tree9253
  · decide
def state9313 := stateFrom [13, 4, 14, 0] 134497282 17342992
def cert9313 : SearchTree := .node [(3, .node [])]
theorem tree9313 : Closed state9313 := by
  apply closeTree state9313 [] cert9313
  · simp
  · decide
def state9323 := stateFrom [16, 4, 14, 0] 67388420 16846864
def cert9323 : SearchTree := .node [(6, .node [])]
theorem tree9323 : Closed state9323 := by
  apply closeTree state9323 [] cert9323
  · simp
  · decide
def state9330 := stateFrom [20, 4, 14, 0] 4473920 17895696
def cert9330 : SearchTree := .node [(26, .node [])]
theorem tree9330 : Closed state9330 := by
  apply closeTree state9330 [] cert9330
  · simp
  · decide
def state9357 := stateFrom [24, 4, 14, 0] 279552 17826064
def cert9357 : SearchTree := .node [(6, .node [(22, .node [])]), (7, .node [(21, .node [])]), (22, .node [])]
theorem tree9357 : Closed state9357 := by
  apply closeTree state9357 [] cert9357
  · simp
  · decide
def state9363 := stateFrom [26, 4, 14, 0] 349184 88080468
def cert9363 : SearchTree := .node []
theorem tree9363 : Closed state9363 := by
  apply closeTree state9363 [] cert9363
  · simp
  · decide
def state9364 := stateFrom [4, 14, 0] 279552 16777232
def cert9364 : SearchTree := .node [(5, .node []), (6, .node []), (8, .node [(26, .node [])]), (11, .node [(1, .node [])]), (12, .node [(22, .node [])]), (13, .hole 0), (16, .hole 1), (20, .hole 2), (24, .hole 3), (26, .hole 4)]
theorem tree9364 : Closed state9364 := by
  apply closeTree state9364 [state9313, state9323, state9330, state9357, state9363] cert9364
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree9313
    · exact tree9323
    · exact tree9330
    · exact tree9357
    · exact tree9363
  · decide
def state9365 := stateFrom [14, 0] 16384 0
def cert9365 : SearchTree := .node [(1, .hole 0), (2, .hole 1), (4, .hole 2)]
theorem tree9365 : Closed state9365 := by
  apply closeTree state9365 [state9130, state9254, state9364] cert9365
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree9130
    · exact tree9254
    · exact tree9364
  · decide
def state9366 := stateFrom [0] 0 0
def cert9366 : SearchTree := .node [(1, .hole 0), (2, .hole 1), (4, .hole 2), (7, .hole 3), (14, .hole 4)]
theorem tree9366 : Closed state9366 := by
  apply closeTree state9366 [state3820, state5784, state7836, state8822, state9365] cert9366
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree3820
    · exact tree5784
    · exact tree7836
    · exact tree8822
    · exact tree9365
  · decide
end E34C.Sorted28
