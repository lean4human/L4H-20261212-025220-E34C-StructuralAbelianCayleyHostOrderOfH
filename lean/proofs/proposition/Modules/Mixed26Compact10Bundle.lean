import Mixed26Compact8Bundle

namespace E34C.Mixed26
set_option maxRecDepth 10000
def state5046 := stateFrom [25, 2, 0] 25165836 33554434
def cert5046 : SearchTree := .node [(4, .node [(1, .node [])]), (5, .node [(1, .node [])]), (6, .node []), (7, .node []), (8, .node []), (10, .node []), (12, .hole 0), (13, .hole 1), (15, .hole 2), (16, .hole 3), (19, .hole 4), (20, .hole 5), (21, .hole 6)]
theorem tree5046 : Closed state5046 := by
  apply closeTree state5046 [state5004, state5010, state5018, state5024, state5033, state5039, state5045] cert5046
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree5004
    · exact tree5010
    · exact tree5018
    · exact tree5024
    · exact tree5033
    · exact tree5039
    · exact tree5045
  · decide
def state5047 := stateFrom [2, 0] 16777220 0
def cert5047 : SearchTree := .node [(3, .hole 0), (4, .hole 1), (5, .hole 2), (6, .hole 3), (7, .hole 4), (8, .hole 5), (9, .hole 6), (10, .hole 7), (11, .hole 8), (12, .hole 9), (13, .hole 10), (15, .hole 11), (16, .hole 12), (17, .hole 13), (18, .hole 14), (19, .hole 15), (20, .hole 16), (21, .hole 17), (22, .hole 18), (23, .hole 19), (25, .hole 20)]
theorem tree5047 : Closed state5047 := by
  apply closeTree state5047 [state2865, state3132, state3224, state3366, state3469, state3548, state3668, state3759, state3857, state3939, state4056, state4168, state4288, state4375, state4453, state4572, state4656, state4766, state4848, state4940, state5046] cert5047
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2865
    · exact tree3132
    · exact tree3224
    · exact tree3366
    · exact tree3469
    · exact tree3548
    · exact tree3668
    · exact tree3759
    · exact tree3857
    · exact tree3939
    · exact tree4056
    · exact tree4168
    · exact tree4288
    · exact tree4375
    · exact tree4453
    · exact tree4572
    · exact tree4656
    · exact tree4766
    · exact tree4848
    · exact tree4940
    · exact tree5046
  · decide
def state5066 := stateFrom [5, 1, 13, 0] 291072 39845938
def cert5066 : SearchTree := .node [(19, .node [])]
theorem tree5066 : Closed state5066 := by
  apply closeTree state5066 [] cert5066
  · simp
  · decide
def state5074 := stateFrom [8, 1, 13, 0] 2125856 34341250
def cert5074 : SearchTree := .node [(22, .node [])]
theorem tree5074 : Closed state5074 := by
  apply closeTree state5074 [] cert5074
  · simp
  · decide
def state5079 := stateFrom [9, 1, 13, 0] 4222992 33948418
def cert5079 : SearchTree := .node [(5, .node []), (23, .node [])]
theorem tree5079 : Closed state5079 := by
  apply closeTree state5079 [] cert5079
  · simp
  · decide
def state5085 := stateFrom [10, 1, 13, 0] 8417288 33752578
def cert5085 : SearchTree := .node [(24, .node [])]
theorem tree5085 : Closed state5085 := by
  apply closeTree state5085 [] cert5085
  · simp
  · decide
def state5091 := stateFrom [11, 1, 13, 0] 16805892 33655810
def cert5091 : SearchTree := .node []
theorem tree5091 : Closed state5091 := by
  apply closeTree state5091 [] cert5091
  · simp
  · decide
def state5095 := stateFrom [16, 1, 13, 0] 8417288 33655810
def cert5095 : SearchTree := .node [(4, .node [])]
theorem tree5095 : Closed state5095 := by
  apply closeTree state5095 [] cert5095
  · simp
  · decide
def state5101 := stateFrom [17, 1, 13, 0] 4222992 33752578
def cert5101 : SearchTree := .node [(5, .node [])]
theorem tree5101 : Closed state5101 := by
  apply closeTree state5101 [] cert5101
  · simp
  · decide
def state5106 := stateFrom [18, 1, 13, 0] 2125856 33948418
def cert5106 : SearchTree := .node [(6, .node [])]
theorem tree5106 : Closed state5106 := by
  apply closeTree state5106 [] cert5106
  · simp
  · decide
def state5112 := stateFrom [19, 1, 13, 0] 1077312 34341250
def cert5112 : SearchTree := .node []
theorem tree5112 : Closed state5112 := by
  apply closeTree state5112 [] cert5112
  · simp
  · decide
def state5118 := stateFrom [21, 1, 13, 0] 291072 36700258
def cert5118 : SearchTree := .node [(9, .node [])]
theorem tree5118 : Closed state5118 := by
  apply closeTree state5118 [] cert5118
  · simp
  · decide
def state5122 := stateFrom [22, 1, 13, 0] 160256 39845938
def cert5122 : SearchTree := .node [(10, .node [])]
theorem tree5122 : Closed state5122 := by
  apply closeTree state5122 [] cert5122
  · simp
  · decide
def state5128 := stateFrom [23, 1, 13, 0] 95232 46137370
def cert5128 : SearchTree := .node [(11, .node [])]
theorem tree5128 : Closed state5128 := by
  apply closeTree state5128 [] cert5128
  · simp
  · decide
def state5132 := stateFrom [24, 1, 13, 0] 63488 58720270
def cert5132 : SearchTree := .node []
theorem tree5132 : Closed state5132 := by
  apply closeTree state5132 [] cert5132
  · simp
  · decide
def state5147 := stateFrom [25, 1, 13, 0] 28672 50331654
def cert5147 : SearchTree := .node [(11, .node []), (15, .node [])]
theorem tree5147 : Closed state5147 := by
  apply closeTree state5147 [] cert5147
  · simp
  · decide
def state5148 := stateFrom [1, 13, 0] 28672 33554434
def cert5148 : SearchTree := .node [(2, .node [(16, .node [])]), (3, .node [(15, .node []), (17, .node [])]), (4, .node [(18, .node [])]), (5, .hole 0), (6, .node []), (8, .hole 1), (9, .hole 2), (10, .hole 3), (11, .hole 4), (16, .hole 5), (17, .hole 6), (18, .hole 7), (19, .hole 8), (21, .hole 9), (22, .hole 10), (23, .hole 11), (24, .hole 12), (25, .hole 13)]
theorem tree5148 : Closed state5148 := by
  apply closeTree state5148 [state5066, state5074, state5079, state5085, state5091, state5095, state5101, state5106, state5112, state5118, state5122, state5128, state5132, state5147] cert5148
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree5066
    · exact tree5074
    · exact tree5079
    · exact tree5085
    · exact tree5091
    · exact tree5095
    · exact tree5101
    · exact tree5106
    · exact tree5112
    · exact tree5118
    · exact tree5122
    · exact tree5128
    · exact tree5132
    · exact tree5147
  · decide
def state5170 := stateFrom [6, 2, 13, 0] 567424 22020180
def cert5170 : SearchTree := .node [(17, .node []), (21, .node [])]
theorem tree5170 : Closed state5170 := by
  apply closeTree state5170 [] cert5170
  · simp
  · decide
def state5175 := stateFrom [7, 2, 13, 0] 1091648 19398820
def cert5175 : SearchTree := .node [(22, .node [])]
theorem tree5175 : Closed state5175 := by
  apply closeTree state5175 [] cert5175
  · simp
  · decide
def state5180 := stateFrom [8, 2, 13, 0] 2140192 18088260
def cert5180 : SearchTree := .node [(23, .node [])]
theorem tree5180 : Closed state5180 := by
  apply closeTree state5180 [] cert5180
  · simp
  · decide
def state5184 := stateFrom [9, 2, 13, 0] 4237328 17433220
def cert5184 : SearchTree := .node []
theorem tree5184 : Closed state5184 := by
  apply closeTree state5184 [] cert5184
  · simp
  · decide
def state5191 := stateFrom [10, 2, 13, 0] 8431624 17106180
def cert5191 : SearchTree := .node [(25, .node [])]
theorem tree5191 : Closed state5191 := by
  apply closeTree state5191 [] cert5191
  · simp
  · decide
def state5197 := stateFrom [12, 2, 13, 0] 33597442 16864260
def cert5197 : SearchTree := .node []
theorem tree5197 : Closed state5197 := by
  apply closeTree state5197 [] cert5197
  · simp
  · decide
def state5202 := stateFrom [14, 2, 13, 0] 33597442 16797700
def cert5202 : SearchTree := .node [(3, .node [])]
theorem tree5202 : Closed state5202 := by
  apply closeTree state5202 [] cert5202
  · simp
  · decide
def state5209 := stateFrom [16, 2, 13, 0] 8431624 16864260
def cert5209 : SearchTree := .node [(5, .node [])]
theorem tree5209 : Closed state5209 := by
  apply closeTree state5209 [] cert5209
  · simp
  · decide
def state5214 := stateFrom [18, 2, 13, 0] 2140192 17106180
def cert5214 : SearchTree := .node [(7, .node []), (23, .node [])]
theorem tree5214 : Closed state5214 := by
  apply closeTree state5214 [] cert5214
  · simp
  · decide
def state5218 := stateFrom [19, 2, 13, 0] 1091648 17433220
def cert5218 : SearchTree := .node [(8, .node [])]
theorem tree5218 : Closed state5218 := by
  apply closeTree state5218 [] cert5218
  · simp
  · decide
def state5223 := stateFrom [20, 2, 13, 0] 567424 18088260
def cert5223 : SearchTree := .node [(9, .node [])]
theorem tree5223 : Closed state5223 := by
  apply closeTree state5223 [] cert5223
  · simp
  · decide
def state5229 := stateFrom [21, 2, 13, 0] 305408 19398820
def cert5229 : SearchTree := .node [(10, .node [])]
theorem tree5229 : Closed state5229 := by
  apply closeTree state5229 [] cert5229
  · simp
  · decide
def state5235 := stateFrom [22, 2, 13, 0] 174592 22020180
def cert5235 : SearchTree := .node []
theorem tree5235 : Closed state5235 := by
  apply closeTree state5235 [] cert5235
  · simp
  · decide
def state5239 := stateFrom [23, 2, 13, 0] 109568 27263020
def cert5239 : SearchTree := .node [(12, .node [])]
theorem tree5239 : Closed state5239 := by
  apply closeTree state5239 [] cert5239
  · simp
  · decide
def state5254 := stateFrom [24, 2, 13, 0] 43008 20971540
def cert5254 : SearchTree := .node [(9, .node []), (17, .node [])]
theorem tree5254 : Closed state5254 := by
  apply closeTree state5254 [] cert5254
  · simp
  · decide
def state5258 := stateFrom [25, 2, 13, 0] 63488 58720270
def cert5258 : SearchTree := .node []
theorem tree5258 : Closed state5258 := by
  apply closeTree state5258 [] cert5258
  · simp
  · decide
def state5259 := stateFrom [2, 13, 0] 43008 16777220
def cert5259 : SearchTree := .node [(1, .node [(16, .node [])]), (3, .node [(18, .node [])]), (4, .node [(19, .node [])]), (5, .node [(20, .node [])]), (6, .hole 0), (7, .hole 1), (8, .hole 2), (9, .hole 3), (10, .hole 4), (12, .hole 5), (14, .hole 6), (16, .hole 7), (18, .hole 8), (19, .hole 9), (20, .hole 10), (21, .hole 11), (22, .hole 12), (23, .hole 13), (24, .hole 14), (25, .hole 15)]
theorem tree5259 : Closed state5259 := by
  apply closeTree state5259 [state5170, state5175, state5180, state5184, state5191, state5197, state5202, state5209, state5214, state5218, state5223, state5229, state5235, state5239, state5254, state5258] cert5259
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree5170
    · exact tree5175
    · exact tree5180
    · exact tree5184
    · exact tree5191
    · exact tree5197
    · exact tree5202
    · exact tree5209
    · exact tree5214
    · exact tree5218
    · exact tree5223
    · exact tree5229
    · exact tree5235
    · exact tree5239
    · exact tree5254
    · exact tree5258
  · decide
def state5260 := stateFrom [13, 0] 8192 0
def cert5260 : SearchTree := .node [(1, .hole 0), (2, .hole 1)]
theorem tree5260 : Closed state5260 := by
  apply closeTree state5260 [state5148, state5259] cert5260
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree5148
    · exact tree5259
  · decide
def state5261 := stateFrom [0] 0 0
def cert5261 : SearchTree := .node [(1, .hole 0), (2, .hole 1), (13, .hole 2)]
theorem tree5261 : Closed state5261 := by
  apply closeTree state5261 [state2689, state5047, state5260] cert5261
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree2689
    · exact tree5047
    · exact tree5260
  · decide
end E34C.Mixed26
