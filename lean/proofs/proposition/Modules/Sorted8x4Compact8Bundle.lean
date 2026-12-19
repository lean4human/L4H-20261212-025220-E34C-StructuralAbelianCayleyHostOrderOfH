import Sorted8x4Compact6Bundle

namespace E34C.Sorted8x4
set_option maxRecDepth 10000
def state5003 := stateFrom [30, 6, 4, 0] 335545364 1090519360
def cert5003 : SearchTree := .node [(12, .node [(16, .node [])]), (16, .node [(20, .node [])]), (18, .node []), (20, .node [])]
theorem tree5003 : Closed state5003 := by
  apply closeTree state5003 [] cert5003
  · simp
  · decide
def state5004 := stateFrom [6, 4, 0] 268435476 1073741888
def cert5004 : SearchTree := .node [(8, .hole 0), (9, .hole 1), (12, .hole 2), (13, .hole 3), (14, .node [(12, .node []), (18, .node []), (20, .node [])]), (16, .node [(18, .node [])]), (18, .hole 4), (20, .hole 5), (22, .hole 6), (24, .hole 7), (26, .hole 8), (30, .hole 9)]
theorem tree5004 : Closed state5004 := by
  apply closeTree state5004 [state4606, state4704, state4787, state4838, state4857, state4868, state4929, state4946, state4961, state5003] cert5004
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree4606
    · exact tree4704
    · exact tree4787
    · exact tree4838
    · exact tree4857
    · exact tree4868
    · exact tree4929
    · exact tree4946
    · exact tree4961
    · exact tree5003
  · decide
def state5035 := stateFrom [9, 10, 8, 4, 0] 1342177370 2365589284
def cert5035 : SearchTree := .node [(12, .node [(3, .node [(31, .node [])]), (28, .node [(31, .node [])]), (29, .node []), (30, .node [(31, .node [])])])]
theorem tree5035 : Closed state5035 := by
  apply closeTree state5035 [] cert5035
  · simp
  · decide
def state5065 := stateFrom [10, 8, 4, 0] 1342177360 83887364
def cert5065 : SearchTree := .node [(9, .hole 0), (12, .node [(13, .node [])]), (13, .node [(14, .node [])]), (14, .node [(26, .node [])]), (24, .node []), (26, .node [])]
theorem tree5065 : Closed state5065 := by
  apply closeTree state5065 [state5035] cert5065
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5035
  · decide
def state5107 := stateFrom [16, 8, 4, 0] 269488144 16843008
def cert5107 : SearchTree := .node [(1, .node []), (2, .node []), (5, .node []), (14, .node [])]
theorem tree5107 : Closed state5107 := by
  apply closeTree state5107 [] cert5107
  · simp
  · decide
def state5157 := stateFrom [20, 8, 4, 0] 268501008 17830144
def cert5157 : SearchTree := .node [(1, .node []), (2, .node [(24, .node [])]), (5, .node []), (10, .node [(24, .node [])]), (24, .node [])]
theorem tree5157 : Closed state5157 := by
  apply closeTree state5157 [] cert5157
  · simp
  · decide
def state5178 := stateFrom [24, 8, 4, 0] 269488144 16843008
def cert5178 : SearchTree := .node [(1, .node []), (2, .node []), (5, .node []), (10, .node [])]
theorem tree5178 : Closed state5178 := by
  apply closeTree state5178 [] cert5178
  · simp
  · decide
def state5179 := stateFrom [8, 4, 0] 268435472 16777472
def cert5179 : SearchTree := .node [(10, .hole 0), (14, .node [(2, .node [(18, .node [])]), (12, .node []), (13, .node []), (18, .node [])]), (16, .hole 1), (20, .hole 2), (24, .hole 3)]
theorem tree5179 : Closed state5179 := by
  apply closeTree state5179 [state5065, state5107, state5157, state5178] cert5179
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree5065
    · exact tree5107
    · exact tree5157
    · exact tree5178
  · decide
def state5238 := stateFrom [16, 10, 4, 0] 1343230032 67175424
def cert5238 : SearchTree := .node [(14, .node [(18, .node []), (22, .node [])]), (18, .node [(22, .node [])]), (22, .node [])]
theorem tree5238 : Closed state5238 := by
  apply closeTree state5238 [] cert5238
  · simp
  · decide
def state5265 := stateFrom [20, 10, 4, 0] 1342242896 72373248
def cert5265 : SearchTree := .node [(18, .node [(26, .node [])]), (24, .node [(26, .node [])]), (26, .node [])]
theorem tree5265 : Closed state5265 := by
  apply closeTree state5265 [] cert5265
  · simp
  · decide
def state5280 := stateFrom [22, 10, 4, 0] 1342439504 72373248
def cert5280 : SearchTree := .node [(14, .node []), (24, .node [(26, .node [])]), (26, .node [])]
theorem tree5280 : Closed state5280 := by
  apply closeTree state5280 [] cert5280
  · simp
  · decide
def state5301 := stateFrom [24, 10, 4, 0] 1343230032 84149504
def cert5301 : SearchTree := .node [(1, .node []), (22, .node [(26, .node [])]), (26, .node [])]
theorem tree5301 : Closed state5301 := by
  apply closeTree state5301 [] cert5301
  · simp
  · decide
def state5316 := stateFrom [26, 10, 4, 0] 1346388048 67175424
def cert5316 : SearchTree := .node [(12, .node []), (20, .node [(24, .node [])]), (24, .node [])]
theorem tree5316 : Closed state5316 := by
  apply closeTree state5316 [] cert5316
  · simp
  · decide
def state5317 := stateFrom [10, 4, 0] 1342177360 67109888
def cert5317 : SearchTree := .node [(13, .node [(11, .node []), (19, .node [])]), (16, .hole 0), (18, .node [(12, .node []), (20, .node [])]), (20, .hole 1), (22, .hole 2), (24, .hole 3), (26, .hole 4)]
theorem tree5317 : Closed state5317 := by
  apply closeTree state5317 [state5238, state5265, state5280, state5301, state5316] cert5317
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree5238
    · exact tree5265
    · exact tree5280
    · exact tree5301
    · exact tree5316
  · decide
def state5448 := stateFrom [18, 14, 12, 4, 0] 1426064720 5525508
def cert5448 : SearchTree := .node [(20, .node []), (22, .node [])]
theorem tree5448 : Closed state5448 := by
  apply closeTree state5448 [] cert5448
  · simp
  · decide
def state5449 := stateFrom [20, 14, 12, 4, 0] 352322832 5328900
def cert5449 : SearchTree := .node []
theorem tree5449 : Closed state5449 := by
  apply closeTree state5449 [] cert5449
  · simp
  · decide
def state5450 := stateFrom [22, 14, 12, 4, 0] 352322832 5525508
def cert5450 : SearchTree := .node []
theorem tree5450 : Closed state5450 := by
  apply closeTree state5450 [] cert5450
  · simp
  · decide
def state5451 := stateFrom [14, 12, 4, 0] 352322832 5263364
def cert5451 : SearchTree := .node [(6, .node [(20, .node [(26, .node [])]), (22, .node [(24, .node [])])]), (16, .node [(20, .node []), (22, .node [])]), (18, .hole 0), (20, .hole 1), (22, .hole 2)]
theorem tree5451 : Closed state5451 := by
  apply closeTree state5451 [state5448, state5449, state5450] cert5451
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree5448
    · exact tree5449
    · exact tree5450
  · decide
def state5452 := stateFrom [12, 4, 0] 285212944 1052672
def cert5452 : SearchTree := .node [(14, .hole 0)]
theorem tree5452 : Closed state5452 := by
  apply closeTree state5452 [state5451] cert5452
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5451
  · decide
def state5502 := stateFrom [22, 14, 4, 0] 335807504 20988160
def cert5502 : SearchTree := .node [(2, .node []), (12, .node [(16, .node [])]), (16, .node [(20, .node [])]), (20, .node [])]
theorem tree5502 : Closed state5502 := by
  apply closeTree state5502 [] cert5502
  · simp
  · decide
def state5598 := stateFrom [18, 30, 14, 4, 0] 336598032 1078280256
def cert5598 : SearchTree := .node [(22, .node [])]
theorem tree5598 : Closed state5598 := by
  apply closeTree state5598 [] cert5598
  · simp
  · decide
def state5616 := stateFrom [20, 30, 14, 4, 0] 335545360 1079070784
def cert5616 : SearchTree := .node [(22, .node [])]
theorem tree5616 : Closed state5616 := by
  apply closeTree state5616 [] cert5616
  · simp
  · decide
def state5618 := stateFrom [30, 14, 4, 0] 335545360 1078018112
def cert5618 : SearchTree := .node [(2, .node [(6, .node []), (22, .node [])]), (6, .node [(18, .node []), (20, .node [])]), (12, .node []), (18, .hole 0), (20, .hole 1), (22, .node [])]
theorem tree5618 : Closed state5618 := by
  apply closeTree state5618 [state5598, state5616] cert5618
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree5598
    · exact tree5616
  · decide
end E34C.Sorted8x4

namespace E34C.Sorted8x4
set_option maxRecDepth 10000
def state5619 := stateFrom [14, 4, 0] 335545360 4210688
def cert5619 : SearchTree := .node [(16, .node [(2, .node []), (18, .node [])]), (22, .hole 0), (24, .node [(2, .node [(18, .node [])]), (18, .node [])]), (30, .hole 1)]
theorem tree5619 : Closed state5619 := by
  apply closeTree state5619 [state5502, state5618] cert5619
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree5502
    · exact tree5618
  · decide
def state5660 := stateFrom [24, 4, 0] 269488144 16777472
def cert5660 : SearchTree := .node []
theorem tree5660 : Closed state5660 := by
  apply closeTree state5660 [] cert5660
  · simp
  · decide
def state5661 := stateFrom [4, 0] 268435472 0
def cert5661 : SearchTree := .node [(1, .hole 0), (2, .hole 1), (5, .hole 2), (6, .hole 3), (8, .hole 4), (10, .hole 5), (12, .hole 6), (14, .hole 7), (16, .node [(24, .node [(1, .node []), (2, .node [(6, .node [])]), (5, .node []), (6, .node [])])]), (20, .node []), (24, .hole 8)]
theorem tree5661 : Closed state5661 := by
  apply closeTree state5661 [state3193, state3385, state4512, state5004, state5179, state5317, state5452, state5619, state5660] cert5661
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3193
    · exact tree3385
    · exact tree4512
    · exact tree5004
    · exact tree5179
    · exact tree5317
    · exact tree5452
    · exact tree5619
    · exact tree5660
  · decide
def state5715 := stateFrom [3, 1, 8, 0] 184552192 14
def cert5715 : SearchTree := .node [(10, .node [(18, .node []), (26, .node [])]), (18, .node [(26, .node [])]), (26, .node [])]
theorem tree5715 : Closed state5715 := by
  apply closeTree state5715 [] cert5715
  · simp
  · decide
def state5772 := stateFrom [10, 1, 8, 0] 50333956 201328138
def cert5772 : SearchTree := .node [(3, .node [(17, .node []), (18, .node [])]), (17, .node []), (18, .node [(26, .node [])]), (26, .node [])]
theorem tree5772 : Closed state5772 := by
  apply closeTree state5772 [] cert5772
  · simp
  · decide
def state5807 := stateFrom [12, 1, 8, 0] 318769424 3182602
def cert5807 : SearchTree := .node [(5, .node []), (9, .node []), (20, .node []), (23, .node []), (26, .node []), (29, .node [])]
theorem tree5807 : Closed state5807 := by
  apply closeTree state5807 [] cert5807
  · simp
  · decide
def state5833 := stateFrom [13, 1, 8, 0] 2197817632 9449482
def cert5833 : SearchTree := .node [(6, .node []), (28, .node [])]
theorem tree5833 : Closed state5833 := by
  apply closeTree state5833 [] cert5833
  · simp
  · decide
def state5863 := stateFrom [16, 1, 8, 0] 50333952 720906
def cert5863 : SearchTree := .node [(4, .node []), (5, .node []), (9, .node [(27, .node [])]), (27, .node [])]
theorem tree5863 : Closed state5863 := by
  apply closeTree state5863 [] cert5863
  · simp
  · decide
def state5883 := stateFrom [17, 1, 8, 0] 184552192 720906
def cert5883 : SearchTree := .node [(5, .node []), (10, .node []), (13, .node []), (26, .node [])]
theorem tree5883 : Closed state5883 := by
  apply closeTree state5883 [] cert5883
  · simp
  · decide
def state5887 := stateFrom [18, 1, 8, 0] 117443840 917514
def cert5887 : SearchTree := .node []
theorem tree5887 : Closed state5887 := by
  apply closeTree state5887 [] cert5887
  · simp
  · decide
def state5972 := stateFrom [9, 19, 1, 8, 0] 117443840 135135754
def cert5972 : SearchTree := .node [(17, .node [])]
theorem tree5972 : Closed state5972 := by
  apply closeTree state5972 [] cert5972
  · simp
  · decide
def state5980 := stateFrom [10, 19, 1, 8, 0] 184552192 68027406
def cert5980 : SearchTree := .node [(26, .node [])]
theorem tree5980 : Closed state5980 := by
  apply closeTree state5980 [] cert5980
  · simp
  · decide
def state6001 := stateFrom [13, 19, 1, 8, 0] 1125128512 2156797994
def cert6001 : SearchTree := .node [(21, .node [])]
theorem tree6001 : Closed state6001 := by
  apply closeTree state6001 [] cert6001
  · simp
  · decide
def state6015 := stateFrom [17, 19, 1, 8, 0] 50399492 135135754
def cert6015 : SearchTree := .node [(27, .node [])]
theorem tree6015 : Closed state6015 := by
  apply closeTree state6015 [] cert6015
  · simp
  · decide
def state6016 := stateFrom [26, 19, 1, 8, 0] 50333952 68027402
def cert6016 : SearchTree := .node []
theorem tree6016 : Closed state6016 := by
  apply closeTree state6016 [] cert6016
  · simp
  · decide
def state6017 := stateFrom [27, 19, 1, 8, 0] 117443840 135135754
def cert6017 : SearchTree := .node []
theorem tree6017 : Closed state6017 := by
  apply closeTree state6017 [] cert6017
  · simp
  · decide
def state6018 := stateFrom [19, 1, 8, 0] 50333952 917514
def cert6018 : SearchTree := .node [(3, .node [(9, .node []), (27, .node [])]), (4, .node [(12, .node [])]), (5, .node [(29, .node [])]), (9, .hole 0), (10, .hole 1), (12, .node []), (13, .hole 2), (17, .hole 3), (26, .hole 4), (27, .hole 5)]
theorem tree6018 : Closed state6018 := by
  apply closeTree state6018 [state5972, state5980, state6001, state6015, state6016, state6017] cert6018
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree5972
    · exact tree5980
    · exact tree6001
    · exact tree6015
    · exact tree6016
    · exact tree6017
  · decide
def state6031 := stateFrom [27, 1, 8, 0] 50989312 201328138
def cert6031 : SearchTree := .node [(3, .node []), (9, .node [])]
theorem tree6031 : Closed state6031 := by
  apply closeTree state6031 [] cert6031
  · simp
  · decide
def state6032 := stateFrom [1, 8, 0] 50333952 10
def cert6032 : SearchTree := .node [(2, .node [(9, .node [(27, .node [])]), (27, .node [])]), (3, .hole 0), (5, .node [(12, .node []), (26, .node []), (30, .node [])]), (10, .hole 1), (12, .hole 2), (13, .hole 3), (16, .hole 4), (17, .hole 5), (18, .hole 6), (19, .hole 7), (27, .hole 8)]
theorem tree6032 : Closed state6032 := by
  apply closeTree state6032 [state5715, state5772, state5807, state5833, state5863, state5883, state5887, state6018, state6031] cert6032
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree5715
    · exact tree5772
    · exact tree5807
    · exact tree5833
    · exact tree5863
    · exact tree5883
    · exact tree5887
    · exact tree6018
    · exact tree6031
  · decide
def state6068 := stateFrom [16, 2, 8, 0] 83887360 327684
def cert6068 : SearchTree := .node [(4, .node []), (9, .node []), (13, .node [])]
theorem tree6068 : Closed state6068 := by
  apply closeTree state6068 [] cert6068
  · simp
  · decide
def state6098 := stateFrom [18, 2, 8, 0] 83887360 327684
def cert6098 : SearchTree := .node [(4, .node [(12, .node []), (28, .node [])]), (12, .node [(20, .node [])])]
theorem tree6098 : Closed state6098 := by
  apply closeTree state6098 [] cert6098
  · simp
  · decide
def state6099 := stateFrom [2, 8, 0] 83887360 4
def cert6099 : SearchTree := .node [(9, .node []), (12, .node [(6, .node [(30, .node [])]), (30, .node [])]), (13, .node [(29, .node [])]), (16, .hole 0), (18, .hole 1)]
theorem tree6099 : Closed state6099 := by
  apply closeTree state6099 [state6068, state6098] cert6099
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree6068
    · exact tree6098
  · decide
def state6158 := stateFrom [10, 5, 8, 0] 553648516 2214593568
def cert6158 : SearchTree := .node [(4, .node []), (13, .node []), (18, .node [(26, .node [])]), (26, .node [])]
theorem tree6158 : Closed state6158 := by
  apply closeTree state6158 [] cert6158
  · simp
  · decide
def state6200 := stateFrom [12, 5, 8, 0] 822083984 2182092832
def cert6200 : SearchTree := .node [(1, .node []), (9, .node []), (13, .node []), (19, .node []), (20, .node [])]
theorem tree6200 : Closed state6200 := by
  apply closeTree state6200 [] cert6200
  · simp
  · decide
def state6233 := stateFrom [15, 5, 8, 0] 553648512 2216723488
def cert6233 : SearchTree := .node [(1, .node []), (2, .node [(18, .node [])]), (9, .node []), (13, .node []), (18, .node []), (23, .node [])]
theorem tree6233 : Closed state6233 := by
  apply closeTree state6233 [] cert6233
  · simp
  · decide
end E34C.Sorted8x4
