import Sorted8x2x2Compact6Bundle

namespace E34C.Sorted8x2x2
set_option maxRecDepth 10000
def state5404 := stateFrom [24, 1, 21, 4, 9, 0] 571478560 287449362
def cert5404 : SearchTree := .node [(5, .node [(6, .node []), (7, .node []), (22, .node []), (23, .node [])]), (20, .hole 0), (25, .node [])]
theorem tree5404 : Closed state5404 := by
  apply closeTree state5404 [state5390] cert5404
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5390
  · decide
def state5405 := stateFrom [1, 21, 4, 9, 0] 571478560 287449362
def cert5405 : SearchTree := .node [(24, .hole 0)]
theorem tree5405 : Closed state5405 := by
  apply closeTree state5405 [state5404] cert5405
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5404
  · decide
def state5423 := stateFrom [21, 4, 9, 0] 571478560 270671888
def cert5423 : SearchTree := .node [(1, .hole 0), (6, .node []), (13, .node []), (24, .node []), (28, .node [])]
theorem tree5423 : Closed state5423 := by
  apply closeTree state5423 [state5405] cert5423
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5405
  · decide
def state5440 := stateFrom [24, 4, 9, 0] 570556960 286265616
def cert5440 : SearchTree := .node [(1, .node []), (6, .node []), (10, .node []), (21, .node [])]
theorem tree5440 : Closed state5440 := by
  apply closeTree state5440 [] cert5440
  · simp
  · decide
def state5467 := stateFrom [28, 4, 9, 0] 572531232 285212944
def cert5467 : SearchTree := .node [(1, .node [(17, .node [])]), (17, .node [])]
theorem tree5467 : Closed state5467 := by
  apply closeTree state5467 [] cert5467
  · simp
  · decide
def state5468 := stateFrom [4, 9, 0] 570425888 268435472
def cert5468 : SearchTree := .node [(6, .node [(1, .node []), (3, .node []), (11, .node []), (13, .node []), (15, .node []), (20, .node []), (22, .node [])]), (8, .hole 0), (10, .hole 1), (12, .hole 2), (14, .hole 3), (16, .hole 4), (17, .hole 5), (20, .hole 6), (21, .hole 7), (24, .hole 8), (28, .hole 9)]
theorem tree5468 : Closed state5468 := by
  apply closeTree state5468 [state5154, state5222, state5261, state5287, state5323, state5328, state5349, state5423, state5440, state5467] cert5468
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree5154
    · exact tree5222
    · exact tree5261
    · exact tree5287
    · exact tree5323
    · exact tree5328
    · exact tree5349
    · exact tree5423
    · exact tree5440
    · exact tree5467
  · decide
def state5517 := stateFrom [19, 10, 8, 9, 0] 167774730 84411652
def cert5517 : SearchTree := .node [(24, .node []), (26, .node [])]
theorem tree5517 : Closed state5517 := by
  apply closeTree state5517 [] cert5517
  · simp
  · decide
def state5518 := stateFrom [24, 10, 8, 9, 0] 33882634 84018436
def cert5518 : SearchTree := .node []
theorem tree5518 : Closed state5518 := by
  apply closeTree state5518 [] cert5518
  · simp
  · decide
def state5519 := stateFrom [26, 10, 8, 9, 0] 33882634 84411652
def cert5519 : SearchTree := .node []
theorem tree5519 : Closed state5519 := by
  apply closeTree state5519 [] cert5519
  · simp
  · decide
def state5520 := stateFrom [27, 10, 8, 9, 0] 34210314 218369284
def cert5520 : SearchTree := .node []
theorem tree5520 : Closed state5520 := by
  apply closeTree state5520 [] cert5520
  · simp
  · decide
def state5521 := stateFrom [10, 8, 9, 0] 33554954 83887364
def cert5521 : SearchTree := .node [(11, .node [(24, .node []), (26, .node []), (27, .node [])]), (12, .node []), (17, .node [(24, .node []), (26, .node [])]), (19, .hole 0), (24, .hole 1), (26, .hole 2), (27, .hole 3)]
theorem tree5521 : Closed state5521 := by
  apply closeTree state5521 [state5517, state5518, state5519, state5520] cert5521
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree5517
    · exact tree5518
    · exact tree5519
    · exact tree5520
  · decide
def state5560 := stateFrom [16, 8, 9, 0] 33554946 16843008
def cert5560 : SearchTree := .node [(2, .node [(17, .node [])]), (12, .node [(29, .node [])]), (17, .node [])]
theorem tree5560 : Closed state5560 := by
  apply closeTree state5560 [] cert5560
  · simp
  · decide
def state5566 := stateFrom [24, 8, 9, 0] 33686018 16843008
def cert5566 : SearchTree := .node [(2, .node [(11, .node []), (27, .node [])]), (10, .node [(19, .node [])])]
theorem tree5566 : Closed state5566 := by
  apply closeTree state5566 [] cert5566
  · simp
  · decide
def state5567 := stateFrom [8, 9, 0] 33554946 16777472
def cert5567 : SearchTree := .node [(10, .hole 0), (12, .node [(10, .node []), (13, .node []), (14, .node []), (17, .node [])]), (16, .hole 1), (24, .hole 2)]
theorem tree5567 : Closed state5567 := by
  apply closeTree state5567 [state5521, state5560, state5566] cert5567
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree5521
    · exact tree5560
    · exact tree5566
  · decide
def state5653 := stateFrom [18, 11, 10, 9, 0] 50332428 201591810
def cert5653 : SearchTree := .node [(26, .node []), (27, .node [])]
theorem tree5653 : Closed state5653 := by
  apply closeTree state5653 [] cert5653
  · simp
  · decide
def state5688 := stateFrom [19, 11, 10, 9, 0] 50332428 201853954
def cert5688 : SearchTree := .node [(26, .node []), (27, .node [])]
theorem tree5688 : Closed state5688 := by
  apply closeTree state5688 [] cert5688
  · simp
  · decide
def state5690 := stateFrom [26, 11, 10, 9, 0] 33751564 201853954
def cert5690 : SearchTree := .node []
theorem tree5690 : Closed state5690 := by
  apply closeTree state5690 [] cert5690
  · simp
  · decide
def state5691 := stateFrom [27, 11, 10, 9, 0] 33751564 201591810
def cert5691 : SearchTree := .node []
theorem tree5691 : Closed state5691 := by
  apply closeTree state5691 [] cert5691
  · simp
  · decide
def state5692 := stateFrom [11, 10, 9, 0] 33554956 201329666
def cert5692 : SearchTree := .node [(4, .node [(13, .node [])]), (8, .node [(24, .node []), (26, .node []), (27, .node [])]), (12, .node []), (18, .hole 0), (19, .hole 1), (24, .node []), (26, .hole 2), (27, .hole 3)]
theorem tree5692 : Closed state5692 := by
  apply closeTree state5692 [state5653, state5688, state5690, state5691] cert5692
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree5653
    · exact tree5688
    · exact tree5690
    · exact tree5691
  · decide
def state5822 := stateFrom [8, 26, 10, 9, 0] 34341388 83952898
def cert5822 : SearchTree := .node [(17, .node [])]
theorem tree5822 : Closed state5822 := by
  apply closeTree state5822 [] cert5822
  · simp
  · decide
def state5841 := stateFrom [11, 26, 10, 9, 0] 34210314 201395204
def cert5841 : SearchTree := .node [(18, .node [])]
theorem tree5841 : Closed state5841 := by
  apply closeTree state5841 [] cert5841
  · simp
  · decide
def state5842 := stateFrom [26, 10, 9, 0] 34079240 67175424
def cert5842 : SearchTree := .node [(1, .node [(8, .node []), (24, .node [])]), (2, .node [(11, .node []), (27, .node [])]), (4, .node []), (8, .hole 0), (11, .hole 1)]
theorem tree5842 : Closed state5842 := by
  apply closeTree state5842 [state5822, state5841] cert5842
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree5822
    · exact tree5841
  · decide
def state5843 := stateFrom [10, 9, 0] 33554952 67109888
def cert5843 : SearchTree := .node [(11, .hole 0), (16, .node [(1, .node [(19, .node [])]), (2, .node [(19, .node [])]), (4, .node []), (19, .node [])]), (26, .hole 1)]
theorem tree5843 : Closed state5843 := by
  apply closeTree state5843 [state5692, state5842] cert5843
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree5692
    · exact tree5842
  · decide
def state5845 := stateFrom [9, 0] 33554944 0
def cert5845 : SearchTree := .node [(1, .hole 0), (2, .hole 1), (4, .hole 2), (8, .hole 3), (10, .hole 4), (16, .node [])]
theorem tree5845 : Closed state5845 := by
  apply closeTree state5845 [state4806, state5057, state5468, state5567, state5843] cert5845
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree4806
    · exact tree5057
    · exact tree5468
    · exact tree5567
    · exact tree5843
  · decide
def state5932 := stateFrom [9, 2, 1, 16, 0] 151456000 33554958
def cert5932 : SearchTree := .node [(19, .node []), (25, .node []), (26, .node [])]
theorem tree5932 : Closed state5932 := by
  apply closeTree state5932 [] cert5932
  · simp
  · decide
def state5985 := stateFrom [10, 2, 1, 16, 0] 151456000 67109902
def cert5985 : SearchTree := .node [(19, .node []), (25, .node []), (26, .node [])]
theorem tree5985 : Closed state5985 := by
  apply closeTree state5985 [] cert5985
  · simp
  · decide
def state6030 := stateFrom [11, 2, 1, 16, 0] 101123584 134219790
def cert6030 : SearchTree := .node [(19, .node []), (24, .node []), (27, .node [])]
theorem tree6030 : Closed state6030 := by
  apply closeTree state6030 [] cert6030
  · simp
  · decide
def state6032 := stateFrom [2, 1, 16, 0] 458752 14
def cert6032 : SearchTree := .node [(4, .node []), (8, .node [(19, .node []), (24, .node []), (27, .node [])]), (9, .hole 0), (10, .hole 1), (11, .hole 2), (19, .node [])]
theorem tree6032 : Closed state6032 := by
  apply closeTree state6032 [state5932, state5985, state6030] cert6032
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree5932
    · exact tree5985
    · exact tree6030
  · decide
end E34C.Sorted8x2x2

namespace E34C.Sorted8x2x2
set_option maxRecDepth 10000
def state6083 := stateFrom [4, 1, 16, 0] 1249280 805306418
def cert6083 : SearchTree := .node [(2, .node []), (6, .node []), (10, .node []), (13, .node [(21, .node [])]), (21, .node []), (24, .node []), (25, .node [])]
theorem tree6083 : Closed state6083 := by
  apply closeTree state6083 [] cert6083
  · simp
  · decide
def state6084 := stateFrom [1, 16, 0] 196608 2
def cert6084 : SearchTree := .node [(2, .hole 0), (4, .hole 1)]
theorem tree6084 : Closed state6084 := by
  apply closeTree state6084 [state6032, state6083] cert6084
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree6032
    · exact tree6083
  · decide
def state6138 := stateFrom [13, 4, 16, 0] 537989152 304095760
def cert6138 : SearchTree := .node [(1, .node [])]
theorem tree6138 : Closed state6138 := by
  apply closeTree state6138 [] cert6138
  · simp
  · decide
def state6205 := stateFrom [28, 4, 16, 0] 1118208 285212944
def cert6205 : SearchTree := .node [(1, .node [(17, .node [])]), (5, .node [(21, .node [])]), (9, .node [(25, .node [])]), (13, .node [(29, .node [])])]
theorem tree6205 : Closed state6205 := by
  apply closeTree state6205 [] cert6205
  · simp
  · decide
def state6206 := stateFrom [4, 16, 0] 1118208 268435472
def cert6206 : SearchTree := .node [(5, .node [(6, .node []), (14, .node []), (17, .node [(24, .node []), (25, .node [])]), (24, .node []), (25, .node [])]), (13, .hole 0), (28, .hole 1)]
theorem tree6206 : Closed state6206 := by
  apply closeTree state6206 [state6138, state6205] cert6206
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree6138
    · exact tree6205
  · decide
def state6207 := stateFrom [16, 0] 65536 0
def cert6207 : SearchTree := .node [(1, .hole 0), (4, .hole 1)]
theorem tree6207 : Closed state6207 := by
  apply closeTree state6207 [state6084, state6206] cert6207
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree6084
    · exact tree6206
  · decide
def state6208 := stateFrom [0] 0 0
def cert6208 : SearchTree := .node [(1, .hole 0), (4, .hole 1), (8, .hole 2), (9, .hole 3), (16, .hole 4)]
theorem tree6208 : Closed state6208 := by
  apply closeTree state6208 [state1905, state4168, state4644, state5845, state6207] cert6208
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree1905
    · exact tree4168
    · exact tree4644
    · exact tree5845
    · exact tree6207
  · decide
end E34C.Sorted8x2x2
