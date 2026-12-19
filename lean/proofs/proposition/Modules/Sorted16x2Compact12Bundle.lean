import Sorted16x2Compact10Bundle

namespace E34C.Sorted16x2
set_option maxRecDepth 10000
def state7255 := stateFrom [13, 6, 2, 0] 1350567956 203432128
def cert7255 : SearchTree := .node [(8, .node []), (9, .node []), (10, .node []), (15, .node [(17, .node [(23, .node []), (28, .node [])])]), (17, .node []), (22, .hole 0), (29, .hole 1)]
theorem tree7255 : Closed state7255 := by
  apply closeTree state7255 [state7250, state7253] cert7255
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree7250
    · exact tree7253
  · decide
def state7331 := stateFrom [14, 6, 2, 0] 1343229972 84164928
def cert7331 : SearchTree := .node [(10, .node [(26, .node [(20, .node [])])]), (16, .node [(18, .node []), (26, .node [])]), (18, .node []), (26, .node [])]
theorem tree7331 : Closed state7331 := by
  apply closeTree state7331 [] cert7331
  · simp
  · decide
def state7372 := stateFrom [15, 6, 2, 0] 1344282644 101220928
def cert7372 : SearchTree := .node [(8, .node []), (17, .node [(19, .node [])]), (19, .node [])]
theorem tree7372 : Closed state7372 := by
  apply closeTree state7372 [] cert7372
  · simp
  · decide
def state7433 := stateFrom [18, 6, 2, 0] 1342242836 68440128
def cert7433 : SearchTree := .node [(3, .node []), (8, .node []), (13, .node []), (14, .node [(22, .node [(28, .node [])])]), (22, .node [])]
theorem tree7433 : Closed state7433 := by
  apply closeTree state7433 [] cert7433
  · simp
  · decide
def state7509 := stateFrom [26, 22, 6, 2, 0] 1343229972 88147264
def cert7509 : SearchTree := .node []
theorem tree7509 : Closed state7509 := by
  apply closeTree state7509 [] cert7509
  · simp
  · decide
def state7510 := stateFrom [22, 6, 2, 0] 1343229972 71369792
def cert7510 : SearchTree := .node [(8, .node [(10, .node []), (26, .node [])]), (10, .node [(24, .node [])]), (18, .node []), (24, .node [(26, .node [])]), (26, .hole 0)]
theorem tree7510 : Closed state7510 := by
  apply closeTree state7510 [state7509] cert7510
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree7509
  · decide
def state7522 := stateFrom [24, 6, 2, 0] 1346372628 84164928
def cert7522 : SearchTree := .node [(8, .node []), (26, .node [])]
theorem tree7522 : Closed state7522 := by
  apply closeTree state7522 [] cert7522
  · simp
  · decide
def state7538 := stateFrom [26, 6, 2, 0] 1358954772 68161600
def cert7538 : SearchTree := .node [(1, .node []), (16, .node []), (22, .node [])]
theorem tree7538 : Closed state7538 := by
  apply closeTree state7538 [] cert7538
  · simp
  · decide
def state7539 := stateFrom [6, 2, 0] 1342177300 67108928
def cert7539 : SearchTree := .node [(7, .hole 0), (9, .node [(1, .node []), (8, .node [(13, .node [])]), (11, .node [(13, .node [])]), (13, .node [])]), (11, .hole 1), (12, .hole 2), (13, .hole 3), (14, .hole 4), (15, .hole 5), (16, .node []), (18, .hole 6), (22, .hole 7), (24, .hole 8), (26, .hole 9)]
theorem tree7539 : Closed state7539 := by
  apply closeTree state7539 [state7057, state7174, state7202, state7255, state7331, state7372, state7433, state7510, state7522, state7538] cert7539
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree7057
    · exact tree7174
    · exact tree7202
    · exact tree7255
    · exact tree7331
    · exact tree7372
    · exact tree7433
    · exact tree7510
    · exact tree7522
    · exact tree7538
  · decide
def state7627 := stateFrom [11, 7, 2, 0] 1644167716 411043984
def cert7627 : SearchTree := .node [(6, .node [(8, .node [])]), (8, .node [(10, .node [])]), (10, .node []), (14, .node []), (18, .node [])]
theorem tree7627 : Closed state7627 := by
  apply closeTree state7627 [] cert7627
  · simp
  · decide
def state7671 := stateFrom [12, 7, 2, 0] 1614808100 135270528
def cert7671 : SearchTree := .node [(9, .node [(17, .node [])]), (14, .node []), (17, .node [])]
theorem tree7671 : Closed state7671 := by
  apply closeTree state7671 [] cert7671
  · simp
  · decide
def state7706 := stateFrom [13, 7, 2, 0] 1619003428 203432128
def cert7706 : SearchTree := .node [(8, .node []), (9, .node []), (10, .node []), (15, .node []), (16, .node []), (28, .node [])]
theorem tree7706 : Closed state7706 := by
  apply closeTree state7706 [] cert7706
  · simp
  · decide
def state7761 := stateFrom [11, 15, 7, 2, 0] 1881153588 193497984
def cert7761 : SearchTree := .node []
theorem tree7761 : Closed state7761 := by
  apply closeTree state7761 [] cert7761
  · simp
  · decide
def state7767 := stateFrom [18, 15, 7, 2, 0] 1612718116 151896448
def cert7767 : SearchTree := .node []
theorem tree7767 : Closed state7767 := by
  apply closeTree state7767 [] cert7767
  · simp
  · decide
def state7772 := stateFrom [26, 15, 7, 2, 0] 1612718116 218661312
def cert7772 : SearchTree := .node []
theorem tree7772 : Closed state7772 := by
  apply closeTree state7772 [] cert7772
  · simp
  · decide
def state7774 := stateFrom [15, 7, 2, 0] 1612718116 151552384
def cert7774 : SearchTree := .node [(10, .node [(26, .node [(16, .node [(14, .node [])]), (21, .node [(19, .node [])]), (29, .node [(27, .node [])])])]), (11, .hole 0), (18, .hole 1), (26, .hole 2)]
theorem tree7774 : Closed state7774 := by
  apply closeTree state7774 [state7761, state7767, state7772] cert7774
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree7761
    · exact tree7767
    · exact tree7772
  · decide
def state7787 := stateFrom [16, 7, 2, 0] 1610891300 142674048
def cert7787 : SearchTree := .node [(21, .node [])]
theorem tree7787 : Closed state7787 := by
  apply closeTree state7787 [] cert7787
  · simp
  · decide
def state7814 := stateFrom [17, 7, 2, 0] 1611169828 138544256
def cert7814 : SearchTree := .node [(9, .node []), (20, .node [])]
theorem tree7814 : Closed state7814 := by
  apply closeTree state7814 [] cert7814
  · simp
  · decide
def state7856 := stateFrom [15, 18, 7, 2, 0] 1627455780 137158784
def cert7856 : SearchTree := .node [(23, .node [(8, .node [(6, .node [])]), (24, .node [(22, .node [])]), (29, .node [(27, .node [])])])]
theorem tree7856 : Closed state7856 := by
  apply closeTree state7856 [] cert7856
  · simp
  · decide
def state7869 := stateFrom [18, 7, 2, 0] 1610678308 136601728
def cert7869 : SearchTree := .node [(3, .node []), (9, .node []), (15, .hole 0), (20, .node []), (23, .node [])]
theorem tree7869 : Closed state7869 := by
  apply closeTree state7869 [state7856] cert7869
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree7856
  · decide
def state7922 := stateFrom [19, 7, 2, 0] 1610743844 135827584
def cert7922 : SearchTree := .node [(3, .node []), (9, .node []), (10, .node []), (14, .node []), (21, .node []), (22, .node []), (28, .node [])]
theorem tree7922 : Closed state7922 := by
  apply closeTree state7922 [] cert7922
  · simp
  · decide
def state7944 := stateFrom [20, 7, 2, 0] 1610891300 135827584
def cert7944 : SearchTree := .node [(6, .node []), (21, .node []), (22, .node []), (25, .node [])]
theorem tree7944 : Closed state7944 := by
  apply closeTree state7944 [] cert7944
  · simp
  · decide
def state7970 := stateFrom [21, 7, 2, 0] 1611169828 136601728
def cert7970 : SearchTree := .node [(6, .node []), (20, .node []), (23, .node []), (24, .node [])]
theorem tree7970 : Closed state7970 := by
  apply closeTree state7970 [] cert7970
  · simp
  · decide
end E34C.Sorted16x2

namespace E34C.Sorted16x2
set_option maxRecDepth 10000
def state8010 := stateFrom [22, 7, 2, 0] 1611665444 138544256
def cert8010 : SearchTree := .node [(9, .node []), (10, .node []), (19, .node []), (24, .node []), (27, .node [])]
theorem tree8010 : Closed state8010 := by
  apply closeTree state8010 [] cert8010
  · simp
  · decide
def state8053 := stateFrom [23, 7, 2, 0] 1612718116 142674048
def cert8053 : SearchTree := .node [(9, .node []), (10, .node []), (14, .node []), (18, .node []), (25, .node []), (26, .node [])]
theorem tree8053 : Closed state8053 := by
  apply closeTree state8053 [] cert8053
  · simp
  · decide
def state8073 := stateFrom [24, 7, 2, 0] 1614808100 151552384
def cert8073 : SearchTree := .node [(9, .node []), (26, .node [])]
theorem tree8073 : Closed state8073 := by
  apply closeTree state8073 [] cert8073
  · simp
  · decide
def state8099 := stateFrom [25, 7, 2, 0] 1619003428 168051328
def cert8099 : SearchTree := .node [(9, .node []), (27, .node []), (28, .node [])]
theorem tree8099 : Closed state8099 := by
  apply closeTree state8099 [] cert8099
  · simp
  · decide
def state8114 := stateFrom [26, 7, 2, 0] 1627390244 203432128
def cert8114 : SearchTree := .node [(23, .node [])]
theorem tree8114 : Closed state8114 := by
  apply closeTree state8114 [] cert8114
  · simp
  · decide
def state8149 := stateFrom [27, 7, 2, 0] 1644167716 135270528
def cert8149 : SearchTree := .node [(10, .node []), (16, .node []), (18, .node []), (22, .node []), (23, .node [])]
theorem tree8149 : Closed state8149 := by
  apply closeTree state8149 [] cert8149
  · simp
  · decide
def state8173 := stateFrom [28, 7, 2, 0] 1677721700 411043984
def cert8173 : SearchTree := .node [(1, .node []), (13, .node []), (22, .node [])]
theorem tree8173 : Closed state8173 := by
  apply closeTree state8173 [] cert8173
  · simp
  · decide
def state8273 := stateFrom [10, 31, 7, 2, 0] 1612718116 2302674312
def cert8273 : SearchTree := .node [(26, .node [(13, .node [(11, .node [])]), (16, .node [(14, .node [])]), (21, .node [(19, .node [])])])]
theorem tree8273 : Closed state8273 := by
  apply closeTree state8273 [] cert8273
  · simp
  · decide
def state8285 := stateFrom [18, 31, 7, 2, 0] 1612718116 2298823048
def cert8285 : SearchTree := .node []
theorem tree8285 : Closed state8285 := by
  apply closeTree state8285 [] cert8285
  · simp
  · decide
def state8289 := stateFrom [19, 31, 7, 2, 0] 1611665444 2299167112
def cert8289 : SearchTree := .node []
theorem tree8289 : Closed state8289 := by
  apply closeTree state8289 [] cert8289
  · simp
  · decide
def state8293 := stateFrom [22, 31, 7, 2, 0] 1644298788 2303726984
def cert8293 : SearchTree := .node []
theorem tree8293 : Closed state8293 := by
  apply closeTree state8293 [] cert8293
  · simp
  · decide
def state8296 := stateFrom [26, 31, 7, 2, 0] 1612718116 2365587912
def cert8296 : SearchTree := .node []
theorem tree8296 : Closed state8296 := by
  apply closeTree state8296 [] cert8296
  · simp
  · decide
def state8298 := stateFrom [31, 7, 2, 0] 1610612772 2298478984
def cert8298 : SearchTree := .node [(1, .node [(3, .node [])]), (3, .node []), (6, .node []), (9, .node [(19, .node [(20, .node [])])]), (10, .hole 0), (14, .node []), (18, .hole 1), (19, .hole 2), (22, .hole 3), (26, .hole 4)]
theorem tree8298 : Closed state8298 := by
  apply closeTree state8298 [state8273, state8285, state8289, state8293, state8296] cert8298
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree8273
    · exact tree8285
    · exact tree8289
    · exact tree8293
    · exact tree8296
  · decide
def state8299 := stateFrom [7, 2, 0] 1610612772 134217856
def cert8299 : SearchTree := .node [(8, .node [(1, .node []), (9, .node [(13, .node [])]), (10, .node []), (13, .node [])]), (11, .hole 0), (12, .hole 1), (13, .hole 2), (14, .node [(19, .node [])]), (15, .hole 3), (16, .hole 4), (17, .hole 5), (18, .hole 6), (19, .hole 7), (20, .hole 8), (21, .hole 9), (22, .hole 10), (23, .hole 11), (24, .hole 12), (25, .hole 13), (26, .hole 14), (27, .hole 15), (28, .hole 16), (31, .hole 17)]
theorem tree8299 : Closed state8299 := by
  apply closeTree state8299 [state7627, state7671, state7706, state7774, state7787, state7814, state7869, state7922, state7944, state7970, state8010, state8053, state8073, state8099, state8114, state8149, state8173, state8298] cert8299
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree7627
    · exact tree7671
    · exact tree7706
    · exact tree7774
    · exact tree7787
    · exact tree7814
    · exact tree7869
    · exact tree7922
    · exact tree7944
    · exact tree7970
    · exact tree8010
    · exact tree8053
    · exact tree8073
    · exact tree8099
    · exact tree8114
    · exact tree8149
    · exact tree8173
    · exact tree8298
  · decide
def state8366 := stateFrom [11, 8, 2, 0] 1174405700 2172651784
def cert8366 : SearchTree := .node [(10, .node []), (17, .node [])]
theorem tree8366 : Closed state8366 := by
  apply closeTree state8366 [] cert8366
  · simp
  · decide
def state8376 := stateFrom [12, 8, 2, 0] 1145046084 286265616
def cert8376 : SearchTree := .node [(14, .node []), (18, .node [])]
theorem tree8376 : Closed state8376 := by
  apply closeTree state8376 [] cert8376
  · simp
  · decide
def state8398 := stateFrom [13, 8, 2, 0] 1149241412 555753760
def cert8398 : SearchTree := .node [(7, .node []), (19, .node [])]
theorem tree8398 : Closed state8398 := by
  apply closeTree state8398 [] cert8398
  · simp
  · decide
def state8436 := stateFrom [15, 8, 2, 0] 1142956100 151552384
def cert8436 : SearchTree := .node [(9, .node []), (10, .node []), (14, .node []), (17, .node [])]
theorem tree8436 : Closed state8436 := by
  apply closeTree state8436 [] cert8436
  · simp
  · decide
def state8462 := stateFrom [16, 8, 2, 0] 1141129284 16843008
def cert8462 : SearchTree := .node [(10, .node [(12, .node [])]), (12, .node []), (22, .node [])]
theorem tree8462 : Closed state8462 := by
  apply closeTree state8462 [] cert8462
  · simp
  · decide
def state8499 := stateFrom [18, 8, 2, 0] 1140916292 21251328
def cert8499 : SearchTree := .node [(12, .node [(14, .node [(26, .node [])])]), (14, .node []), (24, .node [])]
theorem tree8499 : Closed state8499 := by
  apply closeTree state8499 [] cert8499
  · simp
  · decide
def state8525 := stateFrom [20, 8, 2, 0] 1141129284 17830144
def cert8525 : SearchTree := .node [(15, .node []), (22, .node [(24, .node [])]), (24, .node [])]
theorem tree8525 : Closed state8525 := by
  apply closeTree state8525 [] cert8525
  · simp
  · decide
def state8536 := stateFrom [22, 8, 2, 0] 1141903428 21251328
def cert8536 : SearchTree := .node [(10, .node []), (24, .node [])]
theorem tree8536 : Closed state8536 := by
  apply closeTree state8536 [] cert8536
  · simp
  · decide
def state8569 := stateFrom [24, 8, 2, 0] 1145046084 16843008
def cert8569 : SearchTree := .node [(1, .node []), (9, .node []), (14, .node [(18, .node [])]), (18, .node [])]
theorem tree8569 : Closed state8569 := by
  apply closeTree state8569 [] cert8569
  · simp
  · decide
def state8603 := stateFrom [28, 8, 2, 0] 1140850756 286265616
def cert8603 : SearchTree := .node [(3, .node []), (7, .node []), (9, .node []), (10, .node []), (13, .node []), (18, .node []), (22, .node [])]
theorem tree8603 : Closed state8603 := by
  apply closeTree state8603 [] cert8603
  · simp
  · decide
def state8604 := stateFrom [8, 2, 0] 1140850756 16777472
def cert8604 : SearchTree := .node [(9, .node [(3, .node []), (10, .node []), (11, .node []), (14, .node []), (15, .node [])]), (11, .hole 0), (12, .hole 1), (13, .hole 2), (15, .hole 3), (16, .hole 4), (18, .hole 5), (20, .hole 6), (22, .hole 7), (24, .hole 8), (28, .hole 9)]
theorem tree8604 : Closed state8604 := by
  apply closeTree state8604 [state8366, state8376, state8398, state8436, state8462, state8499, state8525, state8536, state8569, state8603] cert8604
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree8366
    · exact tree8376
    · exact tree8398
    · exact tree8436
    · exact tree8462
    · exact tree8499
    · exact tree8525
    · exact tree8536
    · exact tree8569
    · exact tree8603
  · decide
def state8661 := stateFrom [12, 9, 2, 0] 1212155012 571478560
def cert8661 : SearchTree := .node [(14, .node [(31, .node [])]), (19, .node []), (31, .node [])]
theorem tree8661 : Closed state8661 := by
  apply closeTree state8661 [] cert8661
  · simp
  · decide
def state8718 := stateFrom [15, 9, 2, 0] 1210065028 101220928
def cert8718 : SearchTree := .node [(8, .node []), (11, .node []), (14, .node []), (20, .node [])]
theorem tree8718 : Closed state8718 := by
  apply closeTree state8718 [] cert8718
  · simp
  · decide
end E34C.Sorted16x2
