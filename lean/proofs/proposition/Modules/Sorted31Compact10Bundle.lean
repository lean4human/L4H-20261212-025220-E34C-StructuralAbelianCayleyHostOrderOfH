import Sorted31Compact8Bundle

namespace E34C.Sorted31
set_option maxRecDepth 10000
def state7014 := stateFrom [24, 1, 0] 1082130690 16777344
def cert7014 : SearchTree := .node [(26, .node [(18, .node []), (27, .node [])]), (27, .node [(19, .node []), (25, .node [])]), (29, .hole 0)]
theorem tree7014 : Closed state7014 := by
  apply closeTree state7014 [state7013] cert7014
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree7013
  · decide
def state7068 := stateFrom [29, 25, 1, 0] 1358954634 704643156
def cert7068 : SearchTree := .node [(22, .node []), (26, .node [])]
theorem tree7068 : Closed state7068 := by
  apply closeTree state7068 [] cert7068
  · simp
  · decide
def state7069 := stateFrom [25, 1, 0] 1090519170 33554496
def cert7069 : SearchTree := .node [(27, .node [(20, .node [])]), (28, .node [(11, .node []), (18, .node []), (21, .node []), (26, .node []), (29, .node [])]), (29, .hole 0)]
theorem tree7069 : Closed state7069 := by
  apply closeTree state7069 [state7068] cert7069
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree7068
  · decide
def state7112 := stateFrom [29, 1, 0] 1342177290 536870916
def cert7112 : SearchTree := .node []
theorem tree7112 : Closed state7112 := by
  apply closeTree state7112 [] cert7112
  · simp
  · decide
def state7113 := stateFrom [1, 0] 1073741826 0
def cert7113 : SearchTree := .node [(2, .hole 0), (3, .hole 1), (4, .hole 2), (5, .hole 3), (6, .hole 4), (7, .hole 5), (8, .hole 6), (9, .hole 7), (10, .hole 8), (11, .hole 9), (12, .hole 10), (13, .hole 11), (14, .hole 12), (15, .hole 13), (17, .hole 14), (18, .hole 15), (19, .hole 16), (20, .hole 17), (21, .hole 18), (22, .hole 19), (23, .hole 20), (24, .hole 21), (25, .hole 22), (26, .node [(28, .node [(3, .node []), (22, .node [])])]), (27, .node [(29, .node [(24, .node [])])]), (28, .node []), (29, .hole 23)]
theorem tree7113 : Closed state7113 := by
  apply closeTree state7113 [state1233, state1926, state2339, state2775, state3149, state3531, state3844, state4158, state4496, state4846, state5107, state5398, state5640, state5876, state6151, state6335, state6540, state6661, state6808, state6891, state6975, state7014, state7069, state7112] cert7113
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1233
    · exact tree1926
    · exact tree2339
    · exact tree2775
    · exact tree3149
    · exact tree3531
    · exact tree3844
    · exact tree4158
    · exact tree4496
    · exact tree4846
    · exact tree5107
    · exact tree5398
    · exact tree5640
    · exact tree5876
    · exact tree6151
    · exact tree6335
    · exact tree6540
    · exact tree6661
    · exact tree6808
    · exact tree6891
    · exact tree6975
    · exact tree7014
    · exact tree7069
    · exact tree7112
  · decide
def state7114 := stateFrom [0] 0 0
def cert7114 : SearchTree := .node [(1, .hole 0)]
theorem tree7114 : Closed state7114 := by
  apply closeTree state7114 [state7113] cert7114
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree7113
  · decide
end E34C.Sorted31
