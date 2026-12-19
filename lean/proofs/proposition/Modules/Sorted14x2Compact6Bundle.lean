import Sorted14x2Compact4Bundle

namespace E34C.Sorted14x2
set_option maxRecDepth 10000
def state4385 := stateFrom [13, 8, 4, 0] 18874896 34742560
def cert4385 : SearchTree := .node [(1, .node [(17, .node [])]), (12, .node []), (17, .node [])]
theorem tree4385 : Closed state4385 := by
  apply closeTree state4385 [] cert4385
  · simp
  · decide
def state4386 := stateFrom [8, 4, 0] 16777232 1048832
def cert4386 : SearchTree := .node [(9, .node [(10, .node []), (12, .node []), (13, .node []), (22, .node [])]), (10, .node [(14, .node [])]), (13, .hole 0)]
theorem tree4386 : Closed state4386 := by
  apply closeTree state4386 [state4385] cert4386
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4385
  · decide
def state4437 := stateFrom [20, 9, 4, 0] 50401328 3285760
def cert4437 : SearchTree := .node [(21, .node [])]
theorem tree4437 : Closed state4437 := by
  apply closeTree state4437 [] cert4437
  · simp
  · decide
def state4447 := stateFrom [21, 9, 4, 0] 50470960 2167296
def cert4447 : SearchTree := .node [(20, .node [])]
theorem tree4447 : Closed state4447 := by
  apply closeTree state4447 [] cert4447
  · simp
  · decide
def state4473 := stateFrom [22, 9, 4, 0] 50594864 6324800
def cert4473 : SearchTree := .node [(12, .node []), (19, .node [(23, .node [])]), (23, .node [])]
theorem tree4473 : Closed state4473 := by
  apply closeTree state4473 [] cert4473
  · simp
  · decide
def state4485 := stateFrom [9, 4, 0] 50331696 2097664
def cert4485 : SearchTree := .node [(10, .node []), (14, .node [(19, .node [])]), (18, .node [(22, .node [(23, .node [])]), (23, .node [])]), (20, .hole 0), (21, .hole 1), (22, .hole 2), (26, .node [])]
theorem tree4485 : Closed state4485 := by
  apply closeTree state4485 [state4437, state4447, state4473] cert4485
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree4437
    · exact tree4447
    · exact tree4473
  · decide
def state4552 := stateFrom [18, 10, 4, 0] 20987984 1312000
def cert4552 : SearchTree := .node [(12, .node [(16, .node [])]), (16, .node [])]
theorem tree4552 : Closed state4552 := by
  apply closeTree state4552 [] cert4552
  · simp
  · decide
def state4559 := stateFrom [20, 10, 4, 0] 21041232 1312000
def cert4559 : SearchTree := .node [(14, .node [])]
theorem tree4559 : Closed state4559 := by
  apply closeTree state4559 [] cert4559
  · simp
  · decide
def state4575 := stateFrom [26, 10, 4, 0] 20971600 67441668
def cert4575 : SearchTree := .node [(2, .node []), (18, .node [])]
theorem tree4575 : Closed state4575 := by
  apply closeTree state4575 [] cert4575
  · simp
  · decide
def state4576 := stateFrom [10, 4, 0] 20971600 263168
def cert4576 : SearchTree := .node [(11, .node [(5, .node []), (16, .node []), (17, .node [])]), (12, .node [(16, .node []), (18, .node [])]), (13, .node []), (18, .hole 0), (20, .hole 1), (26, .hole 2)]
theorem tree4576 : Closed state4576 := by
  apply closeTree state4576 [state4552, state4559, state4575] cert4576
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree4552
    · exact tree4559
    · exact tree4575
  · decide
def state4673 := stateFrom [26, 13, 4, 0] 23069264 67280900
def cert4673 : SearchTree := .node [(19, .node []), (20, .node [])]
theorem tree4673 : Closed state4673 := by
  apply closeTree state4673 [] cert4673
  · simp
  · decide
def state4674 := stateFrom [13, 4, 0] 18874896 139264
def cert4674 : SearchTree := .node [(14, .node []), (18, .node [(17, .node []), (27, .node [])]), (22, .node []), (25, .node [(5, .node []), (17, .node [])]), (26, .hole 0)]
theorem tree4674 : Closed state4674 := by
  apply closeTree state4674 [state4673] cert4674
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4673
  · decide
def state4676 := stateFrom [4, 0] 16777232 0
def cert4676 : SearchTree := .node [(1, .hole 0), (5, .hole 1), (6, .hole 2), (8, .hole 3), (9, .hole 4), (10, .hole 5), (12, .node [(13, .node [(5, .node []), (16, .node []), (17, .node [])])]), (13, .hole 6), (20, .node [])]
theorem tree4676 : Closed state4676 := by
  apply closeTree state4676 [state3860, state4125, state4332, state4386, state4485, state4576, state4674] cert4676
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3860
    · exact tree4125
    · exact tree4332
    · exact tree4386
    · exact tree4485
    · exact tree4576
    · exact tree4674
  · decide
def state4677 := stateFrom [0] 0 0
def cert4677 : SearchTree := .node [(1, .hole 0), (2, .hole 1), (4, .hole 2)]
theorem tree4677 : Closed state4677 := by
  apply closeTree state4677 [state832, state3674, state4676] cert4677
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree832
    · exact tree3674
    · exact tree4676
  · decide
end E34C.Sorted14x2
