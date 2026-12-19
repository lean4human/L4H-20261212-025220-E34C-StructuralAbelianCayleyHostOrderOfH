import Sorted8x4Compact8Bundle

namespace E34C.Sorted8x4
set_option maxRecDepth 10000
def state6267 := stateFrom [16, 5, 8, 0] 553648512 2149679136
def cert6267 : SearchTree := .node [(2, .node []), (4, .node []), (9, .node []), (13, .node [(23, .node [])]), (18, .node []), (23, .node [])]
theorem tree6267 : Closed state6267 := by
  apply closeTree state6267 [] cert6267
  · simp
  · decide
def state6293 := stateFrom [21, 5, 8, 0] 562045312 2149679136
def cert6293 : SearchTree := .node [(1, .node []), (2, .node []), (9, .node []), (18, .node [])]
theorem tree6293 : Closed state6293 := by
  apply closeTree state6293 [] cert6293
  · simp
  · decide
def state6355 := stateFrom [31, 23, 5, 8, 0] 622888320 2156142624
def cert6355 : SearchTree := .node []
theorem tree6355 : Closed state6355 := by
  apply closeTree state6355 [] cert6355
  · simp
  · decide
def state6356 := stateFrom [23, 5, 8, 0] 555778432 2156142624
def cert6356 : SearchTree := .node [(2, .node [(26, .node [(7, .node []), (21, .node []), (24, .node [])])]), (12, .node []), (13, .node []), (26, .node []), (31, .hole 0)]
theorem tree6356 : Closed state6356 := by
  apply closeTree state6356 [state6355] cert6356
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6355
  · decide
def state6380 := stateFrom [31, 5, 8, 0] 562045312 2214593568
def cert6380 : SearchTree := .node [(2, .node [(18, .node [])]), (18, .node [])]
theorem tree6380 : Closed state6380 := by
  apply closeTree state6380 [] cert6380
  · simp
  · decide
def state6381 := stateFrom [5, 8, 0] 553648512 2147483680
def cert6381 : SearchTree := .node [(9, .node [(6, .node []), (12, .node [])]), (10, .hole 0), (12, .hole 1), (15, .hole 2), (16, .hole 3), (18, .node [(21, .node [])]), (21, .hole 4), (23, .hole 5), (26, .node [(2, .node []), (23, .node [])]), (31, .hole 6)]
theorem tree6381 : Closed state6381 := by
  apply closeTree state6381 [state6158, state6200, state6233, state6267, state6293, state6356, state6380] cert6381
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree6158
    · exact tree6200
    · exact tree6233
    · exact tree6267
    · exact tree6293
    · exact tree6356
    · exact tree6380
  · decide
def state6445 := stateFrom [16, 10, 8, 0] 16777476 67175424
def cert6445 : SearchTree := .node [(1, .node [(18, .node [])]), (4, .node [(18, .node []), (22, .node [])]), (13, .node [(31, .node [])]), (18, .node [])]
theorem tree6445 : Closed state6445 := by
  apply closeTree state6445 [] cert6445
  · simp
  · decide
def state6475 := stateFrom [26, 10, 8, 0] 17039620 67175424
def cert6475 : SearchTree := .node [(4, .node [(12, .node []), (28, .node [])]), (12, .node [(20, .node [])])]
theorem tree6475 : Closed state6475 := by
  apply closeTree state6475 [] cert6475
  · simp
  · decide
def state6476 := stateFrom [10, 8, 0] 16777476 67109888
def cert6476 : SearchTree := .node [(12, .node [(14, .node []), (20, .node []), (26, .node [])]), (13, .node [(15, .node []), (18, .node [])]), (16, .hole 0), (26, .hole 1)]
theorem tree6476 : Closed state6476 := by
  apply closeTree state6476 [state6445, state6475] cert6476
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree6445
    · exact tree6475
  · decide
def state6535 := stateFrom [22, 14, 12, 8, 0] 1426064720 5263364
def cert6535 : SearchTree := .node []
theorem tree6535 : Closed state6535 := by
  apply closeTree state6535 [] cert6535
  · simp
  · decide
def state6536 := stateFrom [14, 12, 8, 0] 1358954832 5263364
def cert6536 : SearchTree := .node [(10, .node [(18, .node [(24, .node []), (28, .node []), (30, .node [])])]), (13, .node []), (18, .node []), (20, .node []), (22, .hole 0)]
theorem tree6536 : Closed state6536 := by
  apply closeTree state6536 [state6535] cert6536
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6535
  · decide
def state6537 := stateFrom [12, 8, 0] 285212944 1052672
def cert6537 : SearchTree := .node [(14, .hole 0)]
theorem tree6537 : Closed state6537 := by
  apply closeTree state6537 [state6536] cert6537
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6536
  · decide
def state6539 := stateFrom [8, 0] 16777472 0
def cert6539 : SearchTree := .node [(1, .hole 0), (2, .hole 1), (5, .hole 2), (10, .hole 3), (12, .hole 4), (16, .node [])]
theorem tree6539 : Closed state6539 := by
  apply closeTree state6539 [state6032, state6099, state6381, state6476, state6537] cert6539
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree6032
    · exact tree6099
    · exact tree6381
    · exact tree6476
    · exact tree6537
  · decide
def state6644 := stateFrom [18, 3, 1, 16, 0] 720896 262158
def cert6644 : SearchTree := .node []
theorem tree6644 : Closed state6644 := by
  apply closeTree state6644 [] cert6644
  · simp
  · decide
def state6645 := stateFrom [3, 1, 16, 0] 720896 14
def cert6645 : SearchTree := .node [(4, .node []), (8, .node [(18, .node []), (24, .node []), (26, .node [])]), (9, .node [(25, .node []), (27, .node [])]), (18, .hole 0)]
theorem tree6645 : Closed state6645 := by
  apply closeTree state6645 [state6644] cert6645
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6644
  · decide
def state6684 := stateFrom [4, 1, 16, 0] 1773568 805306522
def cert6684 : SearchTree := .node [(6, .node []), (13, .node []), (18, .node []), (21, .node []), (23, .node []), (24, .node [])]
theorem tree6684 : Closed state6684 := by
  apply closeTree state6684 [] cert6684
  · simp
  · decide
def state6691 := stateFrom [1, 16, 0] 720896 10
def cert6691 : SearchTree := .node [(2, .node [(4, .node []), (8, .node [(24, .node [])])]), (3, .hole 0), (4, .hole 1), (9, .node [(26, .node [])])]
theorem tree6691 : Closed state6691 := by
  apply closeTree state6691 [state6645, state6684] cert6691
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree6645
    · exact tree6684
  · decide
def state6790 := stateFrom [6, 4, 16, 0] 5328896 1342177364
def cert6790 : SearchTree := .node [(5, .node []), (13, .node []), (18, .node [(24, .node []), (26, .node [])]), (24, .node []), (26, .node [])]
theorem tree6790 : Closed state6790 := by
  apply closeTree state6790 [] cert6790
  · simp
  · decide
def state6861 := stateFrom [28, 4, 16, 0] 1118208 285212944
def cert6861 : SearchTree := .node [(2, .node [(18, .node [])]), (6, .node [(22, .node [])]), (10, .node [(26, .node [])]), (14, .node [(30, .node [])])]
theorem tree6861 : Closed state6861 := by
  apply closeTree state6861 [] cert6861
  · simp
  · decide
def state6862 := stateFrom [4, 16, 0] 1118208 268435472
def cert6862 : SearchTree := .node [(5, .node [(17, .node []), (19, .node []), (24, .node []), (25, .node []), (26, .node [])]), (6, .hole 0), (14, .node [(2, .node [])]), (28, .hole 1)]
theorem tree6862 : Closed state6862 := by
  apply closeTree state6862 [state6790, state6861] cert6862
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree6790
    · exact tree6861
  · decide
end E34C.Sorted8x4

namespace E34C.Sorted8x4
set_option maxRecDepth 10000
def state6863 := stateFrom [16, 0] 65536 0
def cert6863 : SearchTree := .node [(1, .hole 0), (2, .node [(4, .node [(13, .node []), (14, .node [(22, .node [])]), (22, .node []), (24, .node []), (26, .node [])])]), (4, .hole 1)]
theorem tree6863 : Closed state6863 := by
  apply closeTree state6863 [state6691, state6862] cert6863
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree6691
    · exact tree6862
  · decide
def state6864 := stateFrom [0] 0 0
def cert6864 : SearchTree := .node [(1, .hole 0), (2, .hole 1), (4, .hole 2), (8, .hole 3), (16, .hole 4)]
theorem tree6864 : Closed state6864 := by
  apply closeTree state6864 [state1520, state2122, state5661, state6539, state6863] cert6864
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree1520
    · exact tree2122
    · exact tree5661
    · exact tree6539
    · exact tree6863
  · decide
end E34C.Sorted8x4
