import Sorted30Compact34Bundle

namespace E34C.Sorted30
set_option maxRecDepth 10000
def state26019 := stateFrom [20, 2, 15, 0] 33726496 269751300
def cert26019 : SearchTree := .node [(3, .node []), (7, .node []), (27, .node [])]
theorem tree26019 : Closed state26019 := by
  apply closeTree state26019 [] cert26019
  · simp
  · decide
def state26033 := stateFrom [21, 2, 15, 0] 16949312 271059460
def cert26033 : SearchTree := .node [(8, .node [])]
theorem tree26033 : Closed state26033 := by
  apply closeTree state26033 [] cert26033
  · simp
  · decide
def state26052 := stateFrom [22, 2, 15, 0] 8560768 273679620
def cert26052 : SearchTree := .node [(5, .node []), (9, .node []), (25, .node []), (27, .node [])]
theorem tree26052 : Closed state26052 := by
  apply closeTree state26052 [] cert26052
  · simp
  · decide
def state26070 := stateFrom [23, 2, 15, 0] 4366592 278921860
def cert26070 : SearchTree := .node [(6, .node []), (10, .node []), (24, .node [])]
theorem tree26070 : Closed state26070 := by
  apply closeTree state26070 [] cert26070
  · simp
  · decide
def state26085 := stateFrom [24, 2, 15, 0] 2269696 289407300
def cert26085 : SearchTree := .node [(11, .node [])]
theorem tree26085 : Closed state26085 := by
  apply closeTree state26085 [] cert26085
  · simp
  · decide
def state26100 := stateFrom [25, 2, 15, 0] 1221632 310378660
def cert26100 : SearchTree := .node [(12, .node []), (19, .node []), (22, .node [])]
theorem tree26100 : Closed state26100 := by
  apply closeTree state26100 [] cert26100
  · simp
  · decide
def state26120 := stateFrom [26, 2, 15, 0] 698368 352321620
def cert26120 : SearchTree := .node [(9, .node []), (21, .node [])]
theorem tree26120 : Closed state26120 := by
  apply closeTree state26120 [] cert26120
  · simp
  · decide
def state26137 := stateFrom [27, 2, 15, 0] 438272 436207660
def cert26137 : SearchTree := .node [(10, .node []), (14, .node []), (20, .node [])]
theorem tree26137 : Closed state26137 := by
  apply closeTree state26137 [] cert26137
  · simp
  · decide
def state26167 := stateFrom [11, 28, 2, 15, 0] 2269696 336070676
def cert26167 : SearchTree := .node [(19, .node [(9, .node [(1, .node []), (18, .node [])]), (21, .node [(12, .node []), (29, .node [])])])]
theorem tree26167 : Closed state26167 := by
  apply closeTree state26167 [] cert26167
  · simp
  · decide
def state26189 := stateFrom [28, 2, 15, 0] 172032 335544340
def cert26189 : SearchTree := .node [(9, .node []), (11, .hole 0), (12, .node []), (18, .node []), (19, .node []), (21, .node [])]
theorem tree26189 : Closed state26189 := by
  apply closeTree state26189 [state26167] cert26189
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree26167
  · decide
def state26209 := stateFrom [29, 2, 15, 0] 253952 939524110
def cert26209 : SearchTree := .node [(12, .node []), (18, .node []), (19, .node [])]
theorem tree26209 : Closed state26209 := by
  apply closeTree state26209 [] cert26209
  · simp
  · decide
def state26210 := stateFrom [2, 15, 0] 172032 268435460
def cert26210 : SearchTree := .node [(3, .node [(14, .node []), (19, .node []), (20, .node [])]), (4, .hole 0), (5, .node [(12, .node []), (18, .node []), (22, .node [])]), (6, .hole 1), (7, .hole 2), (8, .hole 3), (9, .hole 4), (10, .hole 5), (11, .hole 6), (12, .hole 7), (14, .hole 8), (16, .hole 9), (18, .hole 10), (20, .hole 11), (21, .hole 12), (22, .hole 13), (23, .hole 14), (24, .hole 15), (25, .hole 16), (26, .hole 17), (27, .hole 18), (28, .hole 19), (29, .hole 20)]
theorem tree26210 : Closed state26210 := by
  apply closeTree state26210 [state25776, state25817, state25834, state25851, state25865, state25886, state25909, state25929, state25948, state25981, state25999, state26019, state26033, state26052, state26070, state26085, state26100, state26120, state26137, state26189, state26209] cert26210
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree25776
    · exact tree25817
    · exact tree25834
    · exact tree25851
    · exact tree25865
    · exact tree25886
    · exact tree25909
    · exact tree25929
    · exact tree25948
    · exact tree25981
    · exact tree25999
    · exact tree26019
    · exact tree26033
    · exact tree26052
    · exact tree26070
    · exact tree26085
    · exact tree26100
    · exact tree26120
    · exact tree26137
    · exact tree26189
    · exact tree26209
  · decide
def state26255 := stateFrom [6, 3, 15, 0] 2396672 150995016
def cert26255 : SearchTree := .node []
theorem tree26255 : Closed state26255 := by
  apply closeTree state26255 [] cert26255
  · simp
  · decide
def state26271 := stateFrom [7, 3, 15, 0] 4493568 209715352
def cert26271 : SearchTree := .node [(19, .node []), (25, .node [])]
theorem tree26271 : Closed state26271 := by
  apply closeTree state26271 [] cert26271
  · simp
  · decide
def state26288 := stateFrom [8, 3, 15, 0] 8687744 171966760
def cert26288 : SearchTree := .node [(10, .node []), (20, .node []), (26, .node [])]
theorem tree26288 : Closed state26288 := by
  apply closeTree state26288 [] cert26288
  · simp
  · decide
def state26306 := stateFrom [10, 3, 15, 0] 33853472 143656072
def cert26306 : SearchTree := .node [(8, .node []), (22, .node []), (28, .node [])]
theorem tree26306 : Closed state26306 := by
  apply closeTree state26306 [] cert26306
  · simp
  · decide
def state26325 := stateFrom [13, 3, 15, 0] 268734468 135406600
def cert26325 : SearchTree := .node [(1, .node []), (5, .node []), (8, .node []), (25, .node [])]
theorem tree26325 : Closed state26325 := by
  apply closeTree state26325 [] cert26325
  · simp
  · decide
def state26341 := stateFrom [16, 3, 15, 0] 537169922 134438920
def cert26341 : SearchTree := .node [(4, .node [])]
theorem tree26341 : Closed state26341 := by
  apply closeTree state26341 [] cert26341
  · simp
  · decide
def state26362 := stateFrom [19, 3, 15, 0] 67407888 134825992
def cert26362 : SearchTree := .node [(1, .node []), (7, .node []), (23, .node [])]
theorem tree26362 : Closed state26362 := by
  apply closeTree state26362 [] cert26362
  · simp
  · decide
def state26373 := stateFrom [27, 3, 15, 0] 299008 150995016
def cert26373 : SearchTree := .node []
theorem tree26373 : Closed state26373 := by
  apply closeTree state26373 [] cert26373
  · simp
  · decide
def state26374 := stateFrom [3, 15, 0] 299008 134217736
def cert26374 : SearchTree := .node [(4, .node [(22, .node []), (23, .node [])]), (5, .node [(13, .node []), (17, .node []), (19, .node []), (23, .node [])]), (6, .hole 0), (7, .hole 1), (8, .hole 2), (10, .hole 3), (13, .hole 4), (16, .hole 5), (19, .hole 6), (27, .hole 7)]
theorem tree26374 : Closed state26374 := by
  apply closeTree state26374 [state26255, state26271, state26288, state26306, state26325, state26341, state26362, state26373] cert26374
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree26255
    · exact tree26271
    · exact tree26288
    · exact tree26306
    · exact tree26325
    · exact tree26341
    · exact tree26362
    · exact tree26373
  · decide
def state26417 := stateFrom [11, 5, 15, 0] 68191248 50858080
def cert26417 : SearchTree := .node [(1, .node []), (7, .node []), (9, .node []), (21, .node [])]
theorem tree26417 : Closed state26417 := by
  apply closeTree state26417 [] cert26417
  · simp
  · decide
def state26418 := stateFrom [5, 15, 0] 1082368 33554464
def cert26418 : SearchTree := .node [(6, .node [(14, .node []), (16, .node []), (26, .node [])]), (11, .hole 0)]
theorem tree26418 : Closed state26418 := by
  apply closeTree state26418 [state26417] cert26418
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree26417
  · decide
def state26465 := stateFrom [10, 6, 15, 0] 35684896 84935760
def cert26465 : SearchTree := .node [(1, .node []), (11, .node []), (19, .node []), (23, .node [])]
theorem tree26465 : Closed state26465 := by
  apply closeTree state26465 [] cert26465
  · simp
  · decide
def state26492 := stateFrom [13, 6, 15, 0] 270565892 25305280
def cert26492 : SearchTree := .node [(4, .node []), (22, .node [])]
theorem tree26492 : Closed state26492 := by
  apply closeTree state26492 [] cert26492
  · simp
  · decide
def state26513 := stateFrom [16, 6, 15, 0] 539001346 17908800
def cert26513 : SearchTree := .node [(5, .node []), (7, .node []), (11, .node []), (25, .node [])]
theorem tree26513 : Closed state26513 := by
  apply closeTree state26513 [] cert26513
  · simp
  · decide
def state26538 := stateFrom [19, 6, 15, 0] 69239312 17442880
def cert26538 : SearchTree := .node [(10, .node []), (28, .node [])]
theorem tree26538 : Closed state26538 := by
  apply closeTree state26538 [] cert26538
  · simp
  · decide
def state26550 := stateFrom [6, 15, 0] 2130432 16777280
def cert26550 : SearchTree := .node [(7, .node [(16, .node []), (28, .node [])]), (8, .node [(29, .node [])]), (10, .hole 0), (12, .node []), (13, .hole 1), (16, .hole 2), (18, .node []), (19, .hole 3), (24, .node [])]
theorem tree26550 : Closed state26550 := by
  apply closeTree state26550 [state26465, state26492, state26513, state26538] cert26550
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree26465
    · exact tree26492
    · exact tree26513
    · exact tree26538
  · decide
end E34C.Sorted30

namespace E34C.Sorted30
set_option maxRecDepth 10000
def state26634 := stateFrom [20, 10, 15, 0] 33587232 1049600
def cert26634 : SearchTree := .node [(1, .node []), (2, .node []), (3, .node []), (4, .node []), (6, .node []), (11, .node [])]
theorem tree26634 : Closed state26634 := by
  apply closeTree state26634 [] cert26634
  · simp
  · decide
def state26635 := stateFrom [10, 15, 0] 33587232 1049600
def cert26635 : SearchTree := .node [(11, .node [(6, .node []), (16, .node [])]), (20, .hole 0)]
theorem tree26635 : Closed state26635 := by
  apply closeTree state26635 [state26634] cert26635
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree26634
  · decide
def state26636 := stateFrom [15, 0] 32768 0
def cert26636 : SearchTree := .node [(1, .hole 0), (2, .hole 1), (3, .hole 2), (5, .hole 3), (6, .hole 4), (10, .hole 5)]
theorem tree26636 : Closed state26636 := by
  apply closeTree state26636 [state25726, state26210, state26374, state26418, state26550, state26635] cert26636
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree25726
    · exact tree26210
    · exact tree26374
    · exact tree26418
    · exact tree26550
    · exact tree26635
  · decide
def state26637 := stateFrom [0] 0 0
def cert26637 : SearchTree := .node [(1, .hole 0), (2, .hole 1), (3, .hole 2), (5, .hole 3), (6, .hole 4), (10, .hole 5), (15, .hole 6)]
theorem tree26637 : Closed state26637 := by
  apply closeTree state26637 [state6589, state12759, state16625, state19316, state22958, state25250, state26636] cert26637
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree6589
    · exact tree12759
    · exact tree16625
    · exact tree19316
    · exact tree22958
    · exact tree25250
    · exact tree26636
  · decide
end E34C.Sorted30
