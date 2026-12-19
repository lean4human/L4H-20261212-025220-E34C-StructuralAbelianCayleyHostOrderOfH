import Sorted16x2Compact20Bundle

namespace E34C.Sorted16x2
set_option maxRecDepth 10000
def state13456 := stateFrom [13, 10, 9, 8, 4, 0] 4026531900 123742018
def cert13456 : SearchTree := .node [(28, .node []), (29, .node []), (30, .node []), (31, .node [])]
theorem tree13456 : Closed state13456 := by
  apply closeTree state13456 [] cert13456
  · simp
  · decide
def state13461 := stateFrom [10, 9, 8, 4, 0] 4026531900 121636674
def cert13461 : SearchTree := .node [(12, .node [(28, .node []), (29, .node []), (30, .node []), (31, .node [])]), (13, .hole 0)]
theorem tree13461 : Closed state13461 := by
  apply closeTree state13461 [state13456] cert13461
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree13456
  · decide
def state13482 := stateFrom [9, 8, 4, 0] 805306416 50332418
def cert13482 : SearchTree := .node [(2, .node []), (10, .hole 0), (12, .node []), (13, .node [(25, .node [])]), (24, .node []), (25, .node [])]
theorem tree13482 : Closed state13482 := by
  apply closeTree state13482 [state13461] cert13482
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree13461
  · decide
def state13534 := stateFrom [13, 8, 4, 0] 301990416 555753760
def cert13534 : SearchTree := .node [(1, .node [(17, .node [])]), (10, .node []), (12, .node []), (17, .node [])]
theorem tree13534 : Closed state13534 := by
  apply closeTree state13534 [] cert13534
  · simp
  · decide
def state13560 := stateFrom [14, 8, 4, 0] 272630800 84164928
def cert13560 : SearchTree := .node [(12, .node []), (18, .node [(30, .node [])]), (24, .node []), (30, .node [])]
theorem tree13560 : Closed state13560 := by
  apply closeTree state13560 [] cert13560
  · simp
  · decide
def state13572 := stateFrom [16, 8, 4, 0] 269488144 16843008
def cert13572 : SearchTree := .node [(1, .node []), (2, .node []), (13, .node []), (14, .node [])]
theorem tree13572 : Closed state13572 := by
  apply closeTree state13572 [] cert13572
  · simp
  · decide
def state13612 := stateFrom [20, 8, 4, 0] 268501008 17830144
def cert13612 : SearchTree := .node [(1, .node [(24, .node [])]), (2, .node [(24, .node [])]), (9, .node [(24, .node [])]), (14, .node []), (24, .node [])]
theorem tree13612 : Closed state13612 := by
  apply closeTree state13612 [] cert13612
  · simp
  · decide
def state13624 := stateFrom [24, 8, 4, 0] 269488144 16843008
def cert13624 : SearchTree := .node [(1, .node []), (2, .node []), (9, .node []), (10, .node [])]
theorem tree13624 : Closed state13624 := by
  apply closeTree state13624 [] cert13624
  · simp
  · decide
def state13625 := stateFrom [8, 4, 0] 268435472 16777472
def cert13625 : SearchTree := .node [(9, .hole 0), (10, .node [(9, .node []), (11, .node []), (13, .node []), (14, .node []), (24, .node [])]), (13, .hole 1), (14, .hole 2), (16, .hole 3), (20, .hole 4), (24, .hole 5)]
theorem tree13625 : Closed state13625 := by
  apply closeTree state13625 [state13482, state13534, state13560, state13572, state13612, state13624] cert13625
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree13482
    · exact tree13534
    · exact tree13560
    · exact tree13572
    · exact tree13612
    · exact tree13624
  · decide
def state13689 := stateFrom [14, 9, 4, 0] 809501744 168051328
def cert13689 : SearchTree := .node [(19, .node []), (24, .node []), (31, .node [])]
theorem tree13689 : Closed state13689 := by
  apply closeTree state13689 [] cert13689
  · simp
  · decide
def state13736 := stateFrom [16, 9, 4, 0] 806359088 33620480
def cert13736 : SearchTree := .node [(13, .node [(17, .node []), (21, .node [])]), (17, .node [(21, .node [])]), (21, .node [])]
theorem tree13736 : Closed state13736 := by
  apply closeTree state13736 [] cert13736
  · simp
  · decide
def state13744 := stateFrom [17, 9, 4, 0] 807411760 50463488
def cert13744 : SearchTree := .node [(12, .node []), (20, .node [])]
theorem tree13744 : Closed state13744 := by
  apply closeTree state13744 [] cert13744
  · simp
  · decide
def state13769 := stateFrom [20, 9, 4, 0] 805371952 36712960
def cert13769 : SearchTree := .node [(17, .node [(25, .node [])]), (24, .node [(25, .node [])]), (25, .node [])]
theorem tree13769 : Closed state13769 := by
  apply closeTree state13769 [] cert13769
  · simp
  · decide
def state13791 := stateFrom [21, 9, 4, 0] 805437488 36712960
def cert13791 : SearchTree := .node [(13, .node []), (24, .node [(25, .node [])]), (25, .node [])]
theorem tree13791 : Closed state13791 := by
  apply closeTree state13791 [] cert13791
  · simp
  · decide
def state13810 := stateFrom [24, 9, 4, 0] 806359088 50463488
def cert13810 : SearchTree := .node [(21, .node [(25, .node [])]), (25, .node [])]
theorem tree13810 : Closed state13810 := by
  apply closeTree state13810 [] cert13810
  · simp
  · decide
def state13828 := stateFrom [25, 9, 4, 0] 807411760 33620480
def cert13828 : SearchTree := .node [(12, .node []), (20, .node [(24, .node [])]), (24, .node [])]
theorem tree13828 : Closed state13828 := by
  apply closeTree state13828 [] cert13828
  · simp
  · decide
def state13829 := stateFrom [9, 4, 0] 805306416 33554944
def cert13829 : SearchTree := .node [(10, .node [(7, .node [(11, .node [(28, .node [])])]), (11, .node []), (12, .node []), (15, .node [])]), (14, .hole 0), (16, .hole 1), (17, .hole 2), (20, .hole 3), (21, .hole 4), (24, .hole 5), (25, .hole 6)]
theorem tree13829 : Closed state13829 := by
  apply closeTree state13829 [state13689, state13736, state13744, state13769, state13791, state13810, state13828] cert13829
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree13689
    · exact tree13736
    · exact tree13744
    · exact tree13769
    · exact tree13791
    · exact tree13810
    · exact tree13828
  · decide
def state13894 := stateFrom [16, 11, 10, 4, 0] 469762256 13704194
def cert13894 : SearchTree := .node []
theorem tree13894 : Closed state13894 := by
  apply closeTree state13894 [] cert13894
  · simp
  · decide
def state13900 := stateFrom [17, 11, 10, 4, 0] 469762256 14822402
def cert13900 : SearchTree := .node []
theorem tree13900 : Closed state13900 := by
  apply closeTree state13900 [] cert13900
  · simp
  · decide
def state13908 := stateFrom [11, 10, 4, 0] 469762256 12585986
def cert13908 : SearchTree := .node [(5, .node [(9, .node [])]), (9, .node [(13, .node [])]), (12, .node []), (13, .node []), (14, .node []), (15, .node []), (16, .hole 0), (17, .hole 1)]
theorem tree13908 : Closed state13908 := by
  apply closeTree state13908 [state13894, state13900] cert13908
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree13894
    · exact tree13900
  · decide
def state13974 := stateFrom [15, 10, 4, 0] 343935056 541623328
def cert13974 : SearchTree := .node [(1, .node []), (14, .node []), (21, .node []), (24, .node [])]
theorem tree13974 : Closed state13974 := by
  apply closeTree state13974 [] cert13974
  · simp
  · decide
def state14018 := stateFrom [20, 10, 4, 0] 335609936 5248000
def cert14018 : SearchTree := .node [(2, .node []), (3, .node []), (5, .node []), (14, .node [(18, .node [])]), (18, .node []), (24, .node [])]
theorem tree14018 : Closed state14018 := by
  apply closeTree state14018 [] cert14018
  · simp
  · decide
def state14038 := stateFrom [22, 10, 4, 0] 335822928 5248000
def cert14038 : SearchTree := .node [(1, .node []), (16, .node []), (24, .node [])]
theorem tree14038 : Closed state14038 := by
  apply closeTree state14038 [] cert14038
  · simp
  · decide
end E34C.Sorted16x2

namespace E34C.Sorted16x2
set_option maxRecDepth 10000
def state14095 := stateFrom [30, 10, 4, 0] 335544400 1078989828
def cert14095 : SearchTree := .node [(2, .node [(16, .node [])]), (5, .node []), (13, .node []), (14, .node []), (16, .node []), (24, .node [])]
theorem tree14095 : Closed state14095 := by
  apply closeTree state14095 [] cert14095
  · simp
  · decide
def state14096 := stateFrom [10, 4, 0] 335544400 4195328
def cert14096 : SearchTree := .node [(11, .hole 0), (12, .node [(16, .node []), (18, .node [])]), (13, .node [(7, .node []), (19, .node [])]), (15, .hole 1), (20, .hole 2), (22, .hole 3), (24, .node [(22, .node [])]), (30, .hole 4)]
theorem tree14096 : Closed state14096 := by
  apply closeTree state14096 [state13908, state13974, state14018, state14038, state14095] cert14096
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree13908
    · exact tree13974
    · exact tree14018
    · exact tree14038
    · exact tree14095
  · decide
def state14164 := stateFrom [17, 13, 12, 4, 0] 855638832 3289090
def cert14164 : SearchTree := .node [(20, .node []), (21, .node [])]
theorem tree14164 : Closed state14164 := by
  apply closeTree state14164 [] cert14164
  · simp
  · decide
def state14165 := stateFrom [20, 13, 12, 4, 0] 318767888 3223554
def cert14165 : SearchTree := .node []
theorem tree14165 : Closed state14165 := by
  apply closeTree state14165 [] cert14165
  · simp
  · decide
def state14166 := stateFrom [21, 13, 12, 4, 0] 318767888 3289090
def cert14166 : SearchTree := .node []
theorem tree14166 : Closed state14166 := by
  apply closeTree state14166 [] cert14166
  · simp
  · decide
def state14167 := stateFrom [13, 12, 4, 0] 318767888 3158018
def cert14167 : SearchTree := .node [(5, .node [(20, .node [(25, .node [])]), (21, .node [(24, .node [])])]), (16, .node [(20, .node []), (21, .node [])]), (17, .hole 0), (20, .hole 1), (21, .hole 2)]
theorem tree14167 : Closed state14167 := by
  apply closeTree state14167 [state14164, state14165, state14166] cert14167
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree14164
    · exact tree14165
    · exact tree14166
  · decide
def state14177 := stateFrom [12, 4, 0] 285212944 1052672
def cert14177 : SearchTree := .node [(13, .hole 0), (14, .node [(18, .node []), (20, .node [])])]
theorem tree14177 : Closed state14177 := by
  apply closeTree state14177 [state14167] cert14177
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree14167
  · decide
def state14241 := stateFrom [21, 13, 4, 0] 302121488 18882816
def cert14241 : SearchTree := .node [(1, .node []), (12, .node [(16, .node [])]), (16, .node [(20, .node [])]), (20, .node [])]
theorem tree14241 : Closed state14241 := by
  apply closeTree state14241 [] cert14241
  · simp
  · decide
def state14263 := stateFrom [24, 13, 4, 0] 303043088 18882816
def cert14263 : SearchTree := .node [(1, .node [(17, .node [])]), (17, .node [])]
theorem tree14263 : Closed state14263 := by
  apply closeTree state14263 [] cert14263
  · simp
  · decide
def state14349 := stateFrom [6, 29, 13, 4, 0] 444598928 1679892580
def cert14349 : SearchTree := .node []
theorem tree14349 : Closed state14349 := by
  apply closeTree state14349 [] cert14349
  · simp
  · decide
def state14366 := stateFrom [10, 29, 13, 4, 0] 2450031128 610346080
def cert14366 : SearchTree := .node [(14, .node [])]
theorem tree14366 : Closed state14366 := by
  apply closeTree state14366 [] cert14366
  · simp
  · decide
def state14368 := stateFrom [12, 29, 13, 4, 0] 302121490 556871968
def cert14368 : SearchTree := .node []
theorem tree14368 : Closed state14368 := by
  apply closeTree state14368 [] cert14368
  · simp
  · decide
def state14375 := stateFrom [14, 29, 13, 4, 0] 2450031128 543515680
def cert14375 : SearchTree := .node []
theorem tree14375 : Closed state14375 := by
  apply closeTree state14375 [] cert14375
  · simp
  · decide
def state14389 := stateFrom [17, 29, 13, 4, 0] 303043088 539172896
def cert14389 : SearchTree := .node [(21, .node [])]
theorem tree14389 : Closed state14389 := by
  apply closeTree state14389 [] cert14389
  · simp
  · decide
def state14399 := stateFrom [20, 29, 13, 4, 0] 301990416 540094496
def cert14399 : SearchTree := .node [(21, .node [])]
theorem tree14399 : Closed state14399 := by
  apply closeTree state14399 [] cert14399
  · simp
  · decide
def state14400 := stateFrom [21, 29, 13, 4, 0] 318767888 539172896
def cert14400 : SearchTree := .node []
theorem tree14400 : Closed state14400 := by
  apply closeTree state14400 [] cert14400
  · simp
  · decide
def state14401 := stateFrom [29, 13, 4, 0] 301990416 539041824
def cert14401 : SearchTree := .node [(1, .node [(5, .node []), (21, .node [])]), (2, .node [(6, .node [])]), (5, .node [(17, .node []), (20, .node [])]), (6, .hole 0), (10, .hole 1), (12, .hole 2), (14, .hole 3), (17, .hole 4), (20, .hole 5), (21, .hole 6)]
theorem tree14401 : Closed state14401 := by
  apply closeTree state14401 [state14349, state14366, state14368, state14375, state14389, state14399, state14400] cert14401
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree14349
    · exact tree14366
    · exact tree14368
    · exact tree14375
    · exact tree14389
    · exact tree14399
    · exact tree14400
  · decide
def state14402 := stateFrom [13, 4, 0] 301990416 2105344
def cert14402 : SearchTree := .node [(14, .node [(7, .node []), (20, .node []), (23, .node [])]), (16, .node [(1, .node []), (17, .node [])]), (21, .hole 0), (24, .hole 1), (29, .hole 2)]
theorem tree14402 : Closed state14402 := by
  apply closeTree state14402 [state14241, state14263, state14401] cert14402
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree14241
    · exact tree14263
    · exact tree14401
  · decide
def state14479 := stateFrom [20, 14, 4, 0] 272696336 68440128
def cert14479 : SearchTree := .node [(5, .node []), (15, .node []), (18, .node []), (24, .node []), (30, .node [])]
theorem tree14479 : Closed state14479 := by
  apply closeTree state14479 [] cert14479
  · simp
  · decide
def state14520 := stateFrom [26, 14, 4, 0] 272630800 68440128
def cert14520 : SearchTree := .node [(5, .node []), (13, .node []), (16, .node [(18, .node [])]), (18, .node []), (24, .node []), (30, .node [])]
theorem tree14520 : Closed state14520 := by
  apply closeTree state14520 [] cert14520
  · simp
  · decide
def state14586 := stateFrom [6, 24, 20, 30, 14, 4, 0] 339739728 1091916036
def cert14586 : SearchTree := .node [(7, .node []), (12, .node []), (23, .node [])]
theorem tree14586 : Closed state14586 := by
  apply closeTree state14586 [] cert14586
  · simp
  · decide
def state14600 := stateFrom [17, 24, 20, 30, 14, 4, 0] 339870800 3812487980
def cert14600 : SearchTree := .node [(11, .node [(27, .node [(1, .node [])])]), (13, .node []), (27, .node [])]
theorem tree14600 : Closed state14600 := by
  apply closeTree state14600 [] cert14600
  · simp
  · decide
def state14625 := stateFrom [22, 24, 20, 30, 14, 4, 0] 339739728 1091916036
def cert14625 : SearchTree := .node [(7, .node []), (12, .node []), (23, .node [])]
theorem tree14625 : Closed state14625 := by
  apply closeTree state14625 [] cert14625
  · simp
  · decide
def state14629 := stateFrom [24, 20, 30, 14, 4, 0] 339739728 1091916036
def cert14629 : SearchTree := .node [(1, .node [(11, .node [(27, .node [(17, .node [])])]), (27, .node []), (29, .node [])]), (6, .hole 0), (17, .hole 1), (22, .hole 2)]
theorem tree14629 : Closed state14629 := by
  apply closeTree state14629 [state14586, state14600, state14625] cert14629
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree14586
    · exact tree14600
    · exact tree14625
  · decide
def state14630 := stateFrom [20, 30, 14, 4, 0] 339739728 1075138564
def cert14630 : SearchTree := .node [(24, .hole 0)]
theorem tree14630 : Closed state14630 := by
  apply closeTree state14630 [state14629] cert14630
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree14629
  · decide
def state14632 := stateFrom [30, 14, 4, 0] 339739728 1074085892
def cert14632 : SearchTree := .node [(2, .node []), (7, .node []), (15, .node []), (18, .node []), (20, .hole 0), (24, .node [])]
theorem tree14632 : Closed state14632 := by
  apply closeTree state14632 [state14630] cert14632
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree14630
  · decide
def state14633 := stateFrom [14, 4, 0] 272630800 278528
def cert14633 : SearchTree := .node [(15, .node [(5, .node []), (18, .node []), (19, .node []), (24, .node []), (25, .node [])]), (16, .node [(6, .node [])]), (20, .hole 0), (26, .hole 1), (30, .hole 2)]
theorem tree14633 : Closed state14633 := by
  apply closeTree state14633 [state14479, state14520, state14632] cert14633
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree14479
    · exact tree14520
    · exact tree14632
  · decide
def state14671 := stateFrom [20, 4, 0] 268501008 1052672
def cert14671 : SearchTree := .node []
theorem tree14671 : Closed state14671 := by
  apply closeTree state14671 [] cert14671
  · simp
  · decide
def state14672 := stateFrom [24, 4, 0] 269488144 16777472
def cert14672 : SearchTree := .node []
theorem tree14672 : Closed state14672 := by
  apply closeTree state14672 [] cert14672
  · simp
  · decide
end E34C.Sorted16x2
