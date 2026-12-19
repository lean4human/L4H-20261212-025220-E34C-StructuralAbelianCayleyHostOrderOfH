import Sorted34Compact68Bundle

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state42270 := stateFrom [25, 20, 2, 0] 4303685636 571490848
def cert42270 : SearchTree := .node [(7, .node [(9, .node [(16, .node [(29, .node [])]), (21, .node [(10, .node [])])])]), (9, .node []), (14, .node []), (22, .hole 0)]
theorem tree42270 : Closed state42270 := by
  apply closeTree state42270 [state42265] cert42270
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree42265
  · decide
def state42298 := stateFrom [26, 20, 2, 0] 4312073220 336609600
def cert42298 : SearchTree := .node [(8, .node []), (22, .node []), (23, .node [])]
theorem tree42298 : Closed state42298 := by
  apply closeTree state42298 [] cert42298
  · simp
  · decide
def state42359 := stateFrom [27, 20, 2, 0] 4328849924 135282816
def cert42359 : SearchTree := .node [(1, .node []), (3, .node []), (19, .node []), (22, .node []), (29, .node [(31, .node [])]), (31, .node [])]
theorem tree42359 : Closed state42359 := by
  apply closeTree state42359 [] cert42359
  · simp
  · decide
def state42387 := stateFrom [29, 20, 2, 0] 4429512836 571490848
def cert42387 : SearchTree := .node [(13, .node []), (22, .node []), (31, .node [])]
theorem tree42387 : Closed state42387 := by
  apply closeTree state42387 [] cert42387
  · simp
  · decide
def state42446 := stateFrom [30, 20, 2, 0] 4563730500 1091585040
def cert42446 : SearchTree := .node [(12, .node [(14, .node [])]), (14, .node [(22, .node [])]), (22, .node [])]
theorem tree42446 : Closed state42446 := by
  apply closeTree state42446 [] cert42446
  · simp
  · decide
def state42489 := stateFrom [15, 31, 20, 2, 0] 4832165924 2159601672
def cert42489 : SearchTree := .node [(22, .node [(16, .node [])])]
theorem tree42489 : Closed state42489 := by
  apply closeTree state42489 [] cert42489
  · simp
  · decide
def state42501 := stateFrom [33, 31, 20, 2, 0] 4834271268 10746873866
def cert42501 : SearchTree := .node []
theorem tree42501 : Closed state42501 := by
  apply closeTree state42501 [] cert42501
  · simp
  · decide
def state42502 := stateFrom [31, 20, 2, 0] 4832165924 2156939272
def cert42502 : SearchTree := .node [(13, .node [(15, .node [(16, .node [])]), (22, .node [(16, .node [(23, .node [])])])]), (15, .hole 0), (22, .node []), (26, .node []), (33, .hole 1)]
theorem tree42502 : Closed state42502 := by
  apply closeTree state42502 [state42489, state42501] cert42502
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree42489
    · exact tree42501
  · decide
def state42557 := stateFrom [23, 33, 20, 2, 0] 6459556876 8601495554
def cert42557 : SearchTree := .node []
theorem tree42557 : Closed state42557 := by
  apply closeTree state42557 [] cert42557
  · simp
  · decide
def state42562 := stateFrom [30, 33, 20, 2, 0] 6459556876 9935282258
def cert42562 : SearchTree := .node []
theorem tree42562 : Closed state42562 := by
  apply closeTree state42562 [] cert42562
  · simp
  · decide
def state42563 := stateFrom [33, 20, 2, 0] 6442778636 8593104898
def cert42563 : SearchTree := .node [(1, .node []), (15, .node [(17, .node [(16, .node [(21, .node [])]), (32, .node [])])]), (17, .node []), (22, .node []), (23, .hole 0), (30, .hole 1)]
theorem tree42563 : Closed state42563 := by
  apply closeTree state42563 [state42557, state42562] cert42563
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree42557
    · exact tree42562
  · decide
def state42564 := stateFrom [20, 2, 0] 4295294980 1064960
def cert42564 : SearchTree := .node [(21, .hole 0), (23, .hole 1), (24, .node [(5, .node []), (8, .node []), (21, .node []), (26, .node [])]), (25, .hole 2), (26, .hole 3), (27, .hole 4), (29, .hole 5), (30, .hole 6), (31, .hole 7), (33, .hole 8)]
theorem tree42564 : Closed state42564 := by
  apply closeTree state42564 [state42127, state42175, state42270, state42298, state42359, state42387, state42446, state42502, state42563] cert42564
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree42127
    · exact tree42175
    · exact tree42270
    · exact tree42298
    · exact tree42359
    · exact tree42387
    · exact tree42446
    · exact tree42502
    · exact tree42563
  · decide
def state42590 := stateFrom [5, 3, 22, 21, 2, 0] 4297048068 11280592938
def cert42590 : SearchTree := .node [(14, .node [(33, .node [])]), (15, .node [(13, .node []), (31, .node []), (33, .node [])]), (32, .node [(30, .node [])])]
theorem tree42590 : Closed state42590 := by
  apply closeTree state42590 [] cert42590
  · simp
  · decide
def state42597 := stateFrom [3, 22, 21, 2, 0] 4296916996 10743721994
def cert42597 : SearchTree := .node [(5, .hole 0)]
theorem tree42597 : Closed state42597 := by
  apply closeTree state42597 [state42590] cert42597
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree42590
  · decide
def state42630 := stateFrom [22, 21, 2, 0] 4296589316 8596238338
def cert42630 : SearchTree := .node [(3, .hole 0), (5, .node [(7, .node [])]), (6, .node []), (7, .node []), (18, .node [])]
theorem tree42630 : Closed state42630 := by
  apply closeTree state42630 [state42597] cert42630
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree42597
  · decide
def state42671 := stateFrom [24, 21, 2, 0] 4299722756 2166367240
def cert42671 : SearchTree := .node [(5, .node []), (6, .node []), (7, .node []), (9, .node [(26, .node [])]), (23, .node []), (26, .node []), (33, .node [])]
theorem tree42671 : Closed state42671 := by
  apply closeTree state42671 [] cert42671
  · simp
  · decide
def state42750 := stateFrom [26, 21, 2, 0] 4312302596 606085408
def cert42750 : SearchTree := .node [(6, .node []), (7, .node []), (9, .node [(11, .node [])]), (11, .node [])]
theorem tree42750 : Closed state42750 := by
  apply closeTree state42750 [] cert42750
  · simp
  · decide
def state42784 := stateFrom [27, 21, 2, 0] 4329079300 404758720
def cert42784 : SearchTree := .node [(10, .node []), (12, .node []), (18, .node []), (23, .node []), (24, .node []), (30, .node [])]
theorem tree42784 : Closed state42784 := by
  apply closeTree state42784 [] cert42784
  · simp
  · decide
def state42823 := stateFrom [28, 21, 2, 0] 4362633476 404758720
def cert42823 : SearchTree := .node [(11, .node []), (13, .node [(30, .node [])]), (23, .node []), (29, .node []), (30, .node [])]
theorem tree42823 : Closed state42823 := by
  apply closeTree state42823 [] cert42823
  · simp
  · decide
def state42865 := stateFrom [31, 29, 21, 2, 0] 4446520452 2753569064
def cert42865 : SearchTree := .node []
theorem tree42865 : Closed state42865 := by
  apply closeTree state42865 [] cert42865
  · simp
  · decide
def state42867 := stateFrom [29, 21, 2, 0] 4429742212 606085408
def cert42867 : SearchTree := .node [(6, .node []), (12, .node []), (14, .node [(31, .node [])]), (22, .node []), (23, .node []), (25, .node []), (28, .node []), (31, .hole 0)]
theorem tree42867 : Closed state42867 := by
  apply closeTree state42867 [state42865] cert42867
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree42865
  · decide
def state42901 := stateFrom [30, 21, 2, 0] 4563959876 1109402128
def cert42901 : SearchTree := .node [(11, .node []), (13, .node []), (23, .node []), (24, .node []), (27, .node [])]
theorem tree42901 : Closed state42901 := by
  apply closeTree state42901 [] cert42901
  · simp
  · decide
def state42956 := stateFrom [16, 31, 21, 2, 0] 4832395300 2167759880
def cert42956 : SearchTree := .node [(33, .node [])]
theorem tree42956 : Closed state42956 := by
  apply closeTree state42956 [] cert42956
  · simp
  · decide
def state42966 := stateFrom [26, 31, 21, 2, 0] 4832395300 2233476360
def cert42966 : SearchTree := .node []
theorem tree42966 : Closed state42966 := by
  apply closeTree state42966 [] cert42966
  · simp
  · decide
def state42968 := stateFrom [27, 31, 21, 2, 0] 6174572660 2334140040
def cert42968 : SearchTree := .node []
theorem tree42968 : Closed state42968 := by
  apply closeTree state42968 [] cert42968
  · simp
  · decide
def state42970 := stateFrom [33, 31, 21, 2, 0] 4836593700 10756301834
def cert42970 : SearchTree := .node []
theorem tree42970 : Closed state42970 := by
  apply closeTree state42970 [] cert42970
  · simp
  · decide
end E34C.Sorted34

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state42971 := stateFrom [31, 21, 2, 0] 4832395300 2166367240
def cert42971 : SearchTree := .node [(6, .node []), (9, .node [(26, .node [(5, .node []), (22, .node [])])]), (14, .node [(16, .node [])]), (16, .hole 0), (23, .node []), (26, .hole 1), (27, .hole 2), (33, .hole 3)]
theorem tree42971 : Closed state42971 := by
  apply closeTree state42971 [state42956, state42966, state42968, state42970] cert42971
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree42956
    · exact tree42966
    · exact tree42968
    · exact tree42970
  · decide
def state43016 := stateFrom [33, 21, 2, 0] 6443008012 8596238338
def cert43016 : SearchTree := .node [(1, .node [(18, .node [])]), (16, .node []), (18, .node []), (27, .node []), (30, .node [])]
theorem tree43016 : Closed state43016 := by
  apply closeTree state43016 [] cert43016
  · simp
  · decide
def state43017 := stateFrom [21, 2, 0] 4295524356 2105344
def cert43017 : SearchTree := .node [(22, .hole 0), (24, .hole 1), (25, .node [(6, .node []), (10, .node [(27, .node [])]), (14, .node []), (27, .node [])]), (26, .hole 2), (27, .hole 3), (28, .hole 4), (29, .hole 5), (30, .hole 6), (31, .hole 7), (33, .hole 8)]
theorem tree43017 : Closed state43017 := by
  apply closeTree state43017 [state42630, state42671, state42750, state42784, state42823, state42867, state42901, state42971, state43016] cert43017
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree42630
    · exact tree42671
    · exact tree42750
    · exact tree42784
    · exact tree42823
    · exact tree42867
    · exact tree42901
    · exact tree42971
    · exact tree43016
  · decide
def state43101 := stateFrom [25, 22, 2, 0] 4304422916 2185237000
def cert43101 : SearchTree := .node [(1, .node []), (5, .node []), (8, .node []), (24, .node []), (27, .node []), (33, .node [])]
theorem tree43101 : Closed state43101 := by
  apply closeTree state43101 [] cert43101
  · simp
  · decide
def state43163 := stateFrom [26, 22, 2, 0] 4312810500 1145049360
def cert43163 : SearchTree := .node [(6, .node [(8, .node [(14, .node [])])]), (7, .node []), (8, .node [])]
theorem tree43163 : Closed state43163 := by
  apply closeTree state43163 [] cert43163
  · simp
  · decide
def state43195 := stateFrom [27, 22, 2, 0] 4329587204 675287200
def cert43195 : SearchTree := .node [(6, .node []), (13, .node []), (18, .node []), (31, .node [])]
theorem tree43195 : Closed state43195 := by
  apply closeTree state43195 [] cert43195
  · simp
  · decide
def state43248 := stateFrom [30, 28, 22, 2, 0] 4363141380 1346375760
def cert43248 : SearchTree := .node []
theorem tree43248 : Closed state43248 := by
  apply closeTree state43248 [] cert43248
  · simp
  · decide
def state43250 := stateFrom [28, 22, 2, 0] 4363141380 272633920
def cert43250 : SearchTree := .node [(1, .node []), (5, .node []), (9, .node []), (18, .node []), (19, .node []), (21, .node []), (24, .node []), (25, .node []), (30, .hole 0)]
theorem tree43250 : Closed state43250 := by
  apply closeTree state43250 [state43248] cert43250
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree43248
  · decide
def state43272 := stateFrom [30, 22, 2, 0] 4564467780 1145049360
def cert43272 : SearchTree := .node [(9, .node []), (24, .node [])]
theorem tree43272 : Closed state43272 := by
  apply closeTree state43272 [] cert43272
  · simp
  · decide
def state43308 := stateFrom [24, 17, 31, 22, 2, 0] 4967121060 2202703368
def cert43308 : SearchTree := .node [(5, .node [(25, .node [])]), (14, .node [(21, .node []), (28, .node [])]), (32, .node [(18, .node []), (25, .node [])])]
theorem tree43308 : Closed state43308 := by
  apply closeTree state43308 [] cert43308
  · simp
  · decide
def state43312 := stateFrom [17, 31, 22, 2, 0] 4832903204 2185925128
def cert43312 : SearchTree := .node [(24, .hole 0)]
theorem tree43312 : Closed state43312 := by
  apply closeTree state43312 [state43308] cert43312
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree43308
  · decide
def state43325 := stateFrom [31, 22, 2, 0] 4832903204 2185237000
def cert43325 : SearchTree := .node [(15, .node []), (17, .hole 0), (24, .node []), (26, .node []), (27, .node []), (33, .node [])]
theorem tree43325 : Closed state43325 := by
  apply closeTree state43325 [state43312] cert43325
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree43312
  · decide
def state43368 := stateFrom [33, 22, 2, 0] 6443515916 8602523650
def cert43368 : SearchTree := .node [(1, .node []), (8, .node []), (13, .node []), (19, .node []), (24, .node []), (27, .node []), (30, .node [])]
theorem tree43368 : Closed state43368 := by
  apply closeTree state43368 [] cert43368
  · simp
  · decide
def state43369 := stateFrom [22, 2, 0] 4296032260 4198400
def cert43369 : SearchTree := .node [(23, .node [(3, .node [(5, .node [])]), (5, .node []), (8, .node []), (9, .node [])]), (25, .hole 0), (26, .hole 1), (27, .hole 2), (28, .hole 3), (30, .hole 4), (31, .hole 5), (33, .hole 6)]
theorem tree43369 : Closed state43369 := by
  apply closeTree state43369 [state43101, state43163, state43195, state43250, state43272, state43325, state43368] cert43369
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree43101
    · exact tree43163
    · exact tree43195
    · exact tree43250
    · exact tree43272
    · exact tree43325
    · exact tree43368
  · decide
def state43449 := stateFrom [26, 23, 2, 0] 4313850884 2222983432
def cert43449 : SearchTree := .node [(1, .node []), (5, .node []), (25, .node []), (28, .node [])]
theorem tree43449 : Closed state43449 := by
  apply closeTree state43449 [] cert43449
  · simp
  · decide
def state43495 := stateFrom [8, 27, 23, 2, 0] 4331184644 1551894992
def cert43495 : SearchTree := .node [(10, .node [(13, .node [(30, .node [])])])]
theorem tree43495 : Closed state43495 := by
  apply closeTree state43495 [] cert43495
  · simp
  · decide
def state43510 := stateFrom [18, 27, 23, 2, 0] 4867498532 1216678032
def cert43510 : SearchTree := .node []
theorem tree43510 : Closed state43510 := by
  apply closeTree state43510 [] cert43510
  · simp
  · decide
def state43515 := stateFrom [29, 27, 23, 2, 0] 4599063108 1753221296
def cert43515 : SearchTree := .node []
theorem tree43515 : Closed state43515 := by
  apply closeTree state43515 [] cert43515
  · simp
  · decide
def state43517 := stateFrom [27, 23, 2, 0] 4330627588 1216350352
def cert43517 : SearchTree := .node [(6, .node [(8, .node [(13, .node [(28, .node []), (30, .node [])])])]), (7, .node []), (8, .hole 0), (10, .node []), (14, .node []), (18, .hole 1), (29, .hole 2)]
theorem tree43517 : Closed state43517 := by
  apply closeTree state43517 [state43495, state43510, state43515] cert43517
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree43495
    · exact tree43510
    · exact tree43515
  · decide
def state43541 := stateFrom [28, 23, 2, 0] 4364181764 813697120
def cert43541 : SearchTree := .node [(7, .node []), (19, .node []), (20, .node []), (25, .node []), (30, .node [])]
theorem tree43541 : Closed state43541 := by
  apply closeTree state43541 [] cert43541
  · simp
  · decide
def state43591 := stateFrom [30, 29, 23, 2, 0] 13021225094 1887438960
def cert43591 : SearchTree := .node []
theorem tree43591 : Closed state43591 := by
  apply closeTree state43591 [] cert43591
  · simp
  · decide
def state43593 := stateFrom [31, 29, 23, 2, 0] 4498399620 2961180776
def cert43593 : SearchTree := .node []
theorem tree43593 : Closed state43593 := by
  apply closeTree state43593 [] cert43593
  · simp
  · decide
def state43595 := stateFrom [29, 23, 2, 0] 4431290500 813697120
def cert43595 : SearchTree := .node [(8, .node [(10, .node [(19, .node []), (32, .node [])])]), (10, .node []), (16, .node []), (22, .node []), (25, .node []), (30, .hole 0), (31, .hole 1)]
theorem tree43595 : Closed state43595 := by
  apply closeTree state43595 [state43591, state43593] cert43595
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree43591
    · exact tree43593
  · decide
end E34C.Sorted34
