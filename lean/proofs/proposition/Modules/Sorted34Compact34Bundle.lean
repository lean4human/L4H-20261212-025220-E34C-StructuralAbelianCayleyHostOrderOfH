import Sorted34Compact32Bundle

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state20678 := stateFrom [28, 27, 20, 1, 0] 8657600770 403718336
def cert20678 : SearchTree := .node []
theorem tree20678 : Closed state20678 := by
  apply closeTree state20678 [] cert20678
  · simp
  · decide
def state20682 := stateFrom [27, 20, 1, 0] 8657600770 135282816
def cert20682 : SearchTree := .node [(4, .node []), (5, .node []), (11, .node [(28, .node [])]), (12, .hole 0), (18, .node []), (21, .node []), (23, .node [(24, .node [])]), (24, .hole 1), (28, .hole 2)]
theorem tree20682 : Closed state20682 := by
  apply closeTree state20682 [state20644, state20673, state20678] cert20682
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree20644
    · exact tree20673
    · exact tree20678
  · decide
def state20720 := stateFrom [28, 20, 1, 0] 8724709506 336609600
def cert20720 : SearchTree := .node [(5, .node []), (9, .node []), (13, .node []), (21, .node []), (24, .node []), (29, .node [])]
theorem tree20720 : Closed state20720 := by
  apply closeTree state20720 [] cert20720
  · simp
  · decide
def state20756 := stateFrom [29, 20, 1, 0] 8858927170 571490848
def cert20756 : SearchTree := .node [(5, .node []), (14, .node []), (21, .node []), (30, .node [])]
theorem tree20756 : Closed state20756 := by
  apply closeTree state20756 [] cert20756
  · simp
  · decide
def state20784 := stateFrom [30, 20, 1, 0] 9127362594 1091585040
def cert20784 : SearchTree := .node [(11, .node []), (21, .node []), (25, .node []), (31, .node [])]
theorem tree20784 : Closed state20784 := by
  apply closeTree state20784 [] cert20784
  · simp
  · decide
def state20815 := stateFrom [31, 20, 1, 0] 9664233490 2156939272
def cert20815 : SearchTree := .node [(12, .node []), (18, .node []), (21, .node []), (24, .node []), (25, .node []), (32, .node [])]
theorem tree20815 : Closed state20815 := by
  apply closeTree state20815 [] cert20815
  · simp
  · decide
def state20849 := stateFrom [32, 20, 1, 0] 10737975306 4300230660
def cert20849 : SearchTree := .node [(5, .node []), (9, .node []), (17, .node []), (21, .node []), (26, .node [])]
theorem tree20849 : Closed state20849 := by
  apply closeTree state20849 [] cert20849
  · simp
  · decide
def state20850 := stateFrom [20, 1, 0] 8590491650 1064960
def cert20850 : SearchTree := .node [(22, .hole 0), (23, .hole 1), (24, .node [(3, .node []), (5, .node []), (9, .node []), (13, .node []), (22, .node []), (25, .node []), (31, .node [])]), (25, .hole 2), (26, .hole 3), (27, .hole 4), (28, .hole 5), (29, .hole 6), (30, .hole 7), (31, .hole 8), (32, .hole 9)]
theorem tree20850 : Closed state20850 := by
  apply closeTree state20850 [state20442, state20497, state20562, state20589, state20682, state20720, state20756, state20784, state20815, state20849] cert20850
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree20442
    · exact tree20497
    · exact tree20562
    · exact tree20589
    · exact tree20682
    · exact tree20720
    · exact tree20756
    · exact tree20784
    · exact tree20815
    · exact tree20849
  · decide
def state20932 := stateFrom [24, 21, 1, 0] 8599390210 2166367240
def cert20932 : SearchTree := .node [(4, .node []), (7, .node []), (10, .node []), (13, .node []), (22, .node []), (25, .node [])]
theorem tree20932 : Closed state20932 := by
  apply closeTree state20932 [] cert20932
  · simp
  · decide
def state20962 := stateFrom [25, 21, 1, 0] 8607777794 1109402128
def cert20962 : SearchTree := .node [(6, .node []), (18, .node []), (22, .node []), (23, .node []), (26, .node []), (31, .node []), (32, .node [])]
theorem tree20962 : Closed state20962 := by
  apply closeTree state20962 [] cert20962
  · simp
  · decide
def state20998 := stateFrom [26, 21, 1, 0] 8624554498 606085408
def cert20998 : SearchTree := .node [(6, .node [(7, .node [])]), (7, .node []), (12, .node []), (22, .node []), (27, .node [])]
theorem tree20998 : Closed state20998 := by
  apply closeTree state20998 [] cert20998
  · simp
  · decide
def state21048 := stateFrom [27, 21, 1, 0] 8658108674 404758720
def cert21048 : SearchTree := .node [(7, .node []), (13, .node []), (19, .node []), (22, .node []), (29, .node [])]
theorem tree21048 : Closed state21048 := by
  apply closeTree state21048 [] cert21048
  · simp
  · decide
def state21082 := stateFrom [29, 21, 1, 0] 8859435074 606085408
def cert21082 : SearchTree := .node [(9, .node []), (22, .node [(23, .node [])]), (23, .node []), (25, .node []), (27, .node []), (30, .node [])]
theorem tree21082 : Closed state21082 := by
  apply closeTree state21082 [] cert21082
  · simp
  · decide
def state21108 := stateFrom [30, 21, 1, 0] 9127870498 1109402128
def cert21108 : SearchTree := .node [(10, .node []), (16, .node []), (22, .node []), (31, .node [])]
theorem tree21108 : Closed state21108 := by
  apply closeTree state21108 [] cert21108
  · simp
  · decide
def state21141 := stateFrom [31, 21, 1, 0] 9664741394 2166367240
def cert21141 : SearchTree := .node [(6, .node []), (17, .node []), (25, .node []), (26, .node []), (27, .node [])]
theorem tree21141 : Closed state21141 := by
  apply closeTree state21141 [] cert21141
  · simp
  · decide
def state21168 := stateFrom [32, 21, 1, 0] 10738483210 4305463300
def cert21168 : SearchTree := .node [(12, .node []), (18, .node []), (22, .node []), (27, .node []), (29, .node [])]
theorem tree21168 : Closed state21168 := by
  apply closeTree state21168 [] cert21168
  · simp
  · decide
def state21169 := stateFrom [21, 1, 0] 8590999554 2105344
def cert21169 : SearchTree := .node [(23, .node [(3, .node []), (4, .node []), (5, .node []), (9, .node []), (24, .node [])]), (24, .hole 0), (25, .hole 1), (26, .hole 2), (27, .hole 3), (29, .hole 4), (30, .hole 5), (31, .hole 6), (32, .hole 7)]
theorem tree21169 : Closed state21169 := by
  apply closeTree state21169 [state20932, state20962, state20998, state21048, state21082, state21108, state21141, state21168] cert21169
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree20932
    · exact tree20962
    · exact tree20998
    · exact tree21048
    · exact tree21082
    · exact tree21108
    · exact tree21141
    · exact tree21168
  · decide
def state21228 := stateFrom [25, 22, 1, 0] 8608818178 2185237000
def cert21228 : SearchTree := .node [(12, .node []), (23, .node []), (26, .node [])]
theorem tree21228 : Closed state21228 := by
  apply closeTree state21228 [] cert21228
  · simp
  · decide
def state21269 := stateFrom [26, 22, 1, 0] 8625594882 1145049360
def cert21269 : SearchTree := .node [(5, .node []), (17, .node []), (23, .node []), (24, .node []), (27, .node []), (31, .node [])]
theorem tree21269 : Closed state21269 := by
  apply closeTree state21269 [] cert21269
  · simp
  · decide
def state21296 := stateFrom [27, 22, 1, 0] 8659149058 675287200
def cert21296 : SearchTree := .node [(6, .node []), (7, .node []), (18, .node []), (23, .node []), (30, .node [])]
theorem tree21296 : Closed state21296 := by
  apply closeTree state21296 [] cert21296
  · simp
  · decide
end E34C.Sorted34

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state21347 := stateFrom [28, 22, 1, 0] 8726257794 272633920
def cert21347 : SearchTree := .node [(9, .node [(29, .node [])]), (15, .node []), (20, .node []), (23, .node []), (25, .node []), (29, .node []), (30, .node [])]
theorem tree21347 : Closed state21347 := by
  apply closeTree state21347 [] cert21347
  · simp
  · decide
def state21376 := stateFrom [13, 9, 8, 29, 22, 1, 0] 8861540418 1850020784
def cert21376 : SearchTree := .node [(12, .node [(27, .node [])]), (19, .node [(26, .node []), (27, .node [])]), (26, .node []), (27, .node [])]
theorem tree21376 : Closed state21376 := by
  apply closeTree state21376 [] cert21376
  · simp
  · decide
def state21389 := stateFrom [20, 9, 8, 29, 22, 1, 0] 8861540418 5079866276
def cert21389 : SearchTree := .node [(19, .node [(26, .node [])]), (26, .node [])]
theorem tree21389 : Closed state21389 := by
  apply closeTree state21389 [] cert21389
  · simp
  · decide
def state21401 := stateFrom [33, 9, 8, 29, 22, 1, 0] 8861540418 6169829300
def cert21401 : SearchTree := .node [(19, .node [(27, .node [])]), (27, .node [])]
theorem tree21401 : Closed state21401 := by
  apply closeTree state21401 [] cert21401
  · simp
  · decide
def state21402 := stateFrom [9, 8, 29, 22, 1, 0] 8861540418 775951264
def cert21402 : SearchTree := .node [(6, .node [(5, .node []), (19, .node [(26, .node []), (27, .node [])]), (26, .node []), (27, .node [])]), (13, .hole 0), (20, .hole 1), (33, .hole 2)]
theorem tree21402 : Closed state21402 := by
  apply closeTree state21402 [state21376, state21389, state21401] cert21402
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree21376
    · exact tree21389
    · exact tree21401
  · decide
def state21418 := stateFrom [8, 29, 22, 1, 0] 8861540418 742396320
def cert21418 : SearchTree := .node [(9, .hole 0), (23, .node [])]
theorem tree21418 : Closed state21418 := by
  apply closeTree state21418 [state21402] cert21418
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree21402
  · decide
def state21452 := stateFrom [33, 23, 9, 29, 22, 1, 0] 8861540418 6169829300
def cert21452 : SearchTree := .node [(27, .node [])]
theorem tree21452 : Closed state21452 := by
  apply closeTree state21452 [] cert21452
  · simp
  · decide
def state21453 := stateFrom [23, 9, 29, 22, 1, 0] 8861540418 784341920
def cert21453 : SearchTree := .node [(6, .node [(26, .node []), (27, .node [])]), (13, .node [(27, .node [])]), (20, .node [(19, .node [])]), (33, .hole 0)]
theorem tree21453 : Closed state21453 := by
  apply closeTree state21453 [state21452] cert21453
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree21452
  · decide
def state21456 := stateFrom [9, 29, 22, 1, 0] 8861540418 775951264
def cert21456 : SearchTree := .node [(23, .hole 0)]
theorem tree21456 : Closed state21456 := by
  apply closeTree state21456 [state21453] cert21456
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree21453
  · decide
def state21476 := stateFrom [29, 22, 1, 0] 8860475458 675287200
def cert21476 : SearchTree := .node [(8, .hole 0), (9, .hole 1), (16, .node []), (23, .node []), (30, .node [])]
theorem tree21476 : Closed state21476 := by
  apply closeTree state21476 [state21418, state21456] cert21476
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree21418
    · exact tree21456
  · decide
def state21504 := stateFrom [30, 22, 1, 0] 9128910882 1145049360
def cert21504 : SearchTree := .node [(9, .node []), (17, .node []), (27, .node []), (31, .node [])]
theorem tree21504 : Closed state21504 := by
  apply closeTree state21504 [] cert21504
  · simp
  · decide
def state21545 := stateFrom [26, 31, 22, 1, 0] 10202652722 2252346120
def cert21545 : SearchTree := .node [(27, .node [(4, .node [(3, .node []), (8, .node [])]), (29, .node [(12, .node [])]), (33, .node [])])]
theorem tree21545 : Closed state21545 := by
  apply closeTree state21545 [] cert21545
  · simp
  · decide
def state21550 := stateFrom [31, 22, 1, 0] 9665781778 2185237000
def cert21550 : SearchTree := .node [(18, .node []), (23, .node []), (26, .hole 0), (27, .node [])]
theorem tree21550 : Closed state21550 := by
  apply closeTree state21550 [state21545] cert21550
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree21545
  · decide
def state21573 := stateFrom [32, 22, 1, 0] 10739523594 4315943940
def cert21573 : SearchTree := .node [(9, .node []), (19, .node []), (23, .node []), (27, .node [])]
theorem tree21573 : Closed state21573 := by
  apply closeTree state21573 [] cert21573
  · simp
  · decide
def state21574 := stateFrom [22, 1, 0] 8592039938 4198400
def cert21574 : SearchTree := .node [(24, .node [(3, .node []), (6, .node []), (9, .node []), (25, .node [])]), (25, .hole 0), (26, .hole 1), (27, .hole 2), (28, .hole 3), (29, .hole 4), (30, .hole 5), (31, .hole 6), (32, .hole 7)]
theorem tree21574 : Closed state21574 := by
  apply closeTree state21574 [state21228, state21269, state21296, state21347, state21476, state21504, state21550, state21573] cert21574
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree21228
    · exact tree21269
    · exact tree21296
    · exact tree21347
    · exact tree21476
    · exact tree21504
    · exact tree21550
    · exact tree21573
  · decide
def state21635 := stateFrom [26, 23, 1, 0] 8627687938 2222983432
def cert21635 : SearchTree := .node [(11, .node []), (14, .node []), (24, .node []), (27, .node []), (32, .node [])]
theorem tree21635 : Closed state21635 := by
  apply closeTree state21635 [] cert21635
  · simp
  · decide
def state21673 := stateFrom [27, 23, 1, 0] 8661242114 1216350352
def cert21673 : SearchTree := .node [(5, .node []), (10, .node []), (11, .node []), (15, .node []), (25, .node []), (28, .node [])]
theorem tree21673 : Closed state21673 := by
  apply closeTree state21673 [] cert21673
  · simp
  · decide
def state21714 := stateFrom [28, 23, 1, 0] 8728350850 813697120
def cert21714 : SearchTree := .node [(6, .node []), (11, .node []), (16, .node []), (30, .node [])]
theorem tree21714 : Closed state21714 := by
  apply closeTree state21714 [] cert21714
  · simp
  · decide
def state21752 := stateFrom [24, 30, 23, 1, 0] 9399439458 1233128592
def cert21752 : SearchTree := .node []
theorem tree21752 : Closed state21752 := by
  apply closeTree state21752 [] cert21752
  · simp
  · decide
def state21755 := stateFrom [25, 30, 23, 1, 0] 13425971238 1266683536
def cert21755 : SearchTree := .node []
theorem tree21755 : Closed state21755 := by
  apply closeTree state21755 [] cert21755
  · simp
  · decide
def state21756 := stateFrom [28, 30, 23, 1, 0] 13425971238 1484785872
def cert21756 : SearchTree := .node []
theorem tree21756 : Closed state21756 := by
  apply closeTree state21756 [] cert21756
  · simp
  · decide
def state21757 := stateFrom [31, 30, 23, 1, 0] 9198113058 3363834008
def cert21757 : SearchTree := .node []
theorem tree21757 : Closed state21757 := by
  apply closeTree state21757 [] cert21757
  · simp
  · decide
def state21758 := stateFrom [30, 23, 1, 0] 9131003938 1216350352
def cert21758 : SearchTree := .node [(11, .node []), (18, .node [(24, .node [(5, .node [(10, .node []), (27, .node [])]), (33, .node [(27, .node [])])])]), (24, .hole 0), (25, .hole 1), (28, .hole 2), (31, .hole 3)]
theorem tree21758 : Closed state21758 := by
  apply closeTree state21758 [state21752, state21755, state21756, state21757] cert21758
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree21752
    · exact tree21755
    · exact tree21756
    · exact tree21757
  · decide
def state21789 := stateFrom [31, 23, 1, 0] 9667874834 2222983432
def cert21789 : SearchTree := .node [(10, .node []), (14, .node []), (19, .node []), (21, .node []), (24, .node []), (27, .node []), (32, .node [])]
theorem tree21789 : Closed state21789 := by
  apply closeTree state21789 [] cert21789
  · simp
  · decide
def state21834 := stateFrom [11, 32, 23, 1, 0] 10743721994 4353691140
def cert21834 : SearchTree := .node []
theorem tree21834 : Closed state21834 := by
  apply closeTree state21834 [] cert21834
  · simp
  · decide
def state21842 := stateFrom [20, 32, 23, 1, 0] 10741616650 4338534916
def cert21842 : SearchTree := .node []
theorem tree21842 : Closed state21842 := by
  apply closeTree state21842 [] cert21842
  · simp
  · decide
def state21844 := stateFrom [24, 32, 23, 1, 0] 10808725770 4353691140
def cert21844 : SearchTree := .node []
theorem tree21844 : Closed state21844 := by
  apply closeTree state21844 [] cert21844
  · simp
  · decide
def state21846 := stateFrom [26, 32, 23, 1, 0] 11010052170 4404022020
def cert21846 : SearchTree := .node []
theorem tree21846 : Closed state21846 := by
  apply closeTree state21846 [] cert21846
  · simp
  · decide
end E34C.Sorted34
