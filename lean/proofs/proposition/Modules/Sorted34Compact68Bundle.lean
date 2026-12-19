import Sorted34Compact66Bundle

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state40997 := stateFrom [9, 28, 17, 2, 0] 4362633476 444730048
def cert40997 : SearchTree := .node [(13, .node [(8, .node [(12, .node [(23, .node [])]), (23, .node []), (27, .node [])])]), (30, .hole 0)]
theorem tree40997 : Closed state40997 := by
  apply closeTree state40997 [state40995] cert40997
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree40995
  · decide
def state41019 := stateFrom [28, 17, 2, 0] 4362633476 276957248
def cert41019 : SearchTree := .node [(9, .hole 0), (13, .node []), (25, .node []), (30, .node [])]
theorem tree41019 : Closed state41019 := by
  apply closeTree state41019 [state40997] cert41019
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree40997
  · decide
def state41063 := stateFrom [29, 17, 2, 0] 4429742212 541200416
def cert41063 : SearchTree := .node [(6, .node []), (10, .node []), (14, .node []), (23, .node []), (31, .node [])]
theorem tree41063 : Closed state41063 := by
  apply closeTree state41063 [] cert41063
  · simp
  · decide
def state41094 := stateFrom [30, 17, 2, 0] 4563959876 1075978256
def cert41094 : SearchTree := .node [(11, .node []), (23, .node []), (24, .node [])]
theorem tree41094 : Closed state41094 := by
  apply closeTree state41094 [] cert41094
  · simp
  · decide
def state41127 := stateFrom [31, 17, 2, 0] 4832395300 2148679688
def cert41127 : SearchTree := .node [(12, .node []), (16, .node []), (24, .node []), (26, .node []), (33, .node [])]
theorem tree41127 : Closed state41127 := by
  apply closeTree state41127 [] cert41127
  · simp
  · decide
def state41157 := stateFrom [33, 17, 2, 0] 6443008012 8590393346
def cert41157 : SearchTree := .node [(14, .node []), (20, .node []), (30, .node [])]
theorem tree41157 : Closed state41157 := by
  apply closeTree state41157 [] cert41157
  · simp
  · decide
def state41158 := stateFrom [17, 2, 0] 4295524356 131072
def cert41158 : SearchTree := .node [(20, .node [(1, .node [(33, .node [(13, .node [(28, .node [])])])]), (5, .node []), (22, .node []), (33, .node [])]), (21, .hole 0), (22, .hole 1), (23, .hole 2), (24, .hole 3), (25, .hole 4), (26, .hole 5), (27, .hole 6), (28, .hole 7), (29, .hole 8), (30, .hole 9), (31, .hole 10), (33, .hole 11)]
theorem tree41158 : Closed state41158 := by
  apply closeTree state41158 [state40679, state40728, state40776, state40810, state40847, state40882, state40959, state41019, state41063, state41094, state41127, state41157] cert41158
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree40679
    · exact tree40728
    · exact tree40776
    · exact tree40810
    · exact tree40847
    · exact tree40882
    · exact tree40959
    · exact tree41019
    · exact tree41063
    · exact tree41094
    · exact tree41127
    · exact tree41157
  · decide
def state41248 := stateFrom [18, 22, 19, 2, 0] 13959839766 2152566792
def cert41248 : SearchTree := .node []
theorem tree41248 : Closed state41248 := by
  apply closeTree state41248 [] cert41248
  · simp
  · decide
def state41253 := stateFrom [21, 22, 19, 2, 0] 12886097926 2154344456
def cert41253 : SearchTree := .node []
theorem tree41253 : Closed state41253 := by
  apply closeTree state41253 [] cert41253
  · simp
  · decide
def state41256 := stateFrom [23, 22, 19, 2, 0] 13959839766 2162735112
def cert41256 : SearchTree := .node []
theorem tree41256 : Closed state41256 := by
  apply closeTree state41256 [] cert41256
  · simp
  · decide
def state41259 := stateFrom [24, 22, 19, 2, 0] 4833034276 2169017352
def cert41259 : SearchTree := .node []
theorem tree41259 : Closed state41259 := by
  apply closeTree state41259 [] cert41259
  · simp
  · decide
def state41262 := stateFrom [30, 22, 19, 2, 0] 4371663108 3494416472
def cert41262 : SearchTree := .node []
theorem tree41262 : Closed state41262 := by
  apply closeTree state41262 [] cert41262
  · simp
  · decide
def state41263 := stateFrom [33, 22, 19, 2, 0] 4304553988 10742173706
def cert41263 : SearchTree := .node []
theorem tree41263 : Closed state41263 := by
  apply closeTree state41263 [] cert41263
  · simp
  · decide
def state41264 := stateFrom [22, 19, 2, 0] 4296163332 2152239112
def cert41264 : SearchTree := .node [(1, .node []), (5, .node [(21, .node [(32, .node [(15, .node []), (31, .node [])])])]), (6, .node []), (8, .node []), (18, .hole 0), (21, .hole 1), (23, .hole 2), (24, .hole 3), (30, .hole 4), (33, .hole 5)]
theorem tree41264 : Closed state41264 := by
  apply closeTree state41264 [state41248, state41253, state41256, state41259, state41262, state41263] cert41264
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree41248
    · exact tree41253
    · exact tree41256
    · exact tree41259
    · exact tree41262
    · exact tree41263
  · decide
def state41329 := stateFrom [25, 23, 19, 2, 0] 4565639236 1116244496
def cert41329 : SearchTree := .node []
theorem tree41329 : Closed state41329 := by
  apply closeTree state41329 [] cert41329
  · simp
  · decide
def state41335 := stateFrom [23, 19, 2, 0] 4297203716 1082689552
def cert41335 : SearchTree := .node [(3, .node [(5, .node [])]), (5, .node []), (6, .node []), (10, .node []), (20, .node [(22, .node [])]), (22, .node []), (25, .hole 0)]
theorem tree41335 : Closed state41335 := by
  apply closeTree state41335 [state41329] cert41335
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree41329
  · decide
def state41391 := stateFrom [24, 19, 2, 0] 4299296772 554206240
def cert41391 : SearchTree := .node [(7, .node [(21, .node [(32, .node [(15, .node [])])])]), (16, .node []), (21, .node []), (26, .node []), (31, .node [])]
theorem tree41391 : Closed state41391 := by
  apply closeTree state41391 [] cert41391
  · simp
  · decide
def state41451 := stateFrom [33, 25, 19, 2, 0] 4371663108 11039965770
def cert41451 : SearchTree := .node []
theorem tree41451 : Closed state41451 := by
  apply closeTree state41451 [] cert41451
  · simp
  · decide
def state41452 := stateFrom [25, 19, 2, 0] 4303489028 302547520
def cert41452 : SearchTree := .node [(5, .node []), (8, .node []), (14, .node []), (15, .node []), (21, .node []), (22, .node []), (27, .node []), (30, .node []), (33, .hole 0)]
theorem tree41452 : Closed state41452 := by
  apply closeTree state41452 [state41451] cert41452
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree41451
  · decide
def state41494 := stateFrom [9, 26, 19, 2, 0] 4311876612 235438976
def cert41494 : SearchTree := .node [(21, .node [(5, .node [(15, .node []), (27, .node [])]), (10, .node [(27, .node [])]), (22, .node [(27, .node [])])])]
theorem tree41494 : Closed state41494 := by
  apply closeTree state41494 [] cert41494
  · simp
  · decide
def state41513 := stateFrom [26, 19, 2, 0] 4311876612 201884032
def cert41513 : SearchTree := .node [(1, .node []), (9, .hole 0), (16, .node []), (21, .node []), (28, .node []), (29, .node [])]
theorem tree41513 : Closed state41513 := by
  apply closeTree state41513 [state41494] cert41513
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree41494
  · decide
def state41568 := stateFrom [10, 27, 19, 2, 0] 4328653316 218662272
def cert41568 : SearchTree := .node [(21, .node [(6, .node [(31, .node [])])]), (28, .node [(16, .node []), (33, .node [])])]
theorem tree41568 : Closed state41568 := by
  apply closeTree state41568 [] cert41568
  · simp
  · decide
def state41621 := stateFrom [28, 27, 19, 2, 0] 12918587910 470319552
def cert41621 : SearchTree := .node [(29, .node [])]
theorem tree41621 : Closed state41621 := by
  apply closeTree state41621 [] cert41621
  · simp
  · decide
def state41625 := stateFrom [29, 27, 19, 2, 0] 4345431556 738754976
def cert41625 : SearchTree := .node []
theorem tree41625 : Closed state41625 := by
  apply closeTree state41625 [] cert41625
  · simp
  · decide
def state41629 := stateFrom [27, 19, 2, 0] 4328653316 201884032
def cert41629 : SearchTree := .node [(3, .node []), (6, .node []), (10, .hole 0), (18, .node [(28, .node [(33, .node [])])]), (21, .node [(23, .node [])]), (23, .node []), (28, .hole 1), (29, .hole 2)]
theorem tree41629 : Closed state41629 := by
  apply closeTree state41629 [state41568, state41621, state41625] cert41629
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree41568
    · exact tree41621
    · exact tree41625
  · decide
def state41676 := stateFrom [12, 28, 19, 2, 0] 4496753028 323524160
def cert41676 : SearchTree := .node []
theorem tree41676 : Closed state41676 := by
  apply closeTree state41676 [] cert41676
  · simp
  · decide
def state41690 := stateFrom [18, 28, 19, 2, 0] 12968920326 302875200
def cert41690 : SearchTree := .node [(20, .node [])]
theorem tree41690 : Closed state41690 := by
  apply closeTree state41690 [] cert41690
  · simp
  · decide
def state41695 := stateFrom [20, 28, 19, 2, 0] 12952142086 303940160
def cert41695 : SearchTree := .node []
theorem tree41695 : Closed state41695 := by
  apply closeTree state41695 [] cert41695
  · simp
  · decide
def state41699 := stateFrom [21, 28, 19, 2, 0] 4496425348 304652864
def cert41699 : SearchTree := .node []
theorem tree41699 : Closed state41699 := by
  apply closeTree state41699 [] cert41699
  · simp
  · decide
def state41712 := stateFrom [27, 28, 19, 2, 0] 12952142086 436765376
def cert41712 : SearchTree := .node [(29, .node [])]
theorem tree41712 : Closed state41712 := by
  apply closeTree state41712 [] cert41712
  · simp
  · decide
def state41714 := stateFrom [29, 28, 19, 2, 0] 12968920326 973636320
def cert41714 : SearchTree := .node []
theorem tree41714 : Closed state41714 := by
  apply closeTree state41714 [] cert41714
  · simp
  · decide
def state41715 := stateFrom [30, 28, 19, 2, 0] 4370598148 1376289360
def cert41715 : SearchTree := .node []
theorem tree41715 : Closed state41715 := by
  apply closeTree state41715 [] cert41715
  · simp
  · decide
end E34C.Sorted34

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state41717 := stateFrom [28, 19, 2, 0] 4362207492 302547520
def cert41717 : SearchTree := .node [(1, .node []), (5, .node []), (11, .node [(27, .node [(8, .node [(24, .node [])]), (33, .node [(15, .node [])])])]), (12, .hole 0), (18, .hole 1), (20, .hole 2), (21, .hole 3), (27, .hole 4), (29, .hole 5), (30, .hole 6)]
theorem tree41717 : Closed state41717 := by
  apply closeTree state41717 [state41676, state41690, state41695, state41699, state41712, state41714, state41715] cert41717
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree41676
    · exact tree41690
    · exact tree41695
    · exact tree41699
    · exact tree41712
    · exact tree41714
    · exact tree41715
  · decide
def state41778 := stateFrom [26, 29, 19, 2, 0] 6576799884 621315360
def cert41778 : SearchTree := .node []
theorem tree41778 : Closed state41778 := by
  apply closeTree state41778 [] cert41778
  · simp
  · decide
def state41780 := stateFrom [28, 29, 19, 2, 0] 13052805766 889750880
def cert41780 : SearchTree := .node []
theorem tree41780 : Closed state41780 := by
  apply closeTree state41780 [] cert41780
  · simp
  · decide
def state41783 := stateFrom [31, 29, 19, 2, 0] 4433514628 2701689896
def cert41783 : SearchTree := .node []
theorem tree41783 : Closed state41783 := by
  apply closeTree state41783 [] cert41783
  · simp
  · decide
def state41785 := stateFrom [29, 19, 2, 0] 4429316228 554206240
def cert41785 : SearchTree := .node [(6, .node []), (11, .node []), (12, .node []), (20, .node []), (21, .node []), (22, .node []), (23, .node []), (25, .node []), (26, .hole 0), (28, .hole 1), (31, .hole 2)]
theorem tree41785 : Closed state41785 := by
  apply closeTree state41785 [state41778, state41780, state41783] cert41785
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree41778
    · exact tree41780
    · exact tree41783
  · decide
def state41835 := stateFrom [14, 30, 19, 2, 0] 5100732516 1087952912
def cert41835 : SearchTree := .node []
theorem tree41835 : Closed state41835 := by
  apply closeTree state41835 [] cert41835
  · simp
  · decide
def state41840 := stateFrom [18, 30, 19, 2, 0] 13157666886 1083017232
def cert41840 : SearchTree := .node []
theorem tree41840 : Closed state41840 := by
  apply closeTree state41840 [] cert41840
  · simp
  · decide
def state41846 := stateFrom [21, 30, 19, 2, 0] 4597088836 1084794896
def cert41846 : SearchTree := .node []
theorem tree41846 : Closed state41846 := by
  apply closeTree state41846 [] cert41846
  · simp
  · decide
def state41850 := stateFrom [22, 30, 19, 2, 0] 6778126668 1087952912
def cert41850 : SearchTree := .node []
theorem tree41850 : Closed state41850 := by
  apply closeTree state41850 [] cert41850
  · simp
  · decide
def state41853 := stateFrom [24, 30, 19, 2, 0] 5100404836 1103666192
def cert41853 : SearchTree := .node []
theorem tree41853 : Closed state41853 := by
  apply closeTree state41853 [] cert41853
  · simp
  · decide
def state41855 := stateFrom [25, 30, 19, 2, 0] 5100404836 1116244496
def cert41855 : SearchTree := .node []
theorem tree41855 : Closed state41855 := by
  apply closeTree state41855 [] cert41855
  · simp
  · decide
def state41857 := stateFrom [27, 30, 19, 2, 0] 6778126668 1250462352
def cert41857 : SearchTree := .node []
theorem tree41857 : Closed state41857 := by
  apply closeTree state41857 [] cert41857
  · simp
  · decide
def state41859 := stateFrom [31, 30, 19, 2, 0] 13157666886 3767044152
def cert41859 : SearchTree := .node []
theorem tree41859 : Closed state41859 := by
  apply closeTree state41859 [] cert41859
  · simp
  · decide
def state41860 := stateFrom [30, 19, 2, 0] 4563533892 1082689552
def cert41860 : SearchTree := .node [(1, .node []), (5, .node []), (10, .node []), (13, .node [(21, .node [(6, .node [(14, .node []), (31, .node [])])])]), (14, .hole 0), (18, .hole 1), (21, .hole 2), (22, .hole 3), (24, .hole 4), (25, .hole 5), (27, .hole 6), (31, .hole 7)]
theorem tree41860 : Closed state41860 := by
  apply closeTree state41860 [state41835, state41840, state41846, state41850, state41853, state41855, state41857, state41859] cert41860
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree41835
    · exact tree41840
    · exact tree41846
    · exact tree41850
    · exact tree41853
    · exact tree41855
    · exact tree41857
    · exact tree41859
  · decide
def state41902 := stateFrom [14, 31, 19, 2, 0] 4831969316 2153304072
def cert41902 : SearchTree := .node [(21, .node [(5, .node [(15, .node []), (22, .node [])]), (10, .node []), (27, .node [(22, .node [])])])]
theorem tree41902 : Closed state41902 := by
  apply closeTree state41902 [] cert41902
  · simp
  · decide
def state41941 := stateFrom [27, 26, 24, 31, 19, 2, 0] 4966187172 11933357850
def cert41941 : SearchTree := .node [(10, .node [(20, .node [(15, .node [])]), (25, .node [])]), (20, .node []), (25, .node [])]
theorem tree41941 : Closed state41941 := by
  apply closeTree state41941 [] cert41941
  · simp
  · decide
def state41959 := stateFrom [32, 26, 24, 31, 19, 2, 0] 4966187172 12170343770
def cert41959 : SearchTree := .node [(3, .node [(15, .node [(10, .node [])])]), (15, .node []), (25, .node []), (30, .node [])]
theorem tree41959 : Closed state41959 := by
  apply closeTree state41959 [] cert41959
  · simp
  · decide
def state41960 := stateFrom [26, 24, 31, 19, 2, 0] 4966187172 2236126472
def cert41960 : SearchTree := .node [(5, .node [(3, .node []), (10, .node [])]), (27, .hole 0), (32, .hole 1)]
theorem tree41960 : Closed state41960 := by
  apply closeTree state41960 [state41941, state41959] cert41960
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree41941
    · exact tree41959
  · decide
def state41962 := stateFrom [24, 31, 19, 2, 0] 4966187172 2169017352
def cert41962 : SearchTree := .node [(26, .hole 0)]
theorem tree41962 : Closed state41962 := by
  apply closeTree state41962 [state41960] cert41962
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree41960
  · decide
def state41977 := stateFrom [31, 19, 2, 0] 4831969316 2152239112
def cert41977 : SearchTree := .node [(8, .node []), (14, .hole 0), (21, .node []), (24, .hole 1), (25, .node []), (26, .node [(33, .node [])]), (30, .node []), (33, .node [])]
theorem tree41977 : Closed state41977 := by
  apply closeTree state41977 [state41902, state41962] cert41977
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree41902
    · exact tree41962
  · decide
def state42051 := stateFrom [26, 33, 19, 2, 0] 6576799884 8675443970
def cert42051 : SearchTree := .node []
theorem tree42051 : Closed state42051 := by
  apply closeTree state42051 [] cert42051
  · simp
  · decide
def state42054 := stateFrom [29, 33, 19, 2, 0] 7533102108 9262645410
def cert42054 : SearchTree := .node []
theorem tree42054 : Closed state42054 := by
  apply closeTree state42054 [] cert42054
  · simp
  · decide
def state42055 := stateFrom [30, 33, 19, 2, 0] 6450972684 9933733970
def cert42055 : SearchTree := .node []
theorem tree42055 : Closed state42055 := by
  apply closeTree state42055 [] cert42055
  · simp
  · decide
def state42056 := stateFrom [33, 19, 2, 0] 6442582028 8591556610
def cert42056 : SearchTree := .node [(1, .node []), (8, .node []), (9, .node []), (15, .node []), (16, .node []), (21, .node []), (22, .node []), (25, .node []), (26, .hole 0), (29, .hole 1), (30, .hole 2)]
theorem tree42056 : Closed state42056 := by
  apply closeTree state42056 [state42051, state42054, state42055] cert42056
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree42051
    · exact tree42054
    · exact tree42055
  · decide
def state42057 := stateFrom [19, 2, 0] 4295098372 557056
def cert42057 : SearchTree := .node [(20, .node [(3, .node []), (22, .node []), (23, .node [])]), (22, .hole 0), (23, .hole 1), (24, .hole 2), (25, .hole 3), (26, .hole 4), (27, .hole 5), (28, .hole 6), (29, .hole 7), (30, .hole 8), (31, .hole 9), (33, .hole 10)]
theorem tree42057 : Closed state42057 := by
  apply closeTree state42057 [state41264, state41335, state41391, state41452, state41513, state41629, state41717, state41785, state41860, state41977, state42056] cert42057
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree41264
    · exact tree41335
    · exact tree41391
    · exact tree41452
    · exact tree41513
    · exact tree41629
    · exact tree41717
    · exact tree41785
    · exact tree41860
    · exact tree41977
    · exact tree42056
  · decide
def state42073 := stateFrom [33, 15, 5, 3, 21, 20, 2, 0] 4295983108 12640613498
def cert42073 : SearchTree := .node []
theorem tree42073 : Closed state42073 := by
  apply closeTree state42073 [] cert42073
  · simp
  · decide
def state42074 := stateFrom [15, 5, 3, 21, 20, 2, 0] 4295983108 11566871658
def cert42074 : SearchTree := .node [(13, .node [(33, .node [])]), (30, .node [(31, .node [(14, .node [])]), (33, .node [(14, .node [])])]), (31, .node []), (33, .hole 0)]
theorem tree42074 : Closed state42074 := by
  apply closeTree state42074 [state42073] cert42074
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree42073
  · decide
def state42092 := stateFrom [32, 5, 3, 21, 20, 2, 0] 4295983108 12498008250
def cert42092 : SearchTree := .node [(13, .node [(14, .node [(31, .node [])])]), (14, .node []), (30, .node [])]
theorem tree42092 : Closed state42092 := by
  apply closeTree state42092 [] cert42092
  · simp
  · decide
def state42093 := stateFrom [5, 3, 21, 20, 2, 0] 4295983108 11277459498
def cert42093 : SearchTree := .node [(15, .hole 0), (16, .node [(14, .node []), (31, .node []), (33, .node [])]), (32, .hole 1)]
theorem tree42093 : Closed state42093 := by
  apply closeTree state42093 [state42074, state42092] cert42093
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree42074
    · exact tree42092
  · decide
def state42103 := stateFrom [3, 21, 20, 2, 0] 4295983108 10740588554
def cert42103 : SearchTree := .node [(5, .hole 0)]
theorem tree42103 : Closed state42103 := by
  apply closeTree state42103 [state42093] cert42103
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree42093
  · decide
def state42127 := stateFrom [21, 20, 2, 0] 4295852036 8593104898
def cert42127 : SearchTree := .node [(3, .hole 0), (5, .node []), (23, .node [])]
theorem tree42127 : Closed state42127 := by
  apply closeTree state42127 [state42103] cert42127
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree42103
  · decide
def state42171 := stateFrom [25, 23, 20, 2, 0] 4834271268 2190494216
def cert42171 : SearchTree := .node []
theorem tree42171 : Closed state42171 := by
  apply closeTree state42171 [] cert42171
  · simp
  · decide
def state42174 := stateFrom [33, 23, 20, 2, 0] 4314178564 10746873866
def cert42174 : SearchTree := .node []
theorem tree42174 : Closed state42174 := by
  apply closeTree state42174 [] cert42174
  · simp
  · decide
def state42175 := stateFrom [23, 20, 2, 0] 4297400324 2156939272
def cert42175 : SearchTree := .node [(5, .node [(7, .node [(19, .node [(6, .node [])])]), (22, .node [])]), (7, .node []), (19, .node []), (22, .node []), (25, .hole 0), (33, .hole 1)]
theorem tree42175 : Closed state42175 := by
  apply closeTree state42175 [state42171, state42174] cert42175
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree42171
    · exact tree42174
  · decide
def state42265 := stateFrom [22, 25, 20, 2, 0] 6451169292 575689248
def cert42265 : SearchTree := .node []
theorem tree42265 : Closed state42265 := by
  apply closeTree state42265 [] cert42265
  · simp
  · decide
end E34C.Sorted34
