import Sorted34Compact40Bundle

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state25166 := stateFrom [11, 9, 4, 2, 0] 4429185156 1652558384
def cert25166 : SearchTree := .node [(25, .node []), (31, .node [(12, .node [(5, .node [])]), (20, .node []), (27, .node [(5, .node [])])])]
theorem tree25166 : Closed state25166 := by
  apply closeTree state25166 [] cert25166
  · simp
  · decide
def state25182 := stateFrom [16, 9, 4, 2, 0] 4433383556 1645560368
def cert25182 : SearchTree := .node [(31, .node [])]
theorem tree25182 : Closed state25182 := by
  apply closeTree state25182 [] cert25182
  · simp
  · decide
def state25204 := stateFrom [21, 9, 4, 2, 0] 4433514628 1646830128
def cert25204 : SearchTree := .node [(31, .node [(10, .node []), (17, .node [(5, .node [])]), (22, .node [(5, .node [])])])]
theorem tree25204 : Closed state25204 := by
  apply closeTree state25204 [] cert25204
  · simp
  · decide
def state25210 := stateFrom [24, 9, 4, 2, 0] 4430807172 1665144368
def cert25210 : SearchTree := .node []
theorem tree25210 : Closed state25210 := by
  apply closeTree state25210 [] cert25210
  · simp
  · decide
def state25214 := stateFrom [25, 9, 4, 2, 0] 4431618180 1652558384
def cert25214 : SearchTree := .node []
theorem tree25214 : Closed state25214 := by
  apply closeTree state25214 [] cert25214
  · simp
  · decide
def state25215 := stateFrom [26, 9, 4, 2, 0] 4433514628 1728055088
def cert25215 : SearchTree := .node []
theorem tree25215 : Closed state25215 := by
  apply closeTree state25215 [] cert25215
  · simp
  · decide
def state25218 := stateFrom [31, 9, 4, 2, 0] 4433383556 3791651384
def cert25218 : SearchTree := .node []
theorem tree25218 : Closed state25218 := by
  apply closeTree state25218 [] cert25218
  · simp
  · decide
def state25219 := stateFrom [9, 4, 2, 0] 4429185156 1644167728
def cert25219 : SearchTree := .node [(1, .node []), (6, .node []), (10, .node [(11, .node [(28, .node []), (33, .node [])])]), (11, .hole 0), (15, .node []), (16, .hole 1), (21, .hole 2), (22, .node []), (24, .hole 3), (25, .hole 4), (26, .hole 5), (31, .hole 6)]
theorem tree25219 : Closed state25219 := by
  apply closeTree state25219 [state25166, state25182, state25204, state25210, state25214, state25215, state25218] cert25219
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree25166
    · exact tree25182
    · exact tree25204
    · exact tree25210
    · exact tree25214
    · exact tree25215
    · exact tree25218
  · decide
def state25292 := stateFrom [12, 10, 4, 2, 0] 4362076420 1363154000
def cert25292 : SearchTree := .node [(25, .node [(13, .node []), (32, .node [(11, .node [])])]), (30, .node [])]
theorem tree25292 : Closed state25292 := by
  apply closeTree state25292 [] cert25292
  · simp
  · decide
def state25318 := stateFrom [21, 10, 4, 2, 0] 4370598148 1361618000
def cert25318 : SearchTree := .node []
theorem tree25318 : Closed state25318 := by
  apply closeTree state25318 [] cert25318
  · simp
  · decide
def state25323 := stateFrom [24, 10, 4, 2, 0] 4363141380 1363154000
def cert25323 : SearchTree := .node []
theorem tree25323 : Closed state25323 := by
  apply closeTree state25323 [] cert25323
  · simp
  · decide
def state25325 := stateFrom [25, 10, 4, 2, 0] 4364738820 1400901200
def cert25325 : SearchTree := .node []
theorem tree25325 : Closed state25325 := by
  apply closeTree state25325 [] cert25325
  · simp
  · decide
def state25327 := stateFrom [27, 10, 4, 2, 0] 4370598148 1526728400
def cert25327 : SearchTree := .node []
theorem tree25327 : Closed state25327 := by
  apply closeTree state25327 [] cert25327
  · simp
  · decide
def state25330 := stateFrom [30, 10, 4, 2, 0] 4363141380 1358955600
def cert25330 : SearchTree := .node []
theorem tree25330 : Closed state25330 := by
  apply closeTree state25330 [] cert25330
  · simp
  · decide
def state25333 := stateFrom [10, 4, 2, 0] 4362076420 1358955600
def cert25333 : SearchTree := .node [(1, .node []), (7, .node []), (9, .node [(12, .node [(32, .node [])])]), (11, .node []), (12, .hole 0), (18, .node [(30, .node [])]), (21, .hole 1), (24, .hole 2), (25, .hole 3), (27, .hole 4), (30, .hole 5)]
theorem tree25333 : Closed state25333 := by
  apply closeTree state25333 [state25292, state25318, state25323, state25325, state25327, state25330] cert25333
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree25292
    · exact tree25318
    · exact tree25323
    · exact tree25325
    · exact tree25327
    · exact tree25330
  · decide
def state25408 := stateFrom [16, 29, 13, 11, 4, 2, 0] 4328849924 3908073656
def cert25408 : SearchTree := .node [(7, .node [(14, .node [(5, .node [(23, .node [])]), (23, .node [])])]), (14, .node []), (33, .node [])]
theorem tree25408 : Closed state25408 := by
  apply closeTree state25408 [] cert25408
  · simp
  · decide
def state25419 := stateFrom [17, 29, 13, 11, 4, 2, 0] 4328980996 2028517616
def cert25419 : SearchTree := .node [(1, .node [(8, .node [(10, .node [])])]), (8, .node []), (26, .node [(33, .node [(24, .node [])])]), (33, .node [])]
theorem tree25419 : Closed state25419 := by
  apply closeTree state25419 [] cert25419
  · simp
  · decide
def state25437 := stateFrom [25, 29, 13, 11, 4, 2, 0] 4328849924 1760590000
def cert25437 : SearchTree := .node [(7, .node []), (8, .node []), (23, .node [])]
theorem tree25437 : Closed state25437 := by
  apply closeTree state25437 [] cert25437
  · simp
  · decide
def state25461 := stateFrom [23, 32, 29, 13, 11, 4, 2, 0] 4328849924 4192779512
def cert25461 : SearchTree := .node [(30, .node [(5, .node [(21, .node [])]), (21, .node [])])]
theorem tree25461 : Closed state25461 := by
  apply closeTree state25461 [] cert25461
  · simp
  · decide
def state25464 := stateFrom [32, 29, 13, 11, 4, 2, 0] 4328849924 4171802872
def cert25464 : SearchTree := .node [(7, .node [(14, .node [(5, .node [])]), (30, .node [(5, .node [])])]), (12, .node []), (14, .node []), (23, .hole 0), (30, .node [])]
theorem tree25464 : Closed state25464 := by
  apply closeTree state25464 [state25461] cert25464
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree25461
  · decide
def state25466 := stateFrom [29, 13, 11, 4, 2, 0] 4328849924 1755326640
def cert25466 : SearchTree := .node [(14, .node [(5, .node []), (12, .node []), (23, .node [(30, .node [])]), (30, .node [])]), (16, .hole 0), (17, .hole 1), (25, .hole 2), (32, .hole 3)]
theorem tree25466 : Closed state25466 := by
  apply closeTree state25466 [state25408, state25419, state25437, state25464] cert25466
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree25408
    · exact tree25419
    · exact tree25437
    · exact tree25464
  · decide
def state25476 := stateFrom [13, 11, 4, 2, 0] 4328522244 1218455696
def cert25476 : SearchTree := .node [(29, .hole 0), (30, .node [])]
theorem tree25476 : Closed state25476 := by
  apply closeTree state25476 [state25466] cert25476
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree25466
  · decide
def state25490 := stateFrom [24, 11, 4, 2, 0] 4331692548 1237326992
def cert25490 : SearchTree := .node []
theorem tree25490 : Closed state25490 := by
  apply closeTree state25490 [] cert25490
  · simp
  · decide
def state25494 := stateFrom [28, 11, 4, 2, 0] 4345431556 1551894992
def cert25494 : SearchTree := .node []
theorem tree25494 : Closed state25494 := by
  apply closeTree state25494 [] cert25494
  · simp
  · decide
def state25496 := stateFrom [29, 11, 4, 2, 0] 4328849924 1753221296
def cert25496 : SearchTree := .node []
theorem tree25496 : Closed state25496 := by
  apply closeTree state25496 [] cert25496
  · simp
  · decide
def state25497 := stateFrom [30, 11, 4, 2, 0] 4396188420 1484785872
def cert25497 : SearchTree := .node []
theorem tree25497 : Closed state25497 := by
  apply closeTree state25497 [] cert25497
  · simp
  · decide
def state25499 := stateFrom [11, 4, 2, 0] 4328522244 1216350352
def cert25499 : SearchTree := .node [(1, .node []), (5, .node []), (6, .node []), (10, .node []), (12, .node []), (13, .hole 0), (16, .node []), (17, .node []), (21, .node []), (24, .hole 1), (28, .hole 2), (29, .hole 3), (30, .hole 4)]
theorem tree25499 : Closed state25499 := by
  apply closeTree state25499 [state25476, state25490, state25494, state25496, state25497] cert25499
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree25476
    · exact tree25490
    · exact tree25494
    · exact tree25496
    · exact tree25497
  · decide
def state25546 := stateFrom [9, 12, 4, 2, 0] 6996100140 1312822160
def cert25546 : SearchTree := .node [(14, .node [(3, .node [(8, .node []), (13, .node [])]), (29, .node [(27, .node [])])])]
theorem tree25546 : Closed state25546 := by
  apply closeTree state25546 [] cert25546
  · simp
  · decide
def state25587 := stateFrom [14, 12, 4, 2, 0] 4311745540 1146114320
def cert25587 : SearchTree := .node [(31, .node [])]
theorem tree25587 : Closed state25587 := by
  apply closeTree state25587 [] cert25587
  · simp
  · decide
def state25595 := stateFrom [18, 12, 4, 2, 0] 4581246020 1145377040
def cert25595 : SearchTree := .node []
theorem tree25595 : Closed state25595 := by
  apply closeTree state25595 [] cert25595
  · simp
  · decide
def state25598 := stateFrom [21, 12, 4, 2, 0] 4345431556 1147711760
def cert25598 : SearchTree := .node []
theorem tree25598 : Closed state25598 := by
  apply closeTree state25598 [] cert25598
  · simp
  · decide
def state25603 := stateFrom [22, 12, 4, 2, 0] 4312073220 1146114320
def cert25603 : SearchTree := .node []
theorem tree25603 : Closed state25603 := by
  apply closeTree state25603 [] cert25603
  · simp
  · decide
def state25606 := stateFrom [25, 12, 4, 2, 0] 4313850884 1186994960
def cert25606 : SearchTree := .node []
theorem tree25606 : Closed state25606 := by
  apply closeTree state25606 [] cert25606
  · simp
  · decide
def state25610 := stateFrom [28, 12, 4, 2, 0] 4312073220 1413484880
def cert25610 : SearchTree := .node []
theorem tree25610 : Closed state25610 := by
  apply closeTree state25610 [] cert25610
  · simp
  · decide
def state25611 := stateFrom [29, 12, 4, 2, 0] 4345431556 1816138160
def cert25611 : SearchTree := .node []
theorem tree25611 : Closed state25611 := by
  apply closeTree state25611 [] cert25611
  · simp
  · decide
def state25612 := stateFrom [31, 12, 4, 2, 0] 4446520452 3829403960
def cert25612 : SearchTree := .node []
theorem tree25612 : Closed state25612 := by
  apply closeTree state25612 [] cert25612
  · simp
  · decide
def state25613 := stateFrom [33, 12, 4, 2, 0] 4850721828 11882467610
def cert25613 : SearchTree := .node []
theorem tree25613 : Closed state25613 := by
  apply closeTree state25613 [] cert25613
  · simp
  · decide
end E34C.Sorted34

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state25614 := stateFrom [12, 4, 2, 0] 4311745540 1145049360
def cert25614 : SearchTree := .node [(1, .node []), (5, .node []), (9, .hole 0), (11, .node []), (13, .node [(14, .node [(25, .node []), (33, .node [(31, .node [])])])]), (14, .hole 1), (18, .hole 2), (21, .hole 3), (22, .hole 4), (25, .hole 5), (28, .hole 6), (29, .hole 7), (31, .hole 8), (33, .hole 9)]
theorem tree25614 : Closed state25614 := by
  apply closeTree state25614 [state25546, state25587, state25595, state25598, state25603, state25606, state25610, state25611, state25612, state25613] cert25614
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree25546
    · exact tree25587
    · exact tree25595
    · exact tree25598
    · exact tree25603
    · exact tree25606
    · exact tree25610
    · exact tree25611
    · exact tree25612
    · exact tree25613
  · decide
def state25670 := stateFrom [14, 13, 4, 2, 0] 12910070790 1114665488
def cert25670 : SearchTree := .node [(15, .node [(10, .node [(9, .node [])]), (33, .node [(22, .node [])])])]
theorem tree25670 : Closed state25670 := by
  apply closeTree state25670 [] cert25670
  · simp
  · decide
def state25715 := stateFrom [31, 15, 13, 4, 2, 0] 4437903492 3794313784
def cert25715 : SearchTree := .node [(7, .node []), (16, .node []), (23, .node []), (32, .node [(14, .node [])])]
theorem tree25715 : Closed state25715 := by
  apply closeTree state25715 [] cert25715
  · simp
  · decide
def state25717 := stateFrom [15, 13, 4, 2, 0] 4303357956 1109959184
def cert25717 : SearchTree := .node [(27, .node [(12, .node [(10, .node [])]), (23, .node [(9, .node []), (21, .node [])])]), (31, .hole 0)]
theorem tree25717 : Closed state25717 := by
  apply closeTree state25717 [state25715] cert25717
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree25715
  · decide
def state25736 := stateFrom [27, 13, 4, 2, 0] 4304422916 1243619984
def cert25736 : SearchTree := .node []
theorem tree25736 : Closed state25736 := by
  apply closeTree state25736 [] cert25736
  · simp
  · decide
def state25738 := stateFrom [28, 13, 4, 2, 0] 4320693252 1444946768
def cert25738 : SearchTree := .node []
theorem tree25738 : Closed state25738 := by
  apply closeTree state25738 [] cert25738
  · simp
  · decide
def state25740 := stateFrom [30, 13, 4, 2, 0] 4370598148 1377837648
def cert25740 : SearchTree := .node []
theorem tree25740 : Closed state25740 := by
  apply closeTree state25740 [] cert25740
  · simp
  · decide
def state25741 := stateFrom [31, 13, 4, 2, 0] 4437903492 3793756728
def cert25741 : SearchTree := .node []
theorem tree25741 : Closed state25741 := by
  apply closeTree state25741 [] cert25741
  · simp
  · decide
def state25743 := stateFrom [13, 4, 2, 0] 4303357956 1109402128
def cert25743 : SearchTree := .node [(1, .node []), (6, .node []), (7, .node []), (10, .node []), (12, .node []), (14, .hole 0), (15, .hole 1), (18, .node []), (21, .node []), (24, .node []), (27, .hole 2), (28, .hole 3), (30, .hole 4), (31, .hole 5)]
theorem tree25743 : Closed state25743 := by
  apply closeTree state25743 [state25670, state25717, state25736, state25738, state25740, state25741] cert25743
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree25670
    · exact tree25717
    · exact tree25736
    · exact tree25738
    · exact tree25740
    · exact tree25741
  · decide
def state25808 := stateFrom [22, 26, 9, 14, 4, 2, 0] 4836167716 1328899984
def cert25808 : SearchTree := .node [(10, .node [(20, .node [])]), (20, .node []), (27, .node [])]
theorem tree25808 : Closed state25808 := by
  apply closeTree state25808 [] cert25808
  · simp
  · decide
def state25817 := stateFrom [29, 26, 9, 14, 4, 2, 0] 4836167716 3474507672
def cert25817 : SearchTree := .node [(27, .node [])]
theorem tree25817 : Closed state25817 := by
  apply closeTree state25817 [] cert25817
  · simp
  · decide
def state25830 := stateFrom [32, 26, 9, 14, 4, 2, 0] 4836167716 1603620816
def cert25830 : SearchTree := .node [(10, .node []), (15, .node []), (27, .node [])]
theorem tree25830 : Closed state25830 := by
  apply closeTree state25830 [] cert25830
  · simp
  · decide
def state25831 := stateFrom [26, 9, 14, 4, 2, 0] 4836167716 1326466960
def cert25831 : SearchTree := .node [(5, .node [(3, .node [(10, .node [])]), (10, .node []), (27, .node [])]), (17, .node [(15, .node [])]), (22, .hole 0), (29, .hole 1), (32, .hole 2)]
theorem tree25831 : Closed state25831 := by
  apply closeTree state25831 [state25808, state25817, state25830] cert25831
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree25808
    · exact tree25817
    · exact tree25830
  · decide
def state25834 := stateFrom [9, 14, 4, 2, 0] 4836036644 1259357840
def cert25834 : SearchTree := .node [(26, .hole 0)]
theorem tree25834 : Closed state25834 := by
  apply closeTree state25834 [state25831] cert25834
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree25831
  · decide
def state25867 := stateFrom [33, 16, 15, 14, 4, 2, 0] 12897490950 3779060792
def cert25867 : SearchTree := .node [(10, .node [])]
theorem tree25867 : Closed state25867 := by
  apply closeTree state25867 [] cert25867
  · simp
  · decide
def state25868 := stateFrom [16, 15, 14, 4, 2, 0] 12897490950 1094575120
def cert25868 : SearchTree := .node [(11, .node [(10, .node [])]), (22, .node [(10, .node []), (21, .node [])]), (23, .node [(21, .node [])]), (33, .hole 0)]
theorem tree25868 : Closed state25868 := by
  apply closeTree state25868 [state25867] cert25868
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree25867
  · decide
def state25900 := stateFrom [33, 26, 15, 14, 4, 2, 0] 12897490950 3980256696
def cert25900 : SearchTree := .node [(10, .node []), (21, .node [])]
theorem tree25900 : Closed state25900 := by
  apply closeTree state25900 [] cert25900
  · simp
  · decide
def state25901 := stateFrom [26, 15, 14, 4, 2, 0] 12897490950 1161356560
def cert25901 : SearchTree := .node [(11, .node [(10, .node [])]), (22, .node [(10, .node []), (21, .node [])]), (23, .node [(21, .node [])]), (33, .hole 0)]
theorem tree25901 : Closed state25901 := by
  apply closeTree state25901 [state25900] cert25901
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree25900
  · decide
def state25903 := stateFrom [15, 14, 4, 2, 0] 12897490950 1094247440
def cert25903 : SearchTree := .node [(16, .hole 0), (26, .hole 1)]
theorem tree25903 : Closed state25903 := by
  apply closeTree state25903 [state25868, state25901] cert25903
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree25868
    · exact tree25901
  · decide
def state25940 := stateFrom [31, 16, 14, 4, 2, 0] 4434071684 3776267320
def cert25940 : SearchTree := .node []
theorem tree25940 : Closed state25940 := by
  apply closeTree state25940 [] cert25940
  · simp
  · decide
def state25947 := stateFrom [33, 16, 14, 4, 2, 0] 4836724772 11829330970
def cert25947 : SearchTree := .node []
theorem tree25947 : Closed state25947 := by
  apply closeTree state25947 [] cert25947
  · simp
  · decide
def state25948 := stateFrom [16, 14, 4, 2, 0] 4299165700 1091912720
def cert25948 : SearchTree := .node [(21, .node [(5, .node [(10, .node [])]), (17, .node [(10, .node [])]), (22, .node [])]), (27, .node [(11, .node [])]), (31, .hole 0), (33, .hole 1)]
theorem tree25948 : Closed state25948 := by
  apply closeTree state25948 [state25940, state25947] cert25948
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree25940
    · exact tree25947
  · decide
def state25977 := stateFrom [21, 14, 4, 2, 0] 4433514628 1094247440
def cert25977 : SearchTree := .node [(26, .node [(5, .node [(10, .node [])]), (17, .node [(10, .node [])]), (22, .node [(10, .node [])]), (27, .node [])])]
theorem tree25977 : Closed state25977 := by
  apply closeTree state25977 [] cert25977
  · simp
  · decide
def state25998 := stateFrom [26, 14, 4, 2, 0] 4299165700 1158694160
def cert25998 : SearchTree := .node [(27, .node [(11, .node [(10, .node [])]), (22, .node [])])]
theorem tree25998 : Closed state25998 := by
  apply closeTree state25998 [] cert25998
  · simp
  · decide
def state26006 := stateFrom [33, 14, 4, 2, 0] 4836593700 11829003290
def cert26006 : SearchTree := .node []
theorem tree26006 : Closed state26006 := by
  apply closeTree state26006 [] cert26006
  · simp
  · decide
def state26007 := stateFrom [14, 4, 2, 0] 4299165700 1091585040
def cert26007 : SearchTree := .node [(1, .node []), (5, .node []), (6, .node []), (9, .hole 0), (13, .node []), (15, .hole 1), (16, .hole 2), (21, .hole 3), (23, .node []), (26, .hole 4), (27, .node []), (30, .node []), (31, .node []), (33, .hole 5)]
theorem tree26007 : Closed state26007 := by
  apply closeTree state26007 [state25834, state25903, state25948, state25977, state25998, state26006] cert26007
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree25834
    · exact tree25903
    · exact tree25948
    · exact tree25977
    · exact tree25998
    · exact tree26006
  · decide
def state26089 := stateFrom [17, 15, 4, 2, 0] 4297072644 1082820624
def cert26089 : SearchTree := .node [(25, .node [(32, .node [(11, .node []), (22, .node [])])])]
theorem tree26089 : Closed state26089 := by
  apply closeTree state26089 [] cert26089
  · simp
  · decide
def state26093 := stateFrom [18, 15, 4, 2, 0] 6445621260 1083017232
def cert26093 : SearchTree := .node []
theorem tree26093 : Closed state26093 := by
  apply closeTree state26093 [] cert26093
  · simp
  · decide
def state26096 := stateFrom [22, 15, 4, 2, 0] 4431618180 1087952912
def cert26096 : SearchTree := .node []
theorem tree26096 : Closed state26096 := by
  apply closeTree state26096 [] cert26096
  · simp
  · decide
def state26101 := stateFrom [25, 15, 4, 2, 0] 4313850884 1116244496
def cert26101 : SearchTree := .node []
theorem tree26101 : Closed state26101 := by
  apply closeTree state26101 [] cert26101
  · simp
  · decide
def state26104 := stateFrom [28, 15, 4, 2, 0] 4313850884 1418234192
def cert26104 : SearchTree := .node []
theorem tree26104 : Closed state26104 := by
  apply closeTree state26104 [] cert26104
  · simp
  · decide
def state26105 := stateFrom [29, 15, 4, 2, 0] 4331692548 1753778352
def cert26105 : SearchTree := .node []
theorem tree26105 : Closed state26105 := by
  apply closeTree state26105 [] cert26105
  · simp
  · decide
end E34C.Sorted34
