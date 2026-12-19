import Sorted35Compact16Bundle

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state9841 := stateFrom [24, 5, 1, 0] 19335745554 1091110944
def cert9841 : SearchTree := .node [(6, .node []), (9, .node []), (17, .node []), (22, .node []), (25, .node []), (28, .node [])]
theorem tree9841 : Closed state9841 := by
  apply closeTree state9841 [] cert9841
  · simp
  · decide
def state9901 := stateFrom [25, 5, 1, 0] 19344132114 1108378656
def cert9901 : SearchTree := .node [(6, .node []), (9, .node []), (14, .node []), (16, .node []), (17, .node []), (21, .node []), (26, .node []), (29, .node [])]
theorem tree9901 : Closed state9901 := by
  apply closeTree state9901 [] cert9901
  · simp
  · decide
def state9959 := stateFrom [31, 16, 15, 26, 5, 1, 0] 19377687570 1144635936
def cert9959 : SearchTree := .node [(7, .node [(21, .node [])]), (21, .node [])]
theorem tree9959 : Closed state9959 := by
  apply closeTree state9959 [] cert9959
  · simp
  · decide
def state9965 := stateFrom [34, 16, 15, 26, 5, 1, 0] 19377687570 10406052708
def cert9965 : SearchTree := .node [(23, .node []), (33, .node [])]
theorem tree9965 : Closed state9965 := by
  apply closeTree state9965 [] cert9965
  · simp
  · decide
def state9966 := stateFrom [16, 15, 26, 5, 1, 0] 19377687570 1144635936
def cert9966 : SearchTree := .node [(10, .node [(21, .node [])]), (24, .node [(13, .node [(28, .node [])]), (23, .node []), (28, .node [])]), (31, .hole 0), (34, .hole 1)]
theorem tree9966 : Closed state9966 := by
  apply closeTree state9966 [state9959, state9965] cert9966
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree9959
    · exact tree9965
  · decide
def state9973 := stateFrom [15, 26, 5, 1, 0] 19377687570 1144046112
def cert9973 : SearchTree := .node [(16, .hole 0)]
theorem tree9973 : Closed state9973 := by
  apply closeTree state9973 [state9966] cert9973
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree9966
  · decide
def state10000 := stateFrom [26, 5, 1, 0] 19360908306 1142964768
def cert10000 : SearchTree := .node [(6, .node []), (9, .node []), (15, .hole 0), (16, .node []), (22, .node []), (27, .node []), (30, .node []), (33, .node [])]
theorem tree10000 : Closed state10000 := by
  apply closeTree state10000 [state9973] cert10000
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree9973
  · decide
def state10039 := stateFrom [27, 5, 1, 0] 19394462226 1212162336
def cert10039 : SearchTree := .node [(6, .node [(23, .node [])]), (23, .node []), (28, .node [])]
theorem tree10039 : Closed state10039 := by
  apply closeTree state10039 [] cert10039
  · simp
  · decide
def state10068 := stateFrom [28, 5, 1, 0] 19461570834 1350570144
def cert10068 : SearchTree := .node [(6, .node []), (13, .node []), (24, .node []), (25, .node []), (29, .node [])]
theorem tree10068 : Closed state10068 := by
  apply closeTree state10068 [] cert10068
  · simp
  · decide
def state10113 := stateFrom [29, 5, 1, 0] 19595788434 1627392096
def cert10113 : SearchTree := .node [(6, .node []), (9, .node []), (12, .node []), (17, .node []), (22, .node []), (26, .node []), (30, .node []), (33, .node [])]
theorem tree10113 : Closed state10113 := by
  apply closeTree state10113 [] cert10113
  · simp
  · decide
def state10156 := stateFrom [30, 5, 1, 0] 19864223826 1107297312
def cert10156 : SearchTree := .node [(9, .node []), (11, .node []), (12, .node []), (24, .node []), (26, .node []), (28, .node [])]
theorem tree10156 : Closed state10156 := by
  apply closeTree state10156 [] cert10156
  · simp
  · decide
def state10202 := stateFrom [34, 23, 6, 32, 5, 1, 0] 19394855442 14927542764
def cert10202 : SearchTree := .node [(8, .node []), (16, .node [])]
theorem tree10202 : Closed state10202 := by
  apply closeTree state10202 [] cert10202
  · simp
  · decide
def state10203 := stateFrom [23, 6, 32, 5, 1, 0] 19394855442 6052393320
def cert10203 : SearchTree := .node [(17, .node [(8, .node []), (13, .node [])]), (26, .node [(8, .node []), (25, .node [])]), (34, .hole 0)]
theorem tree10203 : Closed state10203 := by
  apply closeTree state10203 [state10202] cert10203
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree10202
  · decide
def state10207 := stateFrom [6, 32, 5, 1, 0] 19394462226 6039798120
def cert10207 : SearchTree := .node [(19, .node [(13, .node [])]), (23, .hole 0)]
theorem tree10207 : Closed state10207 := by
  apply closeTree state10207 [state10203] cert10207
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree10203
  · decide
def state10276 := stateFrom [14, 32, 5, 1, 0] 19394855442 5509243176
def cert10276 : SearchTree := .node [(23, .node [(17, .node [(8, .node [])]), (26, .node [(8, .node []), (30, .node [])]), (34, .node [])])]
theorem tree10276 : Closed state10276 := by
  apply closeTree state10276 [] cert10276
  · simp
  · decide
def state10292 := stateFrom [17, 32, 5, 1, 0] 19336826898 5503910184
def cert10292 : SearchTree := .node [(28, .node [])]
theorem tree10292 : Closed state10292 := by
  apply closeTree state10292 [] cert10292
  · simp
  · decide
def state10316 := stateFrom [18, 32, 5, 1, 0] 19333668882 5503320360
def cert10316 : SearchTree := .node [(19, .node [(13, .node [(12, .node [])]), (21, .node [(7, .node [])])])]
theorem tree10316 : Closed state10316 := by
  apply closeTree state10316 [] cert10316
  · simp
  · decide
def state10327 := stateFrom [21, 32, 5, 1, 0] 19344721938 5506122024
def cert10327 : SearchTree := .node []
theorem tree10327 : Closed state10327 := by
  apply closeTree state10327 [] cert10327
  · simp
  · decide
def state10331 := stateFrom [22, 32, 5, 1, 0] 19361301522 5509243176
def cert10331 : SearchTree := .node []
theorem tree10331 : Closed state10331 := by
  apply closeTree state10331 [] cert10331
  · simp
  · decide
def state10335 := stateFrom [23, 32, 5, 1, 0] 19394855442 5515522344
def cert10335 : SearchTree := .node []
theorem tree10335 : Closed state10335 := by
  apply closeTree state10335 [] cert10335
  · simp
  · decide
def state10337 := stateFrom [25, 32, 5, 1, 0] 19596869778 5553261864
def cert10337 : SearchTree := .node []
theorem tree10337 : Closed state10337 := by
  apply closeTree state10337 [] cert10337
  · simp
  · decide
def state10340 := stateFrom [28, 32, 5, 1, 0] 19335745554 5771362728
def cert10340 : SearchTree := .node []
theorem tree10340 : Closed state10340 := by
  apply closeTree state10340 [] cert10340
  · simp
  · decide
def state10341 := stateFrom [30, 32, 5, 1, 0] 27950842902 6039798120
def cert10341 : SearchTree := .node []
theorem tree10341 : Closed state10341 := by
  apply closeTree state10341 [] cert10341
  · simp
  · decide
def state10342 := stateFrom [33, 32, 5, 1, 0] 19595788434 14092861740
def cert10342 : SearchTree := .node []
theorem tree10342 : Closed state10342 := by
  apply closeTree state10342 [] cert10342
  · simp
  · decide
def state10343 := stateFrom [32, 5, 1, 0] 19327352850 5502927144
def cert10343 : SearchTree := .node [(6, .hole 0), (7, .node []), (9, .node [(21, .node []), (28, .node [(23, .node [])])]), (12, .node []), (14, .hole 1), (15, .node []), (17, .hole 2), (18, .hole 3), (19, .node []), (21, .hole 4), (22, .hole 5), (23, .hole 6), (25, .hole 7), (28, .hole 8), (30, .hole 9), (33, .hole 10)]
theorem tree10343 : Closed state10343 := by
  apply closeTree state10343 [state10207, state10276, state10292, state10316, state10327, state10331, state10335, state10337, state10340, state10341, state10342] cert10343
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree10207
    · exact tree10276
    · exact tree10292
    · exact tree10316
    · exact tree10327
    · exact tree10331
    · exact tree10335
    · exact tree10337
    · exact tree10340
    · exact tree10341
    · exact tree10342
  · decide
def state10394 := stateFrom [33, 5, 1, 0] 23622320154 9932112036
def cert10394 : SearchTree := .node [(6, .node []), (8, .node []), (9, .node []), (19, .node []), (29, .node []), (30, .node [])]
theorem tree10394 : Closed state10394 := by
  apply closeTree state10394 [] cert10394
  · simp
  · decide
def state10395 := stateFrom [5, 1, 0] 19327352850 1073741856
def cert10395 : SearchTree := .node [(7, .hole 0), (8, .node [(6, .node []), (9, .node []), (12, .node []), (15, .node []), (24, .node []), (33, .node [])]), (10, .hole 1), (11, .hole 2), (12, .hole 3), (13, .hole 4), (14, .hole 5), (15, .hole 6), (16, .hole 7), (17, .hole 8), (19, .hole 9), (20, .hole 10), (21, .hole 11), (22, .hole 12), (23, .hole 13), (24, .hole 14), (25, .hole 15), (26, .hole 16), (27, .hole 17), (28, .hole 18), (29, .hole 19), (30, .hole 20), (32, .hole 21), (33, .hole 22)]
theorem tree10395 : Closed state10395 := by
  apply closeTree state10395 [state8917, state9103, state9186, state9264, state9310, state9346, state9407, state9456, state9497, state9561, state9708, state9757, state9780, state9806, state9841, state9901, state10000, state10039, state10068, state10113, state10156, state10343, state10394] cert10395
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree8917
    · exact tree9103
    · exact tree9186
    · exact tree9264
    · exact tree9310
    · exact tree9346
    · exact tree9407
    · exact tree9456
    · exact tree9497
    · exact tree9561
    · exact tree9708
    · exact tree9757
    · exact tree9780
    · exact tree9806
    · exact tree9841
    · exact tree9901
    · exact tree10000
    · exact tree10039
    · exact tree10068
    · exact tree10113
    · exact tree10156
    · exact tree10343
    · exact tree10394
  · decide
end E34C.Sorted35

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state10502 := stateFrom [30, 14, 10, 9, 6, 1, 0] 20535312690 4957269576
def cert10502 : SearchTree := .node [(3, .node [(26, .node []), (29, .node [])]), (26, .node []), (29, .node [])]
theorem tree10502 : Closed state10502 := by
  apply closeTree state10502 [] cert10502
  · simp
  · decide
def state10512 := stateFrom [34, 14, 10, 9, 6, 1, 0] 20535312690 13815049932
def cert10512 : SearchTree := .node [(3, .node [(26, .node []), (29, .node [])]), (26, .node []), (29, .node [])]
theorem tree10512 : Closed state10512 := by
  apply closeTree state10512 [] cert10512
  · simp
  · decide
def state10513 := stateFrom [14, 10, 9, 6, 1, 0] 20535312690 4938819144
def cert10513 : SearchTree := .node [(27, .node [(23, .node [(26, .node [])]), (26, .node [])]), (30, .hole 0), (34, .hole 1)]
theorem tree10513 : Closed state10513 := by
  apply closeTree state10513 [state10502, state10512] cert10513
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree10502
    · exact tree10512
  · decide
def state10520 := stateFrom [10, 9, 6, 1, 0] 20535312690 4932503112
def cert10520 : SearchTree := .node [(11, .node []), (14, .hole 0)]
theorem tree10520 : Closed state10520 := by
  apply closeTree state10520 [state10513] cert10520
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree10513
  · decide
def state10549 := stateFrom [25, 9, 6, 1, 0] 18388418850 4949282376
def cert10549 : SearchTree := .node []
theorem tree10549 : Closed state10549 := by
  apply closeTree state10549 [] cert10549
  · simp
  · decide
def state10552 := stateFrom [33, 9, 6, 1, 0] 18404608290 13488882252
def cert10552 : SearchTree := .node []
theorem tree10552 : Closed state10552 := by
  apply closeTree state10552 [] cert10552
  · simp
  · decide
def state10553 := stateFrom [9, 6, 1, 0] 18387829026 4898947656
def cert10553 : SearchTree := .node [(4, .node [(11, .node [])]), (7, .node [(11, .node [])]), (10, .hole 0), (11, .node []), (13, .node []), (14, .node []), (17, .node []), (25, .hole 1), (33, .hole 2)]
theorem tree10553 : Closed state10553 := by
  apply closeTree state10553 [state10520, state10549, state10552] cert10553
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree10520
    · exact tree10549
    · exact tree10552
  · decide
def state10624 := stateFrom [19, 10, 6, 1, 0] 18324922914 2718893136
def cert10624 : SearchTree := .node [(32, .node [(13, .node []), (22, .node [])])]
theorem tree10624 : Closed state10624 := by
  apply closeTree state10624 [] cert10624
  · simp
  · decide
def state10630 := stateFrom [25, 10, 6, 1, 0] 18322391586 2734689360
def cert10630 : SearchTree := .node []
theorem tree10630 : Closed state10630 := by
  apply closeTree state10630 [] cert10630
  · simp
  · decide
def state10632 := stateFrom [28, 10, 6, 1, 0] 18325316130 3120563664
def cert10632 : SearchTree := .node []
theorem tree10632 : Closed state10632 := by
  apply closeTree state10632 [] cert10632
  · simp
  · decide
def state10635 := stateFrom [32, 10, 6, 1, 0] 18324922914 7012877400
def cert10635 : SearchTree := .node []
theorem tree10635 : Closed state10635 := by
  apply closeTree state10635 [] cert10635
  · simp
  · decide
def state10637 := stateFrom [10, 6, 1, 0] 18320720418 2717910096
def cert10637 : SearchTree := .node [(7, .node [(8, .node [(30, .node [(28, .node [])])])]), (8, .node [(11, .node [])]), (11, .node []), (15, .node []), (19, .hole 0), (25, .hole 1), (28, .hole 2), (32, .hole 3)]
theorem tree10637 : Closed state10637 := by
  apply closeTree state10637 [state10624, state10630, state10632, state10635] cert10637
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree10624
    · exact tree10630
    · exact tree10632
    · exact tree10635
  · decide
def state10684 := stateFrom [17, 7, 12, 6, 1, 0] 18303945762 814682304
def cert10684 : SearchTree := .node [(10, .node [(15, .node [(21, .node [])]), (20, .node []), (21, .node [])]), (24, .node [(19, .node []), (29, .node [])])]
theorem tree10684 : Closed state10684 := by
  apply closeTree state10684 [] cert10684
  · simp
  · decide
def state10701 := stateFrom [7, 12, 6, 1, 0] 18270390306 813699264
def cert10701 : SearchTree := .node [(8, .node []), (9, .node []), (17, .hole 0), (23, .node [])]
theorem tree10701 : Closed state10701 := by
  apply closeTree state10701 [state10684] cert10701
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree10684
  · decide
def state10761 := stateFrom [23, 12, 6, 1, 0] 18270783522 549466176
def cert10761 : SearchTree := .node []
theorem tree10761 : Closed state10761 := by
  apply closeTree state10761 [] cert10761
  · simp
  · decide
def state10765 := stateFrom [26, 12, 6, 1, 0] 18273585186 645928512
def cert10765 : SearchTree := .node []
theorem tree10765 : Closed state10765 := by
  apply closeTree state10765 [] cert10765
  · simp
  · decide
def state10770 := stateFrom [12, 6, 1, 0] 18270390306 545263680
def cert10770 : SearchTree := .node [(4, .node []), (7, .hole 0), (8, .node []), (9, .node []), (10, .node []), (13, .node []), (16, .node []), (17, .node []), (19, .node []), (23, .hole 1), (26, .hole 2)]
theorem tree10770 : Closed state10770 := by
  apply closeTree state10770 [state10701, state10761, state10765] cert10770
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree10701
    · exact tree10761
    · exact tree10765
  · decide
def state10810 := stateFrom [13, 6, 1, 0] 18262003746 809509056
def cert10810 : SearchTree := .node [(8, .node []), (11, .node []), (18, .node []), (25, .node []), (29, .node [])]
theorem tree10810 : Closed state10810 := by
  apply closeTree state10810 [] cert10810
  · simp
  · decide
def state10854 := stateFrom [14, 6, 1, 0] 18257813538 673202496
def cert10854 : SearchTree := .node [(9, .node []), (10, .node []), (15, .node [(19, .node [(22, .node [(17, .node [])])])]), (19, .node []), (32, .node [])]
theorem tree10854 : Closed state10854 := by
  apply closeTree state10854 [] cert10854
  · simp
  · decide
def state10897 := stateFrom [30, 11, 10, 15, 6, 1, 0] 20403208242 655986240
def cert10897 : SearchTree := .node [(26, .node [])]
theorem tree10897 : Closed state10897 := by
  apply closeTree state10897 [] cert10897
  · simp
  · decide
def state10904 := stateFrom [34, 11, 10, 15, 6, 1, 0] 20403208242 9522749124
def cert10904 : SearchTree := .node [(3, .node []), (33, .node [])]
theorem tree10904 : Closed state10904 := by
  apply closeTree state10904 [] cert10904
  · simp
  · decide
def state10905 := stateFrom [11, 10, 15, 6, 1, 0] 20403208242 655396416
def cert10905 : SearchTree := .node [(4, .node [(3, .node []), (8, .node [])]), (21, .node [(17, .node [(26, .node [])]), (26, .node [])]), (30, .hole 0), (34, .hole 1)]
theorem tree10905 : Closed state10905 := by
  apply closeTree state10905 [state10897, state10904] cert10905
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree10897
    · exact tree10904
  · decide
def state10913 := stateFrom [10, 15, 6, 1, 0] 20403208242 638617152
def cert10913 : SearchTree := .node [(11, .hole 0)]
theorem tree10913 : Closed state10913 := by
  apply closeTree state10913 [state10905] cert10913
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree10905
  · decide
def state10946 := stateFrom [15, 6, 1, 0] 18255724578 605061696
def cert10946 : SearchTree := .node [(7, .node []), (10, .hole 0), (11, .node []), (16, .node []), (20, .node []), (28, .node [])]
theorem tree10946 : Closed state10946 := by
  apply closeTree state10946 [state10913] cert10946
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree10913
  · decide
def state10992 := stateFrom [16, 6, 1, 0] 18254692386 571016256
def cert10992 : SearchTree := .node [(7, .node [(11, .node [(30, .node [])])]), (11, .node []), (17, .node []), (27, .node [])]
theorem tree10992 : Closed state10992 := by
  apply closeTree state10992 [] cert10992
  · simp
  · decide
def state11024 := stateFrom [17, 6, 1, 0] 18254200866 554043456
def cert11024 : SearchTree := .node [(7, .node []), (18, .node []), (22, .node []), (25, .node []), (29, .node []), (33, .node [])]
theorem tree11024 : Closed state11024 := by
  apply closeTree state11024 [] cert11024
  · simp
  · decide
def state11082 := stateFrom [23, 19, 6, 1, 0] 20401487922 550056000
def cert11082 : SearchTree := .node [(24, .node [(30, .node [(12, .node []), (13, .node [])])])]
theorem tree11082 : Closed state11082 := by
  apply closeTree state11082 [] cert11082
  · simp
  · decide
end E34C.Sorted35
