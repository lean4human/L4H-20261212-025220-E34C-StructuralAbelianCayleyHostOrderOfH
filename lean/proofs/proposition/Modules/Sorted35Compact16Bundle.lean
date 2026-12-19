import Sorted35Compact14Bundle

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state8614 := stateFrom [28, 4, 1, 0] 21609054474 2432698512
def cert8614 : SearchTree := .node [(5, .node []), (7, .node []), (12, .hole 0), (16, .node []), (29, .node []), (31, .node [])]
theorem tree8614 : Closed state8614 := by
  apply closeTree state8614 [state8595] cert8614
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree8595
  · decide
def state8658 := stateFrom [29, 4, 1, 0] 21743272074 2717910096
def cert8658 : SearchTree := .node [(5, .node []), (11, .node []), (18, .node []), (22, .node []), (26, .node []), (30, .node []), (31, .node [])]
theorem tree8658 : Closed state8658 := by
  apply closeTree state8658 [] cert8658
  · simp
  · decide
def state8695 := stateFrom [30, 4, 1, 0] 22011707466 3288334896
def cert8695 : SearchTree := .node [(5, .node []), (10, .node []), (24, .node []), (27, .node []), (28, .node []), (31, .node [])]
theorem tree8695 : Closed state8695 := by
  apply closeTree state8695 [] cert8695
  · simp
  · decide
def state8733 := stateFrom [31, 4, 1, 0] 22548578346 2281701648
def cert8733 : SearchTree := .node [(7, .node []), (9, .node []), (26, .node []), (28, .node []), (29, .node [])]
theorem tree8733 : Closed state8733 := by
  apply closeTree state8733 [] cert8733
  · simp
  · decide
def state8790 := stateFrom [9, 33, 4, 1, 0] 22565357610 11475616596
def cert8790 : SearchTree := .node []
theorem tree8790 : Closed state8790 := by
  apply closeTree state8790 [] cert8790
  · simp
  · decide
def state8799 := stateFrom [11, 33, 4, 1, 0] 21747474570 11324623956
def cert8799 : SearchTree := .node []
theorem tree8799 : Closed state8799 := by
  apply closeTree state8799 [] cert8799
  · simp
  · decide
def state8807 := stateFrom [13, 33, 4, 1, 0] 21543027210 11286884436
def cert8807 : SearchTree := .node []
theorem tree8807 : Closed state8807 := by
  apply closeTree state8807 [] cert8807
  · simp
  · decide
def state8814 := stateFrom [14, 33, 4, 1, 0] 21508981770 11280605268
def cert8814 : SearchTree := .node []
theorem tree8814 : Closed state8814 := by
  apply closeTree state8814 [] cert8814
  · simp
  · decide
def state8820 := stateFrom [15, 33, 4, 1, 0] 21492008970 11277484116
def cert8820 : SearchTree := .node []
theorem tree8820 : Closed state8820 := by
  apply closeTree state8820 [] cert8820
  · simp
  · decide
def state8825 := stateFrom [16, 33, 4, 1, 0] 21483622410 11275960404
def cert8825 : SearchTree := .node []
theorem tree8825 : Closed state8825 := by
  apply closeTree state8825 [] cert8825
  · simp
  · decide
def state8844 := stateFrom [18, 33, 4, 1, 0] 21478031370 11274682452
def cert8844 : SearchTree := .node [(19, .node [(14, .node [(28, .node []), (29, .node [])])])]
theorem tree8844 : Closed state8844 := by
  apply closeTree state8844 [] cert8844
  · simp
  · decide
def state8849 := stateFrom [19, 33, 4, 1, 0] 21478031370 11275272276
def cert8849 : SearchTree := .node []
theorem tree8849 : Closed state8849 := by
  apply closeTree state8849 [] cert8849
  · simp
  · decide
def state8853 := stateFrom [21, 33, 4, 1, 0] 21483622410 11277484116
def cert8853 : SearchTree := .node []
theorem tree8853 : Closed state8853 := by
  apply closeTree state8853 [] cert8853
  · simp
  · decide
def state8856 := stateFrom [22, 33, 4, 1, 0] 21492008970 11280605268
def cert8856 : SearchTree := .node []
theorem tree8856 : Closed state8856 := by
  apply closeTree state8856 [] cert8856
  · simp
  · decide
def state8860 := stateFrom [23, 33, 4, 1, 0] 21508981770 11286884436
def cert8860 : SearchTree := .node []
theorem tree8860 : Closed state8860 := by
  apply closeTree state8860 [] cert8860
  · simp
  · decide
def state8862 := stateFrom [24, 33, 4, 1, 0] 21543027210 11299461204
def cert8862 : SearchTree := .node []
theorem tree8862 : Closed state8862 := by
  apply closeTree state8862 [] cert8862
  · simp
  · decide
def state8864 := stateFrom [26, 33, 4, 1, 0] 21747474570 11374954068
def cert8864 : SearchTree := .node []
theorem tree8864 : Closed state8864 := by
  apply closeTree state8864 [] cert8864
  · simp
  · decide
def state8865 := stateFrom [28, 33, 4, 1, 0] 22565357610 11676942804
def cert8865 : SearchTree := .node []
theorem tree8865 : Closed state8865 := by
  apply closeTree state8865 [] cert8865
  · simp
  · decide
def state8866 := stateFrom [30, 33, 4, 1, 0] 21541945866 12348031092
def cert8866 : SearchTree := .node []
theorem tree8866 : Closed state8866 := by
  apply closeTree state8866 [] cert8866
  · simp
  · decide
def state8867 := stateFrom [33, 4, 1, 0] 21474836490 11274289236
def cert8867 : SearchTree := .node [(5, .node []), (7, .node [(30, .node [(9, .node []), (12, .node [(11, .node [(15, .node [])]), (15, .node [])])])]), (9, .hole 0), (11, .hole 1), (13, .hole 2), (14, .hole 3), (15, .hole 4), (16, .hole 5), (18, .hole 6), (19, .hole 7), (21, .hole 8), (22, .hole 9), (23, .hole 10), (24, .hole 11), (26, .hole 12), (28, .hole 13), (30, .hole 14)]
theorem tree8867 : Closed state8867 := by
  apply closeTree state8867 [state8790, state8799, state8807, state8814, state8820, state8825, state8844, state8849, state8853, state8856, state8860, state8862, state8864, state8865, state8866] cert8867
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree8790
    · exact tree8799
    · exact tree8807
    · exact tree8814
    · exact tree8820
    · exact tree8825
    · exact tree8844
    · exact tree8849
    · exact tree8853
    · exact tree8856
    · exact tree8860
    · exact tree8862
    · exact tree8864
    · exact tree8865
    · exact tree8866
  · decide
def state8868 := stateFrom [4, 1, 0] 21474836490 2147483664
def cert8868 : SearchTree := .node [(6, .node [(7, .node []), (9, .node []), (11, .node []), (22, .node []), (23, .node [])]), (8, .hole 0), (9, .hole 1), (10, .hole 2), (11, .hole 3), (12, .hole 4), (13, .hole 5), (14, .hole 6), (15, .hole 7), (16, .hole 8), (17, .hole 9), (19, .hole 10), (21, .hole 11), (22, .hole 12), (23, .hole 13), (24, .hole 14), (25, .hole 15), (26, .hole 16), (27, .hole 17), (28, .hole 18), (29, .hole 19), (30, .hole 20), (31, .hole 21), (33, .hole 22)]
theorem tree8868 : Closed state8868 := by
  apply closeTree state8868 [state7588, state7668, state7712, state7750, state7810, state7863, state7947, state7983, state8039, state8090, state8164, state8251, state8291, state8334, state8404, state8449, state8514, state8548, state8614, state8658, state8695, state8733, state8867] cert8868
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree7588
    · exact tree7668
    · exact tree7712
    · exact tree7750
    · exact tree7810
    · exact tree7863
    · exact tree7947
    · exact tree7983
    · exact tree8039
    · exact tree8090
    · exact tree8164
    · exact tree8251
    · exact tree8291
    · exact tree8334
    · exact tree8404
    · exact tree8449
    · exact tree8514
    · exact tree8548
    · exact tree8614
    · exact tree8658
    · exact tree8695
    · exact tree8733
    · exact tree8867
  · decide
def state8900 := stateFrom [11, 7, 5, 1, 0] 19864223826 9982446756
def cert8900 : SearchTree := .node []
theorem tree8900 : Closed state8900 := by
  apply closeTree state8900 [] cert8900
  · simp
  · decide
def state8904 := stateFrom [13, 7, 5, 1, 0] 19998441810 9944707236
def cert8904 : SearchTree := .node []
theorem tree8904 : Closed state8904 := by
  apply closeTree state8904 [] cert8904
  · simp
  · decide
def state8917 := stateFrom [7, 5, 1, 0] 19864223826 9932112036
def cert8917 : SearchTree := .node [(8, .node [(11, .node [(29, .node [(26, .node []), (28, .node [])]), (31, .node [(27, .node []), (28, .node [])])])]), (11, .hole 0), (13, .hole 1)]
theorem tree8917 : Closed state8917 := by
  apply closeTree state8917 [state8900, state8904] cert8917
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree8900
    · exact tree8904
  · decide
def state9011 := stateFrom [34, 14, 6, 10, 5, 1, 0] 19528680210 10526715108
def cert9011 : SearchTree := .node [(3, .node []), (30, .node [])]
theorem tree9011 : Closed state9011 := by
  apply closeTree state9011 [] cert9011
  · simp
  · decide
def state9012 := stateFrom [14, 6, 10, 5, 1, 0] 19528680210 1650484320
def cert9012 : SearchTree := .node [(8, .node [(12, .node []), (16, .node []), (17, .node [])]), (26, .node [(17, .node []), (30, .node [])]), (34, .hole 0)]
theorem tree9012 : Closed state9012 := by
  apply closeTree state9012 [state9011] cert9012
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree9011
  · decide
def state9029 := stateFrom [6, 10, 5, 1, 0] 19394462226 1644168288
def cert9029 : SearchTree := .node [(7, .node []), (8, .node []), (14, .hole 0), (19, .node [(13, .node [])])]
theorem tree9029 : Closed state9029 := by
  apply closeTree state9029 [state9012] cert9029
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree9012
  · decide
def state9094 := stateFrom [22, 10, 5, 1, 0] 19403248146 1113613344
def cert9094 : SearchTree := .node []
theorem tree9094 : Closed state9094 := by
  apply closeTree state9094 [] cert9094
  · simp
  · decide
def state9098 := stateFrom [25, 10, 5, 1, 0] 19395543570 1124076576
def cert9098 : SearchTree := .node []
theorem tree9098 : Closed state9098 := by
  apply closeTree state9098 [] cert9098
  · simp
  · decide
def state9100 := stateFrom [28, 10, 5, 1, 0] 19403248146 1509950880
def cert9100 : SearchTree := .node []
theorem tree9100 : Closed state9100 := by
  apply closeTree state9100 [] cert9100
  · simp
  · decide
def state9103 := stateFrom [10, 5, 1, 0] 19394462226 1107297312
def cert9103 : SearchTree := .node [(6, .hole 0), (7, .node [(8, .node [])]), (8, .node []), (11, .node []), (12, .node []), (14, .node []), (18, .node []), (19, .node []), (22, .hole 1), (25, .hole 2), (28, .hole 3)]
theorem tree9103 : Closed state9103 := by
  apply closeTree state9103 [state9029, state9094, state9098, state9100] cert9103
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree9029
    · exact tree9094
    · exact tree9098
    · exact tree9100
  · decide
def state9135 := stateFrom [33, 9, 7, 11, 5, 1, 0] 27950842902 6396324840
def cert9135 : SearchTree := .node [(23, .node []), (29, .node [])]
theorem tree9135 : Closed state9135 := by
  apply closeTree state9135 [] cert9135
  · simp
  · decide
def state9136 := stateFrom [9, 7, 11, 5, 1, 0] 27950842902 2097155040
def cert9136 : SearchTree := .node [(25, .node [(23, .node []), (27, .node []), (29, .node [])]), (31, .node [(27, .node []), (29, .node [])]), (33, .hole 0)]
theorem tree9136 : Closed state9136 := by
  apply closeTree state9136 [state9135] cert9136
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree9135
  · decide
def state9143 := stateFrom [7, 11, 5, 1, 0] 27950842902 1895827680
def cert9143 : SearchTree := .node [(8, .node [(31, .node [(28, .node []), (29, .node [])])]), (9, .hole 0)]
theorem tree9143 : Closed state9143 := by
  apply closeTree state9143 [state9136] cert9143
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree9136
  · decide
def state9184 := stateFrom [30, 11, 5, 1, 0] 19361498130 1627392096
def cert9184 : SearchTree := .node []
theorem tree9184 : Closed state9184 := by
  apply closeTree state9184 [] cert9184
  · simp
  · decide
def state9186 := stateFrom [11, 5, 1, 0] 19360908306 1627392096
def cert9186 : SearchTree := .node [(7, .hole 0), (8, .node [(9, .node [(31, .node [(28, .node []), (29, .node [])])])]), (9, .node []), (15, .node []), (21, .node []), (30, .hole 1)]
theorem tree9186 : Closed state9186 := by
  apply closeTree state9186 [state9143, state9184] cert9186
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree9143
    · exact tree9184
  · decide
end E34C.Sorted35

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state9216 := stateFrom [31, 9, 8, 12, 5, 1, 0] 23639099418 1556689824
def cert9216 : SearchTree := .node [(27, .node []), (28, .node [(30, .node [])]), (30, .node [])]
theorem tree9216 : Closed state9216 := by
  apply closeTree state9216 [] cert9216
  · simp
  · decide
def state9221 := stateFrom [9, 8, 12, 5, 1, 0] 23639099418 1551897504
def cert9221 : SearchTree := .node [(3, .node [(14, .node [])]), (24, .node [(27, .node []), (28, .node [])]), (31, .hole 0), (34, .node [(30, .node [])])]
theorem tree9221 : Closed state9221 := by
  apply closeTree state9221 [state9216] cert9221
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree9216
  · decide
def state9230 := stateFrom [8, 12, 5, 1, 0] 23639099418 1484788128
def cert9230 : SearchTree := .node [(9, .hole 0)]
theorem tree9230 : Closed state9230 := by
  apply closeTree state9230 [state9221] cert9230
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree9221
  · decide
def state9264 := stateFrom [12, 5, 1, 0] 19344132114 1350570144
def cert9264 : SearchTree := .node [(8, .hole 0), (9, .node []), (13, .node []), (16, .node []), (23, .node []), (29, .node [])]
theorem tree9264 : Closed state9264 := by
  apply closeTree state9264 [state9230] cert9264
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree9230
  · decide
def state9310 := stateFrom [13, 5, 1, 0] 19335745554 1212162336
def cert9310 : SearchTree := .node [(6, .node []), (9, .node []), (11, .node []), (14, .node []), (17, .node []), (25, .node []), (28, .node [])]
theorem tree9310 : Closed state9310 := by
  apply closeTree state9310 [] cert9310
  · simp
  · decide
def state9346 := stateFrom [14, 5, 1, 0] 19331555346 1142964768
def cert9346 : SearchTree := .node [(6, .node []), (15, .node []), (18, .node []), (27, .node [])]
theorem tree9346 : Closed state9346 := by
  apply closeTree state9346 [] cert9346
  · simp
  · decide
def state9406 := stateFrom [33, 15, 5, 1, 0] 19598295186 13993280556
def cert9406 : SearchTree := .node []
theorem tree9406 : Closed state9406 := by
  apply closeTree state9406 [] cert9406
  · simp
  · decide
def state9407 := stateFrom [15, 5, 1, 0] 19329466386 1108378656
def cert9407 : SearchTree := .node [(6, .node []), (9, .node []), (11, .node []), (12, .node []), (16, .node []), (19, .node []), (26, .node []), (29, .node []), (33, .hole 0)]
theorem tree9407 : Closed state9407 := by
  apply closeTree state9407 [state9406] cert9407
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree9406
  · decide
def state9456 := stateFrom [16, 5, 1, 0] 19328434194 1091110944
def cert9456 : SearchTree := .node [(6, .node []), (9, .node []), (12, .node []), (13, .node []), (17, .node []), (25, .node []), (28, .node []), (30, .node [])]
theorem tree9456 : Closed state9456 := by
  apply closeTree state9456 [] cert9456
  · simp
  · decide
def state9497 := stateFrom [17, 5, 1, 0] 19327942674 1082527776
def cert9497 : SearchTree := .node [(13, .node [(21, .node [(8, .node [])])]), (18, .node []), (21, .node []), (24, .node []), (25, .node []), (33, .node [])]
theorem tree9497 : Closed state9497 := by
  apply closeTree state9497 [] cert9497
  · simp
  · decide
def state9553 := stateFrom [22, 19, 5, 1, 0] 23622713370 1080647712
def cert9553 : SearchTree := .node [(23, .node [(3, .node [(7, .node [])]), (17, .node [(13, .node []), (14, .node [])]), (34, .node [(30, .node [])])])]
theorem tree9553 : Closed state9553 := by
  apply closeTree state9553 [] cert9553
  · simp
  · decide
def state9561 := stateFrom [19, 5, 1, 0] 19327746066 1076445216
def cert9561 : SearchTree := .node [(6, .node []), (9, .node []), (15, .node []), (22, .hole 0), (23, .node [])]
theorem tree9561 : Closed state9561 := by
  apply closeTree state9561 [state9553] cert9561
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree9553
  · decide
def state9629 := stateFrom [18, 20, 5, 1, 0] 27922079766 1075216416
def cert9629 : SearchTree := .node []
theorem tree9629 : Closed state9629 := by
  apply closeTree state9629 [] cert9629
  · simp
  · decide
def state9676 := stateFrom [24, 21, 20, 5, 1, 0] 23622909978 1102108704
def cert9676 : SearchTree := .node [(3, .node [(7, .node [])]), (31, .node [(12, .node []), (15, .node [])]), (34, .node [(15, .node [])])]
theorem tree9676 : Closed state9676 := by
  apply closeTree state9676 [] cert9676
  · simp
  · decide
def state9681 := stateFrom [21, 20, 5, 1, 0] 19327942674 1076936736
def cert9681 : SearchTree := .node [(22, .node [(33, .node [(15, .node [])])]), (23, .node []), (24, .hole 0)]
theorem tree9681 : Closed state9681 := by
  apply closeTree state9681 [state9676] cert9681
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree9676
  · decide
def state9691 := stateFrom [22, 20, 5, 1, 0] 27918270486 1081139232
def cert9691 : SearchTree := .node [(23, .node []), (24, .node [])]
theorem tree9691 : Closed state9691 := by
  apply closeTree state9691 [] cert9691
  · simp
  · decide
def state9698 := stateFrom [23, 20, 5, 1, 0] 23623303194 1087418400
def cert9698 : SearchTree := .node [(24, .node [])]
theorem tree9698 : Closed state9698 := by
  apply closeTree state9698 [] cert9698
  · simp
  · decide
def state9702 := stateFrom [24, 20, 5, 1, 0] 19327942674 1099995168
def cert9702 : SearchTree := .node []
theorem tree9702 : Closed state9702 := by
  apply closeTree state9702 [] cert9702
  · simp
  · decide
def state9706 := stateFrom [30, 20, 5, 1, 0] 19361498130 1611694176
def cert9706 : SearchTree := .node []
theorem tree9706 : Closed state9706 := by
  apply closeTree state9706 [] cert9706
  · simp
  · decide
def state9708 := stateFrom [20, 5, 1, 0] 19327942674 1074823200
def cert9708 : SearchTree := .node [(6, .node []), (8, .node []), (9, .node [(21, .node [])]), (12, .node [(13, .node [])]), (13, .node [(21, .node [])]), (18, .hole 0), (21, .hole 1), (22, .hole 2), (23, .hole 3), (24, .hole 4), (30, .hole 5)]
theorem tree9708 : Closed state9708 := by
  apply closeTree state9708 [state9629, state9681, state9691, state9698, state9702, state9706] cert9708
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree9629
    · exact tree9681
    · exact tree9691
    · exact tree9698
    · exact tree9702
    · exact tree9706
  · decide
def state9755 := stateFrom [30, 21, 5, 1, 0] 19429099026 1613316192
def cert9755 : SearchTree := .node []
theorem tree9755 : Closed state9755 := by
  apply closeTree state9755 [] cert9755
  · simp
  · decide
def state9757 := stateFrom [21, 5, 1, 0] 19328434194 1076445216
def cert9757 : SearchTree := .node [(6, .node []), (9, .node []), (13, .node []), (17, .node []), (22, .node [(23, .node [])]), (23, .node []), (25, .node []), (30, .hole 0)]
theorem tree9757 : Closed state9757 := by
  apply closeTree state9757 [state9755] cert9757
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree9755
  · decide
def state9780 := stateFrom [22, 5, 1, 0] 19329466386 1078337568
def cert9780 : SearchTree := .node [(8, .node []), (19, .node []), (26, .node [])]
theorem tree9780 : Closed state9780 := by
  apply closeTree state9780 [] cert9780
  · simp
  · decide
def state9806 := stateFrom [23, 5, 1, 0] 19331555346 1082527776
def cert9806 : SearchTree := .node [(9, .node []), (19, .node []), (27, .node [])]
theorem tree9806 : Closed state9806 := by
  apply closeTree state9806 [] cert9806
  · simp
  · decide
end E34C.Sorted35
