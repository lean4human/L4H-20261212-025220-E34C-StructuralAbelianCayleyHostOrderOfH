import Sorted30Compact24Bundle

namespace E34C.Sorted30
set_option maxRecDepth 10000
def state18714 := stateFrom [16, 6, 5, 0] 570951714 17908800
def cert18714 : SearchTree := .node [(15, .node []), (17, .node []), (21, .node [])]
theorem tree18714 : Closed state18714 := by
  apply closeTree state18714 [] cert18714
  · simp
  · decide
def state18728 := stateFrom [17, 6, 5, 0] 570691618 17442880
def cert18728 : SearchTree := .node [(24, .node [])]
theorem tree18728 : Closed state18728 := by
  apply closeTree state18728 [] cert18728
  · simp
  · decide
def state18758 := stateFrom [18, 6, 5, 0] 570564642 17043520
def cert18758 : SearchTree := .node [(11, .node []), (19, .node []), (23, .node [])]
theorem tree18758 : Closed state18758 := by
  apply closeTree state18758 [] cert18758
  · simp
  · decide
def state18771 := stateFrom [19, 6, 5, 0] 570507298 17442880
def cert18771 : SearchTree := .node [(20, .node [])]
theorem tree18771 : Closed state18771 := by
  apply closeTree state18771 [] cert18771
  · simp
  · decide
def state18791 := stateFrom [20, 6, 5, 0] 570458146 17908800
def cert18791 : SearchTree := .node [(11, .node []), (21, .node [])]
theorem tree18791 : Closed state18791 := by
  apply closeTree state18791 [] cert18791
  · simp
  · decide
def state18813 := stateFrom [21, 6, 5, 0] 570507298 18907712
def cert18813 : SearchTree := .node [(7, .node []), (11, .node []), (20, .node []), (22, .node []), (26, .node [])]
theorem tree18813 : Closed state18813 := by
  apply closeTree state18813 [] cert18813
  · simp
  · decide
def state18824 := stateFrom [22, 6, 5, 0] 570564642 21053760
def cert18824 : SearchTree := .node [(23, .node [])]
theorem tree18824 : Closed state18824 := by
  apply closeTree state18824 [] cert18824
  · simp
  · decide
def state18845 := stateFrom [23, 6, 5, 0] 570691618 25305280
def cert18845 : SearchTree := .node [(11, .node []), (24, .node [])]
theorem tree18845 : Closed state18845 := by
  apply closeTree state18845 [] cert18845
  · simp
  · decide
def state18865 := stateFrom [24, 6, 5, 0] 570951714 17043520
def cert18865 : SearchTree := .node [(17, .node []), (23, .node [])]
theorem tree18865 : Closed state18865 := by
  apply closeTree state18865 [] cert18865
  · simp
  · decide
def state18881 := stateFrom [26, 6, 5, 0] 572523042 84935760
def cert18881 : SearchTree := .node [(11, .node []), (15, .node []), (27, .node [])]
theorem tree18881 : Closed state18881 := by
  apply closeTree state18881 [] cert18881
  · simp
  · decide
def state18892 := stateFrom [27, 6, 5, 0] 574619938 153092680
def cert18892 : SearchTree := .node [(28, .node [])]
theorem tree18892 : Closed state18892 := by
  apply closeTree state18892 [] cert18892
  · simp
  · decide
def state18914 := stateFrom [28, 6, 5, 0] 578814114 289407300
def cert18914 : SearchTree := .node [(2, .node []), (13, .node [])]
theorem tree18914 : Closed state18914 := by
  apply closeTree state18914 [] cert18914
  · simp
  · decide
def state18915 := stateFrom [6, 5, 0] 570425378 16777280
def cert18915 : SearchTree := .node [(8, .node [(7, .node [(11, .node [(29, .node [(28, .node [])])])]), (9, .node []), (11, .node [])]), (9, .hole 0), (10, .hole 1), (12, .hole 2), (13, .hole 3), (14, .hole 4), (15, .hole 5), (16, .hole 6), (17, .hole 7), (18, .hole 8), (19, .hole 9), (20, .hole 10), (21, .hole 11), (22, .hole 12), (23, .hole 13), (24, .hole 14), (26, .hole 15), (27, .hole 16), (28, .hole 17)]
theorem tree18915 : Closed state18915 := by
  apply closeTree state18915 [state18560, state18618, state18649, state18660, state18674, state18700, state18714, state18728, state18758, state18771, state18791, state18813, state18824, state18845, state18865, state18881, state18892, state18914] cert18915
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree18560
    · exact tree18618
    · exact tree18649
    · exact tree18660
    · exact tree18674
    · exact tree18700
    · exact tree18714
    · exact tree18728
    · exact tree18758
    · exact tree18771
    · exact tree18791
    · exact tree18813
    · exact tree18824
    · exact tree18845
    · exact tree18865
    · exact tree18881
    · exact tree18892
    · exact tree18914
  · decide
def state18956 := stateFrom [26, 11, 10, 5, 0] 50446432 607653394
def cert18956 : SearchTree := .node []
theorem tree18956 : Closed state18956 := by
  apply closeTree state18956 [] cert18956
  · simp
  · decide
def state18958 := stateFrom [28, 11, 10, 5, 0] 50737248 815271046
def cert18958 : SearchTree := .node []
theorem tree18958 : Closed state18958 := by
  apply closeTree state18958 [] cert18958
  · simp
  · decide
def state18959 := stateFrom [11, 10, 5, 0] 50331744 538446850
def cert18959 : SearchTree := .node [(4, .node [(16, .node [(24, .node [])])]), (15, .node []), (16, .node [(28, .node [(12, .node [])])]), (17, .node []), (26, .hole 0), (28, .hole 1)]
theorem tree18959 : Closed state18959 := by
  apply closeTree state18959 [state18956, state18958] cert18959
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree18956
    · exact tree18958
  · decide
def state19021 := stateFrom [10, 5, 0] 33554464 1049600
def cert19021 : SearchTree := .node [(11, .hole 0), (20, .node [(1, .node []), (2, .node []), (3, .node []), (4, .node []), (6, .node []), (11, .node [])])]
theorem tree19021 : Closed state19021 := by
  apply closeTree state19021 [state18959] cert19021
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree18959
  · decide
def state19099 := stateFrom [15, 11, 5, 0] 51381344 67667984
def cert19099 : SearchTree := .node [(1, .node []), (16, .node [(21, .node [])]), (21, .node [])]
theorem tree19099 : Closed state19099 := by
  apply closeTree state19099 [] cert19099
  · simp
  · decide
def state19120 := stateFrom [18, 11, 5, 0] 50471008 9181312
def cert19120 : SearchTree := .node [(12, .node [])]
theorem tree19120 : Closed state19120 := by
  apply closeTree state19120 [] cert19120
  · simp
  · decide
def state19133 := stateFrom [19, 11, 5, 0] 50413664 4720896
def cert19133 : SearchTree := .node []
theorem tree19133 : Closed state19133 := by
  apply closeTree state19133 [] cert19133
  · simp
  · decide
def state19159 := stateFrom [20, 11, 5, 0] 50364512 3673600
def cert19159 : SearchTree := .node [(14, .node []), (16, .node []), (17, .node []), (26, .node [])]
theorem tree19159 : Closed state19159 := by
  apply closeTree state19159 [] cert19159
  · simp
  · decide
def state19173 := stateFrom [21, 11, 5, 0] 50413664 3673600
def cert19173 : SearchTree := .node [(15, .node []), (26, .node []), (27, .node [])]
theorem tree19173 : Closed state19173 := by
  apply closeTree state19173 [] cert19173
  · simp
  · decide
def state19199 := stateFrom [22, 11, 5, 0] 50471008 4720896
def cert19199 : SearchTree := .node [(4, .node []), (16, .node [(28, .node [(12, .node [])])]), (28, .node [])]
theorem tree19199 : Closed state19199 := by
  apply closeTree state19199 [] cert19199
  · simp
  · decide
def state19228 := stateFrom [26, 11, 5, 0] 52429408 67667984
def cert19228 : SearchTree := .node [(1, .node []), (2, .node []), (16, .node []), (17, .node []), (20, .node [])]
theorem tree19228 : Closed state19228 := by
  apply closeTree state19228 [] cert19228
  · simp
  · decide
def state19255 := stateFrom [27, 11, 5, 0] 54526304 134825992
def cert19255 : SearchTree := .node [(3, .node []), (19, .node [])]
theorem tree19255 : Closed state19255 := by
  apply closeTree state19255 [] cert19255
  · simp
  · decide
def state19281 := stateFrom [28, 11, 5, 0] 58720480 269101060
def cert19281 : SearchTree := .node [(4, .node [(16, .node [(24, .node [])])]), (16, .node [])]
theorem tree19281 : Closed state19281 := by
  apply closeTree state19281 [] cert19281
  · simp
  · decide
def state19312 := stateFrom [29, 11, 5, 0] 50331744 537663490
def cert19312 : SearchTree := .node [(4, .node []), (14, .node []), (16, .node []), (20, .node []), (26, .node [])]
theorem tree19312 : Closed state19312 := by
  apply closeTree state19312 [] cert19312
  · simp
  · decide
def state19313 := stateFrom [11, 5, 0] 50331744 526336
def cert19313 : SearchTree := .node [(12, .node [(17, .node []), (18, .node [])]), (13, .node [(16, .node []), (19, .node [])]), (14, .node [(20, .node [])]), (15, .hole 0), (18, .hole 1), (19, .hole 2), (20, .hole 3), (21, .hole 4), (22, .hole 5), (26, .hole 6), (27, .hole 7), (28, .hole 8), (29, .hole 9)]
theorem tree19313 : Closed state19313 := by
  apply closeTree state19313 [state19099, state19120, state19133, state19159, state19173, state19199, state19228, state19255, state19281, state19312] cert19313
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree19099
    · exact tree19120
    · exact tree19133
    · exact tree19159
    · exact tree19173
    · exact tree19199
    · exact tree19228
    · exact tree19255
    · exact tree19281
    · exact tree19312
  · decide
def state19316 := stateFrom [5, 0] 33554464 0
def cert19316 : SearchTree := .node [(1, .hole 0), (2, .hole 1), (3, .hole 2), (4, .hole 3), (6, .hole 4), (10, .hole 5), (11, .hole 6), (15, .node []), (20, .node [])]
theorem tree19316 : Closed state19316 := by
  apply closeTree state19316 [state17097, state17573, state18035, state18489, state18915, state19021, state19313] cert19316
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree17097
    · exact tree17573
    · exact tree18035
    · exact tree18489
    · exact tree18915
    · exact tree19021
    · exact tree19313
  · decide
def state19400 := stateFrom [9, 1, 6, 0] 184549480 543163138
def cert19400 : SearchTree := .node [(4, .node []), (7, .node []), (20, .node []), (28, .node [])]
theorem tree19400 : Closed state19400 := by
  apply closeTree state19400 [] cert19400
  · simp
  · decide
def state19420 := stateFrom [10, 1, 6, 0] 117440624 540018178
def cert19420 : SearchTree := .node [(7, .node []), (16, .node [])]
theorem tree19420 : Closed state19420 := by
  apply closeTree state19420 [] cert19420
  · simp
  · decide
end E34C.Sorted30

namespace E34C.Sorted30
set_option maxRecDepth 10000
def state19455 := stateFrom [11, 1, 6, 0] 50331744 538446850
def cert19455 : SearchTree := .node [(7, .node []), (16, .node []), (17, .node []), (26, .node [])]
theorem tree19455 : Closed state19455 := by
  apply closeTree state19455 [] cert19455
  · simp
  · decide
def state19487 := stateFrom [12, 1, 6, 0] 50331744 537663490
def cert19487 : SearchTree := .node [(7, .node []), (16, .node []), (17, .node []), (18, .node []), (26, .node [])]
theorem tree19487 : Closed state19487 := by
  apply closeTree state19487 [] cert19487
  · simp
  · decide
def state19504 := stateFrom [13, 1, 6, 0] 58720480 537276418
def cert19504 : SearchTree := .node [(8, .node [])]
theorem tree19504 : Closed state19504 := by
  apply closeTree state19504 [] cert19504
  · simp
  · decide
def state19526 := stateFrom [14, 1, 6, 0] 54526304 537092098
def cert19526 : SearchTree := .node [(9, .node [(20, .node [])]), (20, .node [])]
theorem tree19526 : Closed state19526 := by
  apply closeTree state19526 [] cert19526
  · simp
  · decide
def state19547 := stateFrom [15, 1, 6, 0] 52429408 536985602
def cert19547 : SearchTree := .node [(10, .node []), (20, .node []), (26, .node [])]
theorem tree19547 : Closed state19547 := by
  apply closeTree state19547 [] cert19547
  · simp
  · decide
def state19570 := stateFrom [16, 1, 6, 0] 51381344 536985602
def cert19570 : SearchTree := .node [(7, .node []), (21, .node []), (22, .node [])]
theorem tree19570 : Closed state19570 := by
  apply closeTree state19570 [] cert19570
  · simp
  · decide
def state19592 := stateFrom [17, 1, 6, 0] 50858080 537092098
def cert19592 : SearchTree := .node [(9, .node []), (20, .node []), (28, .node [])]
theorem tree19592 : Closed state19592 := by
  apply closeTree state19592 [] cert19592
  · simp
  · decide
def state19609 := stateFrom [19, 1, 6, 0] 50471008 537663490
def cert19609 : SearchTree := .node [(14, .node [])]
theorem tree19609 : Closed state19609 := by
  apply closeTree state19609 [] cert19609
  · simp
  · decide
def state19629 := stateFrom [20, 1, 6, 0] 50413664 538446850
def cert19629 : SearchTree := .node [(15, .node []), (17, .node []), (26, .node [])]
theorem tree19629 : Closed state19629 := by
  apply closeTree state19629 [] cert19629
  · simp
  · decide
def state19660 := stateFrom [21, 1, 6, 0] 50364512 540018178
def cert19660 : SearchTree := .node [(7, .node []), (16, .node []), (26, .node []), (27, .node [])]
theorem tree19660 : Closed state19660 := by
  apply closeTree state19660 [] cert19660
  · simp
  · decide
def state19673 := stateFrom [22, 1, 6, 0] 50413664 543163138
def cert19673 : SearchTree := .node [(17, .node [])]
theorem tree19673 : Closed state19673 := by
  apply closeTree state19673 [] cert19673
  · simp
  · decide
def state19690 := stateFrom [23, 1, 6, 0] 50471008 549454210
def cert19690 : SearchTree := .node [(18, .node [])]
theorem tree19690 : Closed state19690 := by
  apply closeTree state19690 [] cert19690
  · simp
  · decide
def state19729 := stateFrom [28, 1, 6, 0] 54526304 939524110
def cert19729 : SearchTree := .node [(9, .node [(20, .node [(19, .node [])])]), (20, .node [])]
theorem tree19729 : Closed state19729 := by
  apply closeTree state19729 [] cert19729
  · simp
  · decide
def state19744 := stateFrom [29, 1, 6, 0] 58720480 805306374
def cert19744 : SearchTree := .node []
theorem tree19744 : Closed state19744 := by
  apply closeTree state19744 [] cert19744
  · simp
  · decide
def state19745 := stateFrom [1, 6, 0] 50331744 536870914
def cert19745 : SearchTree := .node [(2, .node [(7, .node []), (27, .node [])]), (4, .node [(29, .node [])]), (8, .node [(3, .node [])]), (9, .hole 0), (10, .hole 1), (11, .hole 2), (12, .hole 3), (13, .hole 4), (14, .hole 5), (15, .hole 6), (16, .hole 7), (17, .hole 8), (19, .hole 9), (20, .hole 10), (21, .hole 11), (22, .hole 12), (23, .hole 13), (27, .node []), (28, .hole 14), (29, .hole 15)]
theorem tree19745 : Closed state19745 := by
  apply closeTree state19745 [state19400, state19420, state19455, state19487, state19504, state19526, state19547, state19570, state19592, state19609, state19629, state19660, state19673, state19690, state19729, state19744] cert19745
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree19400
    · exact tree19420
    · exact tree19455
    · exact tree19487
    · exact tree19504
    · exact tree19526
    · exact tree19547
    · exact tree19570
    · exact tree19592
    · exact tree19609
    · exact tree19629
    · exact tree19660
    · exact tree19673
    · exact tree19690
    · exact tree19729
    · exact tree19744
  · decide
def state19840 := stateFrom [10, 2, 6, 0] 83886160 273679620
def cert19840 : SearchTree := .node [(14, .node []), (21, .node []), (28, .node [])]
theorem tree19840 : Closed state19840 := by
  apply closeTree state19840 [] cert19840
  · simp
  · decide
def state19855 := stateFrom [11, 2, 6, 0] 117440624 271059460
def cert19855 : SearchTree := .node [(7, .node [])]
theorem tree19855 : Closed state19855 := by
  apply closeTree state19855 [] cert19855
  · simp
  · decide
def state19886 := stateFrom [12, 2, 6, 0] 83886160 269751300
def cert19886 : SearchTree := .node [(7, .node []), (8, .node []), (18, .node []), (28, .node [])]
theorem tree19886 : Closed state19886 := by
  apply closeTree state19886 [] cert19886
  · simp
  · decide
def state19904 := stateFrom [13, 2, 6, 0] 92274896 269101060
def cert19904 : SearchTree := .node [(17, .node [])]
theorem tree19904 : Closed state19904 := by
  apply closeTree state19904 [] cert19904
  · simp
  · decide
def state19916 := stateFrom [14, 2, 6, 0] 88080720 268783620
def cert19916 : SearchTree := .node []
theorem tree19916 : Closed state19916 := by
  apply closeTree state19916 [] cert19916
  · simp
  · decide
def state19934 := stateFrom [15, 2, 6, 0] 85983824 268607492
def cert19934 : SearchTree := .node [(11, .node [])]
theorem tree19934 : Closed state19934 := by
  apply closeTree state19934 [] cert19934
  · simp
  · decide
def state19961 := stateFrom [16, 2, 6, 0] 84935760 268517380
def cert19961 : SearchTree := .node [(22, .node [(28, .node [])]), (28, .node [])]
theorem tree19961 : Closed state19961 := by
  apply closeTree state19961 [] cert19961
  · simp
  · decide
def state19996 := stateFrom [17, 2, 6, 0] 84412496 268607492
def cert19996 : SearchTree := .node [(8, .node []), (13, .node []), (21, .node []), (23, .node []), (28, .node [])]
theorem tree19996 : Closed state19996 := by
  apply closeTree state19996 [] cert19996
  · simp
  · decide
def state20008 := stateFrom [20, 2, 6, 0] 83968080 269751300
def cert20008 : SearchTree := .node []
theorem tree20008 : Closed state20008 := by
  apply closeTree state20008 [] cert20008
  · simp
  · decide
def state20035 := stateFrom [21, 2, 6, 0] 83918928 271059460
def cert20035 : SearchTree := .node [(8, .node []), (17, .node [])]
theorem tree20035 : Closed state20035 := by
  apply closeTree state20035 [] cert20035
  · simp
  · decide
def state20061 := stateFrom [22, 2, 6, 0] 83968080 273679620
def cert20061 : SearchTree := .node [(8, .node []), (18, .node []), (28, .node [])]
theorem tree20061 : Closed state20061 := by
  apply closeTree state20061 [] cert20061
  · simp
  · decide
def state20077 := stateFrom [23, 2, 6, 0] 84025424 278921860
def cert20077 : SearchTree := .node [(8, .node [])]
theorem tree20077 : Closed state20077 := by
  apply closeTree state20077 [] cert20077
  · simp
  · decide
def state20097 := stateFrom [25, 2, 6, 0] 84412496 310378660
def cert20097 : SearchTree := .node [(8, .node [(21, .node [])]), (21, .node [])]
theorem tree20097 : Closed state20097 := by
  apply closeTree state20097 [] cert20097
  · simp
  · decide
def state20108 := stateFrom [27, 2, 6, 0] 85983824 436207660
def cert20108 : SearchTree := .node []
theorem tree20108 : Closed state20108 := by
  apply closeTree state20108 [] cert20108
  · simp
  · decide
def state20120 := stateFrom [29, 2, 6, 0] 92274896 939524110
def cert20120 : SearchTree := .node []
theorem tree20120 : Closed state20120 := by
  apply closeTree state20120 [] cert20120
  · simp
  · decide
def state20121 := stateFrom [2, 6, 0] 83886160 268435460
def cert20121 : SearchTree := .node [(5, .node [(9, .node [])]), (7, .node [(3, .node []), (8, .node [])]), (9, .node [(5, .node []), (8, .node [])]), (10, .hole 0), (11, .hole 1), (12, .hole 2), (13, .hole 3), (14, .hole 4), (15, .hole 5), (16, .hole 6), (17, .hole 7), (20, .hole 8), (21, .hole 9), (22, .hole 10), (23, .hole 11), (25, .hole 12), (27, .hole 13), (29, .hole 14)]
theorem tree20121 : Closed state20121 := by
  apply closeTree state20121 [state19840, state19855, state19886, state19904, state19916, state19934, state19961, state19996, state20008, state20035, state20061, state20077, state20097, state20108, state20120] cert20121
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree19840
    · exact tree19855
    · exact tree19886
    · exact tree19904
    · exact tree19916
    · exact tree19934
    · exact tree19961
    · exact tree19996
    · exact tree20008
    · exact tree20035
    · exact tree20061
    · exact tree20077
    · exact tree20097
    · exact tree20108
    · exact tree20120
  · decide
def state20184 := stateFrom [10, 8, 4, 6, 0] 285212740 72353040
def cert20184 : SearchTree := .node [(21, .node [(13, .node [(26, .node [])])]), (25, .node [])]
theorem tree20184 : Closed state20184 := by
  apply closeTree state20184 [] cert20184
  · simp
  · decide
def state20203 := stateFrom [25, 8, 4, 6, 0] 287449668 105384240
def cert20203 : SearchTree := .node []
theorem tree20203 : Closed state20203 := by
  apply closeTree state20203 [] cert20203
  · simp
  · decide
def state20206 := stateFrom [8, 4, 6, 0] 285212740 71303440
def cert20206 : SearchTree := .node [(3, .node [(9, .node [])]), (9, .node [(10, .node [])]), (10, .hole 0), (14, .node []), (18, .node []), (21, .node []), (23, .node []), (25, .hole 1)]
theorem tree20206 : Closed state20206 := by
  apply closeTree state20206 [state20184, state20203] cert20206
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree20184
    · exact tree20203
  · decide
end E34C.Sorted30
