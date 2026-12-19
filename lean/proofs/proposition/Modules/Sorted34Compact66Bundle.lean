import Sorted34Compact64Bundle

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state39576 := stateFrom [3, 24, 15, 2, 0] 4301271044 10788308490
def cert39576 : SearchTree := .node [(26, .node [(21, .node [(10, .node []), (33, .node [])]), (32, .node [(9, .node [])])])]
theorem tree39576 : Closed state39576 := by
  apply closeTree state39576 [] cert39576
  · simp
  · decide
def state39600 := stateFrom [24, 15, 2, 0] 4301271044 50890240
def cert39600 : SearchTree := .node [(1, .node [(3, .node [])]), (3, .hole 0), (11, .node []), (26, .node []), (27, .node []), (28, .node [])]
theorem tree39600 : Closed state39600 := by
  apply closeTree state39600 [state39576] cert39600
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree39576
  · decide
def state39664 := stateFrom [26, 25, 15, 2, 0] 12895397894 117999360
def cert39664 : SearchTree := .node [(27, .node [(11, .node [(10, .node [])]), (22, .node [])])]
theorem tree39664 : Closed state39664 := by
  apply closeTree state39664 [] cert39664
  · simp
  · decide
def state39675 := stateFrom [25, 15, 2, 0] 4305463300 50890240
def cert39675 : SearchTree := .node [(3, .node []), (12, .node []), (14, .node []), (17, .node []), (19, .node []), (26, .hole 0), (27, .node []), (28, .node [])]
theorem tree39675 : Closed state39675 := by
  apply closeTree state39675 [state39664] cert39675
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree39664
  · decide
def state39725 := stateFrom [26, 15, 2, 0] 4313850884 76056832
def cert39725 : SearchTree := .node [(5, .node []), (16, .node []), (17, .node []), (25, .node [(27, .node [(22, .node [])])]), (27, .node []), (28, .node [])]
theorem tree39725 : Closed state39725 := by
  apply closeTree state39725 [] cert39725
  · simp
  · decide
def state39761 := stateFrom [27, 15, 2, 0] 4330627588 138973312
def cert39761 : SearchTree := .node [(6, .node []), (14, .node []), (16, .node []), (26, .node []), (29, .node [])]
theorem tree39761 : Closed state39761 := by
  apply closeTree state39761 [] cert39761
  · simp
  · decide
def state39803 := stateFrom [29, 15, 2, 0] 4431290500 538492960
def cert39803 : SearchTree := .node [(8, .node []), (16, .node []), (17, .node []), (22, .node []), (28, .node []), (31, .node [])]
theorem tree39803 : Closed state39803 := by
  apply closeTree state39803 [] cert39803
  · simp
  · decide
def state39836 := stateFrom [17, 9, 30, 15, 2, 0] 4632617284 1242202768
def cert39836 : SearchTree := .node [(6, .node [(12, .node []), (14, .node []), (27, .node [])]), (26, .node [(5, .node []), (18, .node []), (20, .node [])])]
theorem tree39836 : Closed state39836 := by
  apply closeTree state39836 [] cert39836
  · simp
  · decide
def state39842 := stateFrom [9, 30, 15, 2, 0] 4565508164 1242071696
def cert39842 : SearchTree := .node [(17, .hole 0)]
theorem tree39842 : Closed state39842 := by
  apply closeTree state39842 [state39836] cert39842
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree39836
  · decide
def state39869 := stateFrom [30, 15, 2, 0] 4565508164 1074298896
def cert39869 : SearchTree := .node [(9, .hole 0), (17, .node []), (22, .node []), (24, .node []), (27, .node []), (29, .node [])]
theorem tree39869 : Closed state39869 := by
  apply closeTree state39869 [state39842] cert39869
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree39842
  · decide
def state39896 := stateFrom [31, 15, 2, 0] 4833943588 2148368392
def cert39896 : SearchTree := .node [(10, .node []), (20, .node []), (26, .node [])]
theorem tree39896 : Closed state39896 := by
  apply closeTree state39896 [] cert39896
  · simp
  · decide
def state39941 := stateFrom [33, 15, 2, 0] 6444556300 8590819330
def cert39941 : SearchTree := .node [(1, .node []), (7, .node []), (12, .node []), (20, .node []), (28, .node [])]
theorem tree39941 : Closed state39941 := by
  apply closeTree state39941 [] cert39941
  · simp
  · decide
def state39942 := stateFrom [15, 2, 0] 4297072644 557056
def cert39942 : SearchTree := .node [(16, .node [(3, .node []), (18, .node []), (28, .node []), (29, .node [])]), (19, .hole 0), (20, .hole 1), (22, .node [(1, .node []), (9, .node [])]), (23, .hole 2), (24, .hole 3), (25, .hole 4), (26, .hole 5), (27, .hole 6), (29, .hole 7), (30, .hole 8), (31, .hole 9), (33, .hole 10)]
theorem tree39942 : Closed state39942 := by
  apply closeTree state39942 [state39236, state39299, state39529, state39600, state39675, state39725, state39761, state39803, state39869, state39896, state39941] cert39942
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree39236
    · exact tree39299
    · exact tree39529
    · exact tree39600
    · exact tree39675
    · exact tree39725
    · exact tree39761
    · exact tree39803
    · exact tree39869
    · exact tree39896
    · exact tree39941
  · decide
def state40025 := stateFrom [24, 19, 16, 2, 0] 4900143396 2169345032
def cert40025 : SearchTree := .node []
theorem tree40025 : Closed state40025 := by
  apply closeTree state40025 [] cert40025
  · simp
  · decide
def state40029 := stateFrom [30, 19, 16, 2, 0] 4304553988 3490545752
def cert40029 : SearchTree := .node []
theorem tree40029 : Closed state40029 := by
  apply closeTree state40029 [] cert40029
  · simp
  · decide
def state40030 := stateFrom [33, 19, 16, 2, 0] 4296163332 10738302986
def cert40030 : SearchTree := .node []
theorem tree40030 : Closed state40030 := by
  apply closeTree state40030 [] cert40030
  · simp
  · decide
def state40031 := stateFrom [19, 16, 2, 0] 4296163332 2148368392
def cert40031 : SearchTree := .node [(5, .node [(30, .node [(23, .node [])])]), (7, .node []), (12, .node []), (15, .node []), (18, .node []), (21, .node []), (24, .hole 0), (30, .hole 1), (33, .hole 2)]
theorem tree40031 : Closed state40031 := by
  apply closeTree state40031 [state40025, state40029, state40030] cert40031
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree40025
    · exact tree40029
    · exact tree40030
  · decide
def state40085 := stateFrom [21, 16, 2, 0] 4296589316 539303968
def cert40085 : SearchTree := .node [(1, .node [(18, .node [])]), (6, .node []), (7, .node []), (18, .node []), (23, .node []), (31, .node []), (33, .node [])]
theorem tree40085 : Closed state40085 := by
  apply closeTree state40085 [] cert40085
  · simp
  · decide
def state40140 := stateFrom [18, 22, 16, 2, 0] 5369774100 272961600
def cert40140 : SearchTree := .node []
theorem tree40140 : Closed state40140 := by
  apply closeTree state40140 [] cert40140
  · simp
  · decide
def state40146 := stateFrom [19, 22, 16, 2, 0] 6443515916 273649728
def cert40146 : SearchTree := .node []
theorem tree40146 : Closed state40146 := by
  apply closeTree state40146 [] cert40146
  · simp
  · decide
def state40151 := stateFrom [23, 22, 16, 2, 0] 13020184710 283457600
def cert40151 : SearchTree := .node []
theorem tree40151 : Closed state40151 := by
  apply closeTree state40151 [] cert40151
  · simp
  · decide
def state40155 := stateFrom [24, 22, 16, 2, 0] 4363141380 289739840
def cert40155 : SearchTree := .node []
theorem tree40155 : Closed state40155 := by
  apply closeTree state40155 [] cert40155
  · simp
  · decide
def state40157 := stateFrom [27, 22, 16, 2, 0] 4841293860 440734400
def cert40157 : SearchTree := .node []
theorem tree40157 : Closed state40157 := by
  apply closeTree state40157 [] cert40157
  · simp
  · decide
def state40159 := stateFrom [30, 22, 16, 2, 0] 4363141380 1346703440
def cert40159 : SearchTree := .node []
theorem tree40159 : Closed state40159 := by
  apply closeTree state40159 [] cert40159
  · simp
  · decide
def state40161 := stateFrom [33, 22, 16, 2, 0] 4304553988 11010379850
def cert40161 : SearchTree := .node []
theorem tree40161 : Closed state40161 := by
  apply closeTree state40161 [] cert40161
  · simp
  · decide
def state40162 := stateFrom [22, 16, 2, 0] 4296032260 272961600
def cert40162 : SearchTree := .node [(1, .node [(3, .node [(19, .node [(6, .node [])])])]), (3, .node []), (5, .node []), (13, .node []), (15, .node []), (18, .hole 0), (19, .hole 1), (23, .hole 2), (24, .hole 3), (27, .hole 4), (30, .hole 5), (33, .hole 6)]
theorem tree40162 : Closed state40162 := by
  apply closeTree state40162 [state40140, state40146, state40151, state40155, state40157, state40159, state40161] cert40162
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree40140
    · exact tree40146
    · exact tree40151
    · exact tree40155
    · exact tree40157
    · exact tree40159
    · exact tree40161
  · decide
def state40191 := stateFrom [23, 16, 2, 0] 4298137604 142936192
def cert40191 : SearchTree := .node [(3, .node []), (10, .node []), (18, .node []), (29, .node [])]
theorem tree40191 : Closed state40191 := by
  apply closeTree state40191 [] cert40191
  · simp
  · decide
end E34C.Sorted34

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state40229 := stateFrom [24, 16, 2, 0] 4300230660 84215040
def cert40229 : SearchTree := .node [(3, .node []), (10, .node []), (18, .node []), (28, .node [])]
theorem tree40229 : Closed state40229 := by
  apply closeTree state40229 [] cert40229
  · simp
  · decide
def state40289 := stateFrom [27, 25, 16, 2, 0] 4304422916 168100480
def cert40289 : SearchTree := .node []
theorem tree40289 : Closed state40289 := by
  apply closeTree state40289 [] cert40289
  · simp
  · decide
def state40292 := stateFrom [30, 25, 16, 2, 0] 4841293860 1376059984
def cert40292 : SearchTree := .node []
theorem tree40292 : Closed state40292 := by
  apply closeTree state40292 [] cert40292
  · simp
  · decide
def state40295 := stateFrom [25, 16, 2, 0] 4304422916 33882624
def cert40295 : SearchTree := .node [(3, .node []), (5, .node [(27, .node [(12, .node [(1, .node []), (26, .node [])])])]), (18, .node []), (19, .node []), (27, .hole 0), (30, .hole 1)]
theorem tree40295 : Closed state40295 := by
  apply closeTree state40295 [state40289, state40292] cert40295
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree40289
    · exact tree40292
  · decide
def state40341 := stateFrom [27, 16, 2, 0] 4329587204 142936192
def cert40341 : SearchTree := .node [(7, .node []), (13, .node []), (18, .node []), (29, .node []), (30, .node [])]
theorem tree40341 : Closed state40341 := by
  apply closeTree state40341 [] cert40341
  · simp
  · decide
def state40370 := stateFrom [28, 16, 2, 0] 4363141380 272961600
def cert40370 : SearchTree := .node [(5, .node []), (18, .node []), (24, .node []), (30, .node [])]
theorem tree40370 : Closed state40370 := by
  apply closeTree state40370 [] cert40370
  · simp
  · decide
def state40397 := stateFrom [29, 16, 2, 0] 4430250116 539303968
def cert40397 : SearchTree := .node [(15, .node []), (18, .node []), (23, .node []), (30, .node []), (31, .node [])]
theorem tree40397 : Closed state40397 := by
  apply closeTree state40397 [] cert40397
  · simp
  · decide
def state40428 := stateFrom [31, 16, 2, 0] 4832903204 2148368392
def cert40428 : SearchTree := .node [(11, .node []), (17, .node []), (18, .node []), (21, .node []), (30, .node []), (33, .node [])]
theorem tree40428 : Closed state40428 := by
  apply closeTree state40428 [] cert40428
  · simp
  · decide
def state40474 := stateFrom [33, 16, 2, 0] 6443515916 8590393346
def cert40474 : SearchTree := .node [(1, .node []), (13, .node []), (18, .node []), (19, .node []), (30, .node [])]
theorem tree40474 : Closed state40474 := by
  apply closeTree state40474 [] cert40474
  · simp
  · decide
def state40475 := stateFrom [16, 2, 0] 4296032260 327680
def cert40475 : SearchTree := .node [(17, .node [(3, .node []), (30, .node []), (31, .node [])]), (19, .hole 0), (21, .hole 1), (22, .hole 2), (23, .hole 3), (24, .hole 4), (25, .hole 5), (27, .hole 6), (28, .hole 7), (29, .hole 8), (31, .hole 9), (33, .hole 10)]
theorem tree40475 : Closed state40475 := by
  apply closeTree state40475 [state40031, state40085, state40162, state40191, state40229, state40295, state40341, state40370, state40397, state40428, state40474] cert40475
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree40031
    · exact tree40085
    · exact tree40162
    · exact tree40191
    · exact tree40229
    · exact tree40295
    · exact tree40341
    · exact tree40370
    · exact tree40397
    · exact tree40428
    · exact tree40474
  · decide
def state40606 := stateFrom [7, 21, 17, 2, 0] 4313367556 1747067056
def cert40606 : SearchTree := .node []
theorem tree40606 : Closed state40606 := by
  apply closeTree state40606 [] cert40606
  · simp
  · decide
def state40614 := stateFrom [10, 21, 17, 2, 0] 4438132868 1159865616
def cert40614 : SearchTree := .node []
theorem tree40614 : Closed state40614 := by
  apply closeTree state40614 [] cert40614
  · simp
  · decide
def state40623 := stateFrom [11, 21, 17, 2, 0] 4580738116 1117923856
def cert40623 : SearchTree := .node []
theorem tree40623 : Closed state40623 := by
  apply closeTree state40623 [] cert40623
  · simp
  · decide
def state40632 := stateFrom [16, 21, 17, 2, 0] 13422329894 1077370896
def cert40632 : SearchTree := .node []
theorem tree40632 : Closed state40632 := by
  apply closeTree state40632 [] cert40632
  · simp
  · decide
def state40651 := stateFrom [18, 21, 17, 2, 0] 15032942606 1076305936
def cert40651 : SearchTree := .node [(20, .node [(31, .node [(29, .node []), (30, .node [])])])]
theorem tree40651 : Closed state40651 := by
  apply closeTree state40651 [] cert40651
  · simp
  · decide
def state40656 := stateFrom [20, 21, 17, 2, 0] 15032942606 1077370896
def cert40656 : SearchTree := .node []
theorem tree40656 : Closed state40656 := by
  apply closeTree state40656 [] cert40656
  · simp
  · decide
def state40660 := stateFrom [22, 21, 17, 2, 0] 13422329894 1081241616
def cert40660 : SearchTree := .node []
theorem tree40660 : Closed state40660 := by
  apply closeTree state40660 [] cert40660
  · simp
  · decide
def state40666 := stateFrom [23, 21, 17, 2, 0] 4563959876 1084368912
def cert40666 : SearchTree := .node []
theorem tree40666 : Closed state40666 := by
  apply closeTree state40666 [] cert40666
  · simp
  · decide
def state40668 := stateFrom [24, 21, 17, 2, 0] 6577225868 1096954896
def cert40668 : SearchTree := .node []
theorem tree40668 : Closed state40668 := by
  apply closeTree state40668 [] cert40668
  · simp
  · decide
def state40672 := stateFrom [27, 21, 17, 2, 0] 4580738116 1243751056
def cert40672 : SearchTree := .node []
theorem tree40672 : Closed state40672 := by
  apply closeTree state40672 [] cert40672
  · simp
  · decide
def state40674 := stateFrom [28, 21, 17, 2, 0] 4438132868 1411522896
def cert40674 : SearchTree := .node []
theorem tree40674 : Closed state40674 := by
  apply closeTree state40674 [] cert40674
  · simp
  · decide
def state40677 := stateFrom [31, 21, 17, 2, 0] 4313367556 3760332856
def cert40677 : SearchTree := .node []
theorem tree40677 : Closed state40677 := by
  apply closeTree state40677 [] cert40677
  · simp
  · decide
def state40678 := stateFrom [33, 21, 17, 2, 0] 4300050436 11813396506
def cert40678 : SearchTree := .node []
theorem tree40678 : Closed state40678 := by
  apply closeTree state40678 [] cert40678
  · simp
  · decide
def state40679 := stateFrom [21, 17, 2, 0] 4295524356 1075978256
def cert40679 : SearchTree := .node [(1, .node [(3, .node [(14, .node [(12, .node []), (30, .node [])])])]), (3, .node []), (5, .node []), (6, .node []), (7, .hole 0), (10, .hole 1), (11, .hole 2), (16, .hole 3), (18, .hole 4), (20, .hole 5), (22, .hole 6), (23, .hole 7), (24, .hole 8), (27, .hole 9), (28, .hole 10), (31, .hole 11), (33, .hole 12)]
theorem tree40679 : Closed state40679 := by
  apply closeTree state40679 [state40606, state40614, state40623, state40632, state40651, state40656, state40660, state40666, state40668, state40672, state40674, state40677, state40678] cert40679
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree40606
    · exact tree40614
    · exact tree40623
    · exact tree40632
    · exact tree40651
    · exact tree40656
    · exact tree40660
    · exact tree40666
    · exact tree40668
    · exact tree40672
    · exact tree40674
    · exact tree40677
    · exact tree40678
  · decide
def state40728 := stateFrom [22, 17, 2, 0] 4296589316 541200416
def cert40728 : SearchTree := .node [(1, .node []), (3, .node []), (7, .node []), (18, .node []), (24, .node [])]
theorem tree40728 : Closed state40728 := by
  apply closeTree state40728 [] cert40728
  · simp
  · decide
def state40776 := stateFrom [23, 17, 2, 0] 4297629700 276957248
def cert40776 : SearchTree := .node [(3, .node []), (8, .node []), (10, .node []), (20, .node []), (25, .node []), (27, .node []), (30, .node [])]
theorem tree40776 : Closed state40776 := by
  apply closeTree state40776 [] cert40776
  · simp
  · decide
def state40810 := stateFrom [24, 17, 2, 0] 4299722756 151127168
def cert40810 : SearchTree := .node [(5, .node []), (9, .node []), (11, .node []), (26, .node []), (28, .node [])]
theorem tree40810 : Closed state40810 := by
  apply closeTree state40810 [] cert40810
  · simp
  · decide
def state40847 := stateFrom [25, 17, 2, 0] 4303915012 100795136
def cert40847 : SearchTree := .node [(6, .node []), (10, .node []), (27, .node []), (28, .node [])]
theorem tree40847 : Closed state40847 := by
  apply closeTree state40847 [] cert40847
  · simp
  · decide
def state40882 := stateFrom [26, 17, 2, 0] 4312302596 100795136
def cert40882 : SearchTree := .node [(7, .node []), (11, .node []), (16, .node []), (27, .node []), (28, .node []), (29, .node [])]
theorem tree40882 : Closed state40882 := by
  apply closeTree state40882 [] cert40882
  · simp
  · decide
def state40950 := stateFrom [26, 27, 17, 2, 0] 12919013894 218236288
def cert40950 : SearchTree := .node []
theorem tree40950 : Closed state40950 := by
  apply closeTree state40950 [] cert40950
  · simp
  · decide
def state40955 := stateFrom [29, 27, 17, 2, 0] 4333277700 687998112
def cert40955 : SearchTree := .node []
theorem tree40955 : Closed state40955 := by
  apply closeTree state40955 [] cert40955
  · simp
  · decide
def state40959 := stateFrom [27, 17, 2, 0] 4329079300 151127168
def cert40959 : SearchTree := .node [(1, .node []), (5, .node []), (6, .node []), (8, .node []), (12, .node []), (18, .node []), (22, .node []), (23, .node []), (26, .hole 0), (29, .hole 1)]
theorem tree40959 : Closed state40959 := by
  apply closeTree state40959 [state40950, state40955] cert40959
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree40950
    · exact tree40955
  · decide
def state40995 := stateFrom [30, 9, 28, 17, 2, 0] 4364738820 1518471888
def cert40995 : SearchTree := .node [(8, .node [(6, .node []), (27, .node [])])]
theorem tree40995 : Closed state40995 := by
  apply closeTree state40995 [] cert40995
  · simp
  · decide
end E34C.Sorted34
