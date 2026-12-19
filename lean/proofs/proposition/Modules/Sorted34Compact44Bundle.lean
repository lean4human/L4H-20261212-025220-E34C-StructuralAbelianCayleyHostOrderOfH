import Sorted34Compact42Bundle

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state26106 := stateFrom [31, 15, 4, 2, 0] 4431618180 3767044152
def cert26106 : SearchTree := .node []
theorem tree26106 : Closed state26106 := by
  apply closeTree state26106 [] cert26106
  · simp
  · decide
def state26107 := stateFrom [33, 15, 4, 2, 0] 4834271268 11820107802
def cert26107 : SearchTree := .node []
theorem tree26107 : Closed state26107 := by
  apply closeTree state26107 [] cert26107
  · simp
  · decide
def state26108 := stateFrom [15, 4, 2, 0] 4297072644 1082689552
def cert26108 : SearchTree := .node [(1, .node []), (5, .node []), (6, .node []), (7, .node []), (9, .node []), (10, .node []), (14, .node []), (16, .node []), (17, .hole 0), (18, .hole 1), (22, .hole 2), (25, .hole 3), (28, .hole 4), (29, .hole 5), (31, .hole 6), (33, .hole 7)]
theorem tree26108 : Closed state26108 := by
  apply closeTree state26108 [state26089, state26093, state26096, state26101, state26104, state26105, state26106, state26107] cert26108
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree26089
    · exact tree26093
    · exact tree26096
    · exact tree26101
    · exact tree26104
    · exact tree26105
    · exact tree26106
    · exact tree26107
  · decide
def state26192 := stateFrom [11, 16, 4, 2, 0] 4967121060 1120213520
def cert26192 : SearchTree := .node [(18, .node [(5, .node [(12, .node []), (19, .node [])]), (27, .node [])])]
theorem tree26192 : Closed state26192 := by
  apply closeTree state26192 [] cert26192
  · simp
  · decide
def state26223 := stateFrom [17, 16, 4, 2, 0] 12888072198 1078956048
def cert26223 : SearchTree := .node [(18, .node [(21, .node [(7, .node []), (8, .node [])]), (33, .node [(12, .node [])])])]
theorem tree26223 : Closed state26223 := by
  apply closeTree state26223 [] cert26223
  · simp
  · decide
def state26242 := stateFrom [18, 16, 4, 2, 0] 4296032260 1078267920
def cert26242 : SearchTree := .node [(24, .node [])]
theorem tree26242 : Closed state26242 := by
  apply closeTree state26242 [] cert26242
  · simp
  · decide
def state26251 := stateFrom [24, 16, 4, 2, 0] 4363141380 1095046160
def cert26251 : SearchTree := .node []
theorem tree26251 : Closed state26251 := by
  apply closeTree state26251 [] cert26251
  · simp
  · decide
def state26254 := stateFrom [27, 16, 4, 2, 0] 4304422916 1246040720
def cert26254 : SearchTree := .node []
theorem tree26254 : Closed state26254 := by
  apply closeTree state26254 [] cert26254
  · simp
  · decide
def state26256 := stateFrom [29, 16, 4, 2, 0] 4331692548 1749356720
def cert26256 : SearchTree := .node []
theorem tree26256 : Closed state26256 := by
  apply closeTree state26256 [] cert26256
  · simp
  · decide
def state26258 := stateFrom [30, 16, 4, 2, 0] 4363141380 1346703440
def cert26258 : SearchTree := .node []
theorem tree26258 : Closed state26258 := by
  apply closeTree state26258 [] cert26258
  · simp
  · decide
def state26259 := stateFrom [31, 16, 4, 2, 0] 4430807172 3762622520
def cert26259 : SearchTree := .node []
theorem tree26259 : Closed state26259 := by
  apply closeTree state26259 [] cert26259
  · simp
  · decide
def state26260 := stateFrom [33, 16, 4, 2, 0] 4833034276 11815686170
def cert26260 : SearchTree := .node []
theorem tree26260 : Closed state26260 := by
  apply closeTree state26260 [] cert26260
  · simp
  · decide
def state26261 := stateFrom [16, 4, 2, 0] 4296032260 1078267920
def cert26261 : SearchTree := .node [(1, .node [(18, .node [])]), (5, .node []), (6, .node [(30, .node [])]), (10, .node []), (11, .hole 0), (15, .node []), (17, .hole 1), (18, .hole 2), (21, .node []), (24, .hole 3), (27, .hole 4), (29, .hole 5), (30, .hole 6), (31, .hole 7), (33, .hole 8)]
theorem tree26261 : Closed state26261 := by
  apply closeTree state26261 [state26192, state26223, state26242, state26251, state26254, state26256, state26258, state26259, state26260] cert26261
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree26192
    · exact tree26223
    · exact tree26242
    · exact tree26251
    · exact tree26254
    · exact tree26256
    · exact tree26258
    · exact tree26259
    · exact tree26260
  · decide
def state26332 := stateFrom [22, 17, 4, 2, 0] 4832722980 1081241616
def cert26332 : SearchTree := .node []
theorem tree26332 : Closed state26332 := by
  apply closeTree state26332 [] cert26332
  · simp
  · decide
def state26338 := stateFrom [23, 17, 4, 2, 0] 4563959876 1084368912
def cert26338 : SearchTree := .node []
theorem tree26338 : Closed state26338 := by
  apply closeTree state26338 [] cert26338
  · simp
  · decide
def state26341 := stateFrom [24, 17, 4, 2, 0] 4430807172 1096954896
def cert26341 : SearchTree := .node []
theorem tree26341 : Closed state26341 := by
  apply closeTree state26341 [] cert26341
  · simp
  · decide
def state26345 := stateFrom [27, 17, 4, 2, 0] 4320693252 1243751056
def cert26345 : SearchTree := .node []
theorem tree26345 : Closed state26345 := by
  apply closeTree state26345 [] cert26345
  · simp
  · decide
def state26348 := stateFrom [28, 17, 4, 2, 0] 4320693252 1411522896
def cert26348 : SearchTree := .node []
theorem tree26348 : Closed state26348 := by
  apply closeTree state26348 [] cert26348
  · simp
  · decide
def state26350 := stateFrom [31, 17, 4, 2, 0] 4430807172 3760332856
def cert26350 : SearchTree := .node []
theorem tree26350 : Closed state26350 := by
  apply closeTree state26350 [] cert26350
  · simp
  · decide
def state26351 := stateFrom [33, 17, 4, 2, 0] 4832722980 11813396506
def cert26351 : SearchTree := .node []
theorem tree26351 : Closed state26351 := by
  apply closeTree state26351 [] cert26351
  · simp
  · decide
def state26352 := stateFrom [17, 4, 2, 0] 4295524356 1075978256
def cert26352 : SearchTree := .node [(1, .node []), (5, .node []), (6, .node []), (7, .node []), (10, .node []), (11, .node []), (16, .node []), (18, .node []), (22, .hole 0), (23, .hole 1), (24, .hole 2), (27, .hole 3), (28, .hole 4), (31, .hole 5), (33, .hole 6)]
theorem tree26352 : Closed state26352 := by
  apply closeTree state26352 [state26332, state26338, state26341, state26345, state26348, state26350, state26351] cert26352
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree26332
    · exact tree26338
    · exact tree26341
    · exact tree26345
    · exact tree26348
    · exact tree26350
    · exact tree26351
  · decide
def state26445 := stateFrom [32, 21, 5, 19, 4, 2, 0] 12886425606 4171802872
def cert26445 : SearchTree := .node [(15, .node [(30, .node [])]), (30, .node []), (31, .node [])]
theorem tree26445 : Closed state26445 := by
  apply closeTree state26445 [] cert26445
  · simp
  · decide
def state26446 := stateFrom [21, 5, 19, 4, 2, 0] 12886425606 3760758840
def cert26446 : SearchTree := .node [(14, .node [(15, .node [(30, .node [])]), (30, .node []), (31, .node [])]), (32, .hole 0)]
theorem tree26446 : Closed state26446 := by
  apply closeTree state26446 [state26445] cert26446
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree26445
  · decide
def state26454 := stateFrom [5, 19, 4, 2, 0] 12886097926 3758653496
def cert26454 : SearchTree := .node [(6, .node []), (18, .node []), (21, .hole 0)]
theorem tree26454 : Closed state26454 := by
  apply closeTree state26454 [state26446] cert26454
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree26446
  · decide
def state26481 := stateFrom [6, 19, 4, 2, 0] 4297203716 1342734416
def cert26481 : SearchTree := .node [(22, .node []), (27, .node [])]
theorem tree26481 : Closed state26481 := by
  apply closeTree state26481 [] cert26481
  · simp
  · decide
def state26522 := stateFrom [32, 14, 9, 19, 4, 2, 0] 4848747556 1526594256
def cert26522 : SearchTree := .node [(22, .node []), (27, .node [])]
theorem tree26522 : Closed state26522 := by
  apply closeTree state26522 [] cert26522
  · simp
  · decide
def state26523 := stateFrom [14, 9, 19, 4, 2, 0] 4848747556 1247335056
def cert26523 : SearchTree := .node [(5, .node [(15, .node [(22, .node [])]), (22, .node [])]), (10, .node [(15, .node []), (27, .node [])]), (32, .hole 0)]
theorem tree26523 : Closed state26523 := by
  apply closeTree state26523 [state26522] cert26523
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree26522
  · decide
def state26542 := stateFrom [9, 19, 4, 2, 0] 4848747556 1242071696
def cert26542 : SearchTree := .node [(14, .hole 0), (21, .node [(5, .node [(27, .node [])]), (22, .node [(27, .node [])])])]
theorem tree26542 : Closed state26542 := by
  apply closeTree state26542 [state26523] cert26542
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree26523
  · decide
def state26556 := stateFrom [10, 19, 4, 2, 0] 4597088836 1158186256
def cert26556 : SearchTree := .node [(21, .node [])]
theorem tree26556 : Closed state26556 := by
  apply closeTree state26556 [] cert26556
  · simp
  · decide
def state26566 := stateFrom [11, 19, 4, 2, 0] 4496425348 1116244496
def cert26566 : SearchTree := .node []
theorem tree26566 : Closed state26566 := by
  apply closeTree state26566 [] cert26566
  · simp
  · decide
def state26573 := stateFrom [12, 19, 4, 2, 0] 4496425348 1095275536
def cert26573 : SearchTree := .node []
theorem tree26573 : Closed state26573 := by
  apply closeTree state26573 [] cert26573
  · simp
  · decide
def state26591 := stateFrom [13, 19, 4, 2, 0] 4597088836 1084794896
def cert26591 : SearchTree := .node [(21, .node [])]
theorem tree26591 : Closed state26591 := by
  apply closeTree state26591 [] cert26591
  · simp
  · decide
def state26617 := stateFrom [14, 19, 4, 2, 0] 4848747556 1079562256
def cert26617 : SearchTree := .node [(21, .node [(5, .node [(22, .node [])]), (10, .node []), (27, .node [(22, .node [])])])]
theorem tree26617 : Closed state26617 := by
  apply closeTree state26617 [] cert26617
  · simp
  · decide
def state26622 := stateFrom [16, 19, 4, 2, 0] 6446780428 1075691536
def cert26622 : SearchTree := .node []
theorem tree26622 : Closed state26622 := by
  apply closeTree state26622 [] cert26622
  · simp
  · decide
def state26649 := stateFrom [18, 19, 4, 2, 0] 12886097926 1074626576
def cert26649 : SearchTree := .node [(21, .node [(14, .node [(13, .node [])]), (31, .node [(30, .node [])])])]
theorem tree26649 : Closed state26649 := by
  apply closeTree state26649 [] cert26649
  · simp
  · decide
def state26678 := stateFrom [32, 22, 21, 19, 4, 2, 0] 15032844302 1375272016
def cert26678 : SearchTree := .node [(14, .node []), (15, .node [(30, .node [])]), (30, .node [])]
theorem tree26678 : Closed state26678 := by
  apply closeTree state26678 [] cert26678
  · simp
  · decide
def state26679 := stateFrom [22, 21, 19, 4, 2, 0] 15032844302 1081667600
def cert26679 : SearchTree := .node [(31, .node [(14, .node []), (15, .node [(30, .node [])]), (30, .node [])]), (32, .hole 0)]
theorem tree26679 : Closed state26679 := by
  apply closeTree state26679 [state26678] cert26679
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree26678
  · decide
def state26715 := stateFrom [27, 21, 19, 4, 2, 0] 4639033668 1244177040
def cert26715 : SearchTree := .node []
theorem tree26715 : Closed state26715 := by
  apply closeTree state26715 [] cert26715
  · simp
  · decide
def state26727 := stateFrom [30, 21, 19, 4, 2, 0] 4404153092 1344839760
def cert26727 : SearchTree := .node []
theorem tree26727 : Closed state26727 := by
  apply closeTree state26727 [] cert26727
  · simp
  · decide
def state26743 := stateFrom [31, 21, 19, 4, 2, 0] 4450292868 3760758840
def cert26743 : SearchTree := .node [(10, .node []), (22, .node [(5, .node [])])]
theorem tree26743 : Closed state26743 := by
  apply closeTree state26743 [] cert26743
  · simp
  · decide
end E34C.Sorted34

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state26745 := stateFrom [21, 19, 4, 2, 0] 4295098372 1076404240
def cert26745 : SearchTree := .node [(22, .hole 0), (24, .node [(3, .node []), (20, .node [])]), (26, .node [(5, .node [(10, .node [])]), (22, .node [(10, .node [])])]), (27, .hole 1), (30, .hole 2), (31, .hole 3)]
theorem tree26745 : Closed state26745 := by
  apply closeTree state26745 [state26679, state26715, state26727, state26743] cert26745
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree26679
    · exact tree26715
    · exact tree26727
    · exact tree26743
  · decide
def state26749 := stateFrom [22, 19, 4, 2, 0] 6442909708 1079562256
def cert26749 : SearchTree := .node []
theorem tree26749 : Closed state26749 := by
  apply closeTree state26749 [] cert26749
  · simp
  · decide
def state26753 := stateFrom [24, 19, 4, 2, 0] 4833034276 1095275536
def cert26753 : SearchTree := .node []
theorem tree26753 : Closed state26753 := by
  apply closeTree state26753 [] cert26753
  · simp
  · decide
def state26757 := stateFrom [25, 19, 4, 2, 0] 4565639236 1116244496
def cert26757 : SearchTree := .node []
theorem tree26757 : Closed state26757 := by
  apply closeTree state26757 [] cert26757
  · simp
  · decide
def state26759 := stateFrom [26, 19, 4, 2, 0] 4433514628 1158186256
def cert26759 : SearchTree := .node []
theorem tree26759 : Closed state26759 := by
  apply closeTree state26759 [] cert26759
  · simp
  · decide
def state26762 := stateFrom [27, 19, 4, 2, 0] 4370598148 1242071696
def cert26762 : SearchTree := .node []
theorem tree26762 : Closed state26762 := by
  apply closeTree state26762 [] cert26762
  · simp
  · decide
def state26765 := stateFrom [28, 19, 4, 2, 0] 4345431556 1409843536
def cert26765 : SearchTree := .node []
theorem tree26765 : Closed state26765 := by
  apply closeTree state26765 [] cert26765
  · simp
  · decide
def state26767 := stateFrom [29, 19, 4, 2, 0] 4345431556 1745387696
def cert26767 : SearchTree := .node []
theorem tree26767 : Closed state26767 := by
  apply closeTree state26767 [] cert26767
  · simp
  · decide
def state26769 := stateFrom [30, 19, 4, 2, 0] 4370598148 1342734416
def cert26769 : SearchTree := .node []
theorem tree26769 : Closed state26769 := by
  apply closeTree state26769 [] cert26769
  · simp
  · decide
def state26770 := stateFrom [31, 19, 4, 2, 0] 4433514628 3758653496
def cert26770 : SearchTree := .node []
theorem tree26770 : Closed state26770 := by
  apply closeTree state26770 [] cert26770
  · simp
  · decide
def state26771 := stateFrom [33, 19, 4, 2, 0] 4833034276 11811717146
def cert26771 : SearchTree := .node []
theorem tree26771 : Closed state26771 := by
  apply closeTree state26771 [] cert26771
  · simp
  · decide
def state26772 := stateFrom [19, 4, 2, 0] 4295098372 1074298896
def cert26772 : SearchTree := .node [(1, .node [(21, .node [(14, .node [(30, .node [])]), (31, .node [(13, .node [])])]), (22, .node [])]), (5, .hole 0), (6, .hole 1), (7, .node []), (9, .hole 2), (10, .hole 3), (11, .hole 4), (12, .hole 5), (13, .hole 6), (14, .hole 7), (16, .hole 8), (18, .hole 9), (21, .hole 10), (22, .hole 11), (24, .hole 12), (25, .hole 13), (26, .hole 14), (27, .hole 15), (28, .hole 16), (29, .hole 17), (30, .hole 18), (31, .hole 19), (33, .hole 20)]
theorem tree26772 : Closed state26772 := by
  apply closeTree state26772 [state26454, state26481, state26542, state26556, state26566, state26573, state26591, state26617, state26622, state26649, state26745, state26749, state26753, state26757, state26759, state26762, state26765, state26767, state26769, state26770, state26771] cert26772
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree26454
    · exact tree26481
    · exact tree26542
    · exact tree26556
    · exact tree26566
    · exact tree26573
    · exact tree26591
    · exact tree26617
    · exact tree26622
    · exact tree26649
    · exact tree26745
    · exact tree26749
    · exact tree26753
    · exact tree26757
    · exact tree26759
    · exact tree26762
    · exact tree26765
    · exact tree26767
    · exact tree26769
    · exact tree26770
    · exact tree26771
  · decide
def state26821 := stateFrom [32, 6, 5, 21, 4, 2, 0] 12885786630 4238486008
def cert26821 : SearchTree := .node [(14, .node [(31, .node [])]), (31, .node [])]
theorem tree26821 : Closed state26821 := by
  apply closeTree state26821 [] cert26821
  · simp
  · decide
def state26831 := stateFrom [33, 6, 5, 21, 4, 2, 0] 12885786630 4167184632
def cert26831 : SearchTree := .node [(14, .node [(31, .node [])]), (31, .node [])]
theorem tree26831 : Closed state26831 := by
  apply closeTree state26831 [] cert26831
  · simp
  · decide
def state26832 := stateFrom [6, 5, 21, 4, 2, 0] 12885786630 4028768376
def cert26832 : SearchTree := .node [(15, .node [(14, .node [(31, .node [])]), (31, .node [])]), (16, .node [(14, .node [(31, .node [])]), (31, .node [])]), (32, .hole 0), (33, .hole 1)]
theorem tree26832 : Closed state26832 := by
  apply closeTree state26832 [state26821, state26831] cert26832
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree26821
    · exact tree26831
  · decide
def state26870 := stateFrom [32, 23, 5, 21, 4, 2, 0] 12885786630 4204931832
def cert26870 : SearchTree := .node [(14, .node [(31, .node [])]), (31, .node [])]
theorem tree26870 : Closed state26870 := by
  apply closeTree state26870 [] cert26870
  · simp
  · decide
def state26880 := stateFrom [33, 23, 5, 21, 4, 2, 0] 12885786630 4058135672
def cert26880 : SearchTree := .node [(14, .node [(31, .node [])]), (31, .node [])]
theorem tree26880 : Closed state26880 := by
  apply closeTree state26880 [] cert26880
  · simp
  · decide
def state26881 := stateFrom [23, 5, 21, 4, 2, 0] 12885786630 3768723512
def cert26881 : SearchTree := .node [(15, .node [(14, .node [(31, .node [])]), (31, .node [])]), (16, .node [(14, .node [(31, .node [])]), (31, .node [])]), (32, .hole 0), (33, .hole 1)]
theorem tree26881 : Closed state26881 := by
  apply closeTree state26881 [state26870, state26880] cert26881
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree26870
    · exact tree26880
  · decide
def state26887 := stateFrom [5, 21, 4, 2, 0] 12885786630 3760332856
def cert26887 : SearchTree := .node [(6, .hole 0), (23, .hole 1)]
theorem tree26887 : Closed state26887 := by
  apply closeTree state26887 [state26832, state26881] cert26887
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree26832
    · exact tree26881
  · decide
def state26928 := stateFrom [32, 22, 6, 21, 4, 2, 0] 12885786630 1441955152
def cert26928 : SearchTree := .node [(14, .node [(31, .node [])]), (31, .node [])]
theorem tree26928 : Closed state26928 := by
  apply closeTree state26928 [] cert26928
  · simp
  · decide
def state26937 := stateFrom [33, 22, 6, 21, 4, 2, 0] 12885786630 4176640248
def cert26937 : SearchTree := .node [(14, .node [(31, .node [])]), (31, .node [])]
theorem tree26937 : Closed state26937 := by
  apply closeTree state26937 [] cert26937
  · simp
  · decide
def state26938 := stateFrom [22, 6, 21, 4, 2, 0] 12885786630 1349677136
def cert26938 : SearchTree := .node [(15, .node [(14, .node [(31, .node [])]), (31, .node [])]), (16, .node [(14, .node [(31, .node [])]), (31, .node [])]), (32, .hole 0), (33, .hole 1)]
theorem tree26938 : Closed state26938 := by
  apply closeTree state26938 [state26928, state26937] cert26938
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree26928
    · exact tree26937
  · decide
def state26946 := stateFrom [6, 21, 4, 2, 0] 4295524356 1344413776
def cert26946 : SearchTree := .node [(22, .hole 0)]
theorem tree26946 : Closed state26946 := by
  apply closeTree state26946 [state26938] cert26946
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree26938
  · decide
def state26992 := stateFrom [16, 21, 4, 2, 0] 4836593700 1077370896
def cert26992 : SearchTree := .node []
theorem tree26992 : Closed state26992 := by
  apply closeTree state26992 [] cert26992
  · simp
  · decide
def state26998 := stateFrom [18, 21, 4, 2, 0] 6444072972 1076305936
def cert26998 : SearchTree := .node []
theorem tree26998 : Closed state26998 := by
  apply closeTree state26998 [] cert26998
  · simp
  · decide
def state27032 := stateFrom [32, 23, 22, 21, 4, 2, 0] 12885786630 1408400976
def cert27032 : SearchTree := .node [(14, .node [(31, .node [])]), (31, .node [])]
theorem tree27032 : Closed state27032 := by
  apply closeTree state27032 [] cert27032
  · simp
  · decide
def state27041 := stateFrom [33, 23, 22, 21, 4, 2, 0] 12885786630 3790765112
def cert27041 : SearchTree := .node [(14, .node [(31, .node [])]), (31, .node [])]
theorem tree27041 : Closed state27041 := by
  apply closeTree state27041 [] cert27041
  · simp
  · decide
def state27042 := stateFrom [23, 22, 21, 4, 2, 0] 12885786630 1089632272
def cert27042 : SearchTree := .node [(15, .node [(14, .node [(31, .node [])]), (31, .node [])]), (16, .node [(14, .node [(31, .node [])]), (31, .node [])]), (32, .hole 0), (33, .hole 1)]
theorem tree27042 : Closed state27042 := by
  apply closeTree state27042 [state27032, state27041] cert27042
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree27032
    · exact tree27041
  · decide
def state27046 := stateFrom [22, 21, 4, 2, 0] 12885786630 1081241616
def cert27046 : SearchTree := .node [(23, .hole 0)]
theorem tree27046 : Closed state27046 := by
  apply closeTree state27046 [state27042] cert27046
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree27042
  · decide
def state27054 := stateFrom [23, 21, 4, 2, 0] 4295524356 1084368912
def cert27054 : SearchTree := .node []
theorem tree27054 : Closed state27054 := by
  apply closeTree state27054 [] cert27054
  · simp
  · decide
def state27056 := stateFrom [24, 21, 4, 2, 0] 6444072972 1096954896
def cert27056 : SearchTree := .node []
theorem tree27056 : Closed state27056 := by
  apply closeTree state27056 [] cert27056
  · simp
  · decide
def state27059 := stateFrom [26, 21, 4, 2, 0] 4836593700 1159865616
def cert27059 : SearchTree := .node []
theorem tree27059 : Closed state27059 := by
  apply closeTree state27059 [] cert27059
  · simp
  · decide
def state27061 := stateFrom [27, 21, 4, 2, 0] 4572350532 1243751056
def cert27061 : SearchTree := .node []
theorem tree27061 : Closed state27061 := by
  apply closeTree state27061 [] cert27061
  · simp
  · decide
def state27063 := stateFrom [28, 21, 4, 2, 0] 4446520452 1411522896
def cert27063 : SearchTree := .node []
theorem tree27063 : Closed state27063 := by
  apply closeTree state27063 [] cert27063
  · simp
  · decide
def state27065 := stateFrom [29, 21, 4, 2, 0] 4396188420 1747067056
def cert27065 : SearchTree := .node []
theorem tree27065 : Closed state27065 := by
  apply closeTree state27065 [] cert27065
  · simp
  · decide
def state27067 := stateFrom [30, 21, 4, 2, 0] 4396188420 1344413776
def cert27067 : SearchTree := .node []
theorem tree27067 : Closed state27067 := by
  apply closeTree state27067 [] cert27067
  · simp
  · decide
def state27068 := stateFrom [31, 21, 4, 2, 0] 4446520452 3760332856
def cert27068 : SearchTree := .node []
theorem tree27068 : Closed state27068 := by
  apply closeTree state27068 [] cert27068
  · simp
  · decide
def state27069 := stateFrom [33, 21, 4, 2, 0] 4836593700 11813396506
def cert27069 : SearchTree := .node []
theorem tree27069 : Closed state27069 := by
  apply closeTree state27069 [] cert27069
  · simp
  · decide
def state27070 := stateFrom [21, 4, 2, 0] 4295524356 1075978256
def cert27070 : SearchTree := .node [(1, .node []), (5, .hole 0), (6, .hole 1), (7, .node []), (9, .node []), (10, .node []), (11, .node []), (12, .node []), (13, .node []), (14, .node []), (16, .hole 2), (18, .hole 3), (22, .hole 4), (23, .hole 5), (24, .hole 6), (26, .hole 7), (27, .hole 8), (28, .hole 9), (29, .hole 10), (30, .hole 11), (31, .hole 12), (33, .hole 13)]
theorem tree27070 : Closed state27070 := by
  apply closeTree state27070 [state26887, state26946, state26992, state26998, state27046, state27054, state27056, state27059, state27061, state27063, state27065, state27067, state27068, state27069] cert27070
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree26887
    · exact tree26946
    · exact tree26992
    · exact tree26998
    · exact tree27046
    · exact tree27054
    · exact tree27056
    · exact tree27059
    · exact tree27061
    · exact tree27063
    · exact tree27065
    · exact tree27067
    · exact tree27068
    · exact tree27069
  · decide
def state27116 := stateFrom [21, 22, 4, 2, 0] 12886097926 1080930320
def cert27116 : SearchTree := .node [(24, .node [(17, .node [])])]
theorem tree27116 : Closed state27116 := by
  apply closeTree state27116 [] cert27116
  · simp
  · decide
def state27129 := stateFrom [23, 22, 4, 2, 0] 12886523910 1088763920
def cert27129 : SearchTree := .node [(24, .node [(33, .node [])])]
theorem tree27129 : Closed state27129 := by
  apply closeTree state27129 [] cert27129
  · simp
  · decide
end E34C.Sorted34
