import Sorted35Compact64Bundle

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state37455 := stateFrom [21, 12, 5, 0] 1342767264 77615616
def cert37455 : SearchTree := .node [(2, .node []), (14, .node []), (17, .node []), (31, .node [])]
theorem tree37455 : Closed state37455 := by
  apply closeTree state37455 [] cert37455
  · simp
  · decide
def state37480 := stateFrom [22, 12, 5, 0] 1342570656 46150656
def cert37480 : SearchTree := .node [(4, .node []), (15, .node []), (20, .node []), (27, .node []), (29, .node [])]
theorem tree37480 : Closed state37480 := by
  apply closeTree state37480 [] cert37480
  · simp
  · decide
def state37512 := stateFrom [23, 12, 5, 0] 1342570656 25171968
def cert37512 : SearchTree := .node [(2, .node []), (16, .node []), (19, .node []), (21, .node [])]
theorem tree37512 : Closed state37512 := by
  apply closeTree state37512 [] cert37512
  · simp
  · decide
def state37546 := stateFrom [30, 17, 3, 24, 12, 5, 0] 1411990176 13619313996
def cert37546 : SearchTree := .node [(2, .node []), (23, .node [])]
theorem tree37546 : Closed state37546 := by
  apply closeTree state37546 [] cert37546
  · simp
  · decide
def state37548 := stateFrom [17, 3, 24, 12, 5, 0] 1411990176 12910467084
def cert37548 : SearchTree := .node [(9, .node [(2, .node []), (23, .node [])]), (16, .node [(2, .node []), (23, .node [])]), (30, .hole 0)]
theorem tree37548 : Closed state37548 := by
  apply closeTree state37548 [state37546] cert37548
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree37546
  · decide
def state37554 := stateFrom [3, 24, 12, 5, 0] 1411990176 12910073868
def cert37554 : SearchTree := .node [(17, .hole 0)]
theorem tree37554 : Closed state37554 := by
  apply closeTree state37554 [state37548] cert37554
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree37548
  · decide
def state37622 := stateFrom [16, 31, 17, 24, 12, 5, 0] 1344880800 19555326738
def cert37622 : SearchTree := .node [(2, .node []), (9, .node []), (23, .node [])]
theorem tree37622 : Closed state37622 := by
  apply closeTree state37622 [] cert37622
  · simp
  · decide
def state37637 := stateFrom [30, 31, 17, 24, 12, 5, 0] 1344880800 19994656338
def cert37637 : SearchTree := .node [(2, .node []), (9, .node []), (23, .node [])]
theorem tree37637 : Closed state37637 := by
  apply closeTree state37637 [] cert37637
  · simp
  · decide
def state37640 := stateFrom [31, 17, 24, 12, 5, 0] 1344880800 2240158224
def cert37640 : SearchTree := .node [(2, .node [(9, .node []), (23, .node [])]), (14, .node [(9, .node [])]), (16, .hole 0), (30, .hole 1)]
theorem tree37640 : Closed state37640 := by
  apply closeTree state37640 [state37622, state37637] cert37640
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree37622
    · exact tree37637
  · decide
def state37641 := stateFrom [17, 24, 12, 5, 0] 1342767264 25565184
def cert37641 : SearchTree := .node [(31, .hole 0)]
theorem tree37641 : Closed state37641 := by
  apply closeTree state37641 [state37640] cert37641
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree37640
  · decide
def state37660 := stateFrom [24, 12, 5, 0] 1342767264 25171968
def cert37660 : SearchTree := .node [(3, .hole 0), (4, .node []), (8, .node []), (9, .node []), (14, .node []), (17, .hole 1), (18, .node []), (20, .node []), (29, .node []), (31, .node [])]
theorem tree37660 : Closed state37660 := by
  apply closeTree state37660 [state37554, state37641] cert37660
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree37554
    · exact tree37641
  · decide
def state37727 := stateFrom [27, 25, 12, 5, 0] 9933193380 180368640
def cert37727 : SearchTree := .node [(32, .node [(15, .node [(8, .node []), (13, .node [])]), (28, .node [(8, .node []), (13, .node []), (21, .node [])])])]
theorem tree37727 : Closed state37727 := by
  apply closeTree state37727 [] cert37727
  · simp
  · decide
def state37731 := stateFrom [25, 12, 5, 0] 1343258784 46150656
def cert37731 : SearchTree := .node [(1, .node []), (4, .node []), (17, .node []), (18, .node []), (19, .node []), (27, .hole 0), (32, .node [])]
theorem tree37731 : Closed state37731 := by
  apply closeTree state37731 [state37727] cert37731
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree37727
  · decide
def state37755 := stateFrom [27, 12, 5, 0] 1346379936 143692032
def cert37755 : SearchTree := .node [(2, .node []), (14, .node []), (17, .node []), (25, .node []), (34, .node [])]
theorem tree37755 : Closed state37755 := by
  apply closeTree state37755 [] cert37755
  · simp
  · decide
def state37788 := stateFrom [29, 12, 5, 0] 1358956704 545656896
def cert37788 : SearchTree := .node [(1, .node []), (19, .node []), (22, .node []), (34, .node [])]
theorem tree37788 : Closed state37788 := by
  apply closeTree state37788 [] cert37788
  · simp
  · decide
def state37825 := stateFrom [28, 17, 3, 31, 12, 5, 0] 1411400352 15092096028
def cert37825 : SearchTree := .node [(2, .node []), (23, .node [])]
theorem tree37825 : Closed state37825 := by
  apply closeTree state37825 [] cert37825
  · simp
  · decide
def state37837 := stateFrom [30, 17, 3, 31, 12, 5, 0] 1411400352 32393606430
def cert37837 : SearchTree := .node [(2, .node []), (4, .node [(16, .node [])]), (16, .node []), (23, .node []), (25, .node [])]
theorem tree37837 : Closed state37837 := by
  apply closeTree state37837 [] cert37837
  · simp
  · decide
def state37839 := stateFrom [17, 3, 31, 12, 5, 0] 1411400352 15041761308
def cert37839 : SearchTree := .node [(9, .node [(2, .node []), (4, .node [(16, .node [])]), (16, .node [(18, .node [])]), (18, .node []), (23, .node [])]), (28, .hole 0), (30, .hole 1)]
theorem tree37839 : Closed state37839 := by
  apply closeTree state37839 [state37825, state37837] cert37839
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree37825
    · exact tree37837
  · decide
def state37845 := stateFrom [3, 31, 12, 5, 0] 1409286816 15041368092
def cert37845 : SearchTree := .node [(17, .hole 0)]
theorem tree37845 : Closed state37845 := by
  apply closeTree state37845 [state37839] cert37845
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree37839
  · decide
def state37870 := stateFrom [31, 12, 5, 0] 1409286816 2156466192
def cert37870 : SearchTree := .node [(3, .hole 0), (17, .node []), (21, .node []), (22, .node [])]
theorem tree37870 : Closed state37870 := by
  apply closeTree state37870 [state37845] cert37870
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree37845
  · decide
def state37902 := stateFrom [32, 12, 5, 0] 1476395424 4304441352
def cert37902 : SearchTree := .node [(2, .node []), (4, .node []), (19, .node []), (22, .node []), (25, .node [])]
theorem tree37902 : Closed state37902 := by
  apply closeTree state37902 [] cert37902
  · simp
  · decide
def state37971 := stateFrom [18, 33, 12, 5, 0] 1880129760 8605036548
def cert37971 : SearchTree := .node []
theorem tree37971 : Closed state37971 := by
  apply closeTree state37971 [] cert37971
  · simp
  · decide
def state37995 := stateFrom [20, 33, 12, 5, 0] 1480597920 8601522180
def cert37995 : SearchTree := .node [(25, .node [(8, .node [(21, .node [])]), (22, .node [(14, .node [])])])]
theorem tree37995 : Closed state37995 := by
  apply closeTree state37995 [] cert37995
  · simp
  · decide
def state37999 := stateFrom [22, 33, 12, 5, 0] 1392512160 8605036548
def cert37999 : SearchTree := .node []
theorem tree37999 : Closed state37999 := by
  apply closeTree state37999 [] cert37999
  · simp
  · decide
def state38002 := stateFrom [23, 33, 12, 5, 0] 1392512160 8600834052
def cert38002 : SearchTree := .node []
theorem tree38002 : Closed state38002 := by
  apply closeTree state38002 [] cert38002
  · simp
  · decide
def state38004 := stateFrom [25, 33, 12, 5, 0] 1480597920 8635077636
def cert38004 : SearchTree := .node []
theorem tree38004 : Closed state38004 := by
  apply closeTree state38004 [] cert38004
  · simp
  · decide
def state38006 := stateFrom [27, 33, 12, 5, 0] 1880129760 8738861316
def cert38006 : SearchTree := .node []
theorem tree38006 : Closed state38006 := by
  apply closeTree state38006 [] cert38006
  · simp
  · decide
def state38008 := stateFrom [32, 33, 12, 5, 0] 18523127970 13029626124
def cert38008 : SearchTree := .node []
theorem tree38008 : Closed state38008 := by
  apply closeTree state38008 [] cert38008
  · simp
  · decide
end E34C.Sorted35

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state38009 := stateFrom [33, 12, 5, 0] 1342177440 8600440836
def cert38009 : SearchTree := .node [(2, .node []), (3, .node []), (4, .node []), (8, .node []), (11, .node []), (13, .node []), (15, .node []), (17, .node []), (18, .hole 0), (20, .hole 1), (22, .hole 2), (23, .hole 3), (25, .hole 4), (27, .hole 5), (32, .hole 6)]
theorem tree38009 : Closed state38009 := by
  apply closeTree state38009 [state37971, state37995, state37999, state38002, state38004, state38006, state38008] cert38009
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree37971
    · exact tree37995
    · exact tree37999
    · exact tree38002
    · exact tree38004
    · exact tree38006
    · exact tree38008
  · decide
def state38044 := stateFrom [34, 12, 5, 0] 1879048416 17192464386
def cert38044 : SearchTree := .node [(4, .node []), (18, .node []), (19, .node []), (20, .node []), (23, .node []), (27, .node []), (32, .node [])]
theorem tree38044 : Closed state38044 := by
  apply closeTree state38044 [] cert38044
  · simp
  · decide
def state38045 := stateFrom [12, 5, 0] 1342177440 8392704
def cert38045 : SearchTree := .node [(13, .node [(4, .node []), (17, .node []), (18, .node []), (19, .node []), (20, .node []), (21, .node [])]), (14, .hole 0), (15, .hole 1), (16, .hole 2), (18, .hole 3), (21, .hole 4), (22, .hole 5), (23, .hole 6), (24, .hole 7), (25, .hole 8), (27, .hole 9), (29, .hole 10), (31, .hole 11), (32, .hole 12), (33, .hole 13), (34, .hole 14)]
theorem tree38045 : Closed state38045 := by
  apply closeTree state38045 [state37241, state37314, state37355, state37409, state37455, state37480, state37512, state37660, state37731, state37755, state37788, state37870, state37902, state38009, state38044] cert38045
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree37241
    · exact tree37314
    · exact tree37355
    · exact tree37409
    · exact tree37455
    · exact tree37480
    · exact tree37512
    · exact tree37660
    · exact tree37731
    · exact tree37755
    · exact tree37788
    · exact tree37870
    · exact tree37902
    · exact tree38009
    · exact tree38044
  · decide
def state38048 := stateFrom [5, 0] 1073741856 0
def cert38048 : SearchTree := .node [(1, .hole 0), (2, .hole 1), (3, .hole 2), (4, .hole 3), (6, .hole 4), (7, .hole 5), (10, .hole 6), (12, .hole 7), (15, .node []), (25, .node [])]
theorem tree38048 : Closed state38048 := by
  apply closeTree state38048 [state29554, state31063, state32803, state34291, state35590, state36963, state37154, state38045] cert38048
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree29554
    · exact tree31063
    · exact tree32803
    · exact tree34291
    · exact tree35590
    · exact tree36963
    · exact tree37154
    · exact tree38045
  · decide
def state38092 := stateFrom [31, 8, 2, 1, 7, 0] 1887441120 28068284694
def cert38092 : SearchTree := .node [(5, .node [(17, .node [])]), (23, .node [(11, .node []), (17, .node [(18, .node [])]), (18, .node [])])]
theorem tree38092 : Closed state38092 := by
  apply closeTree state38092 [] cert38092
  · simp
  · decide
def state38095 := stateFrom [8, 2, 1, 7, 0] 1879048416 25904021766
def cert38095 : SearchTree := .node [(15, .node []), (19, .node []), (31, .hole 0)]
theorem tree38095 : Closed state38095 := by
  apply closeTree state38095 [state38092] cert38095
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree38092
  · decide
def state38150 := stateFrom [32, 2, 1, 7, 0] 4026532080 30098326542
def cert38150 : SearchTree := .node []
theorem tree38150 : Closed state38150 := by
  apply closeTree state38150 [] cert38150
  · simp
  · decide
def state38151 := stateFrom [33, 2, 1, 7, 0] 8321499384 25836913158
def cert38151 : SearchTree := .node []
theorem tree38151 : Closed state38151 := by
  apply closeTree state38151 [] cert38151
  · simp
  · decide
def state38152 := stateFrom [2, 1, 7, 0] 1879048416 25769803782
def cert38152 : SearchTree := .node [(8, .hole 0), (9, .node []), (15, .node []), (16, .node []), (19, .node []), (23, .node []), (24, .node []), (25, .node []), (31, .node []), (32, .hole 1), (33, .hole 2)]
theorem tree38152 : Closed state38152 := by
  apply closeTree state38152 [state38095, state38150, state38151] cert38152
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree38095
    · exact tree38150
    · exact tree38151
  · decide
def state38269 := stateFrom [5, 1, 7, 0] 9395241156 20401094706
def cert38269 : SearchTree := .node [(3, .node []), (8, .node [(11, .node [])]), (11, .node []), (12, .node []), (15, .node []), (30, .node []), (34, .node [])]
theorem tree38269 : Closed state38269 := by
  apply closeTree state38269 [] cert38269
  · simp
  · decide
def state38305 := stateFrom [9, 1, 7, 0] 9395241156 17381196546
def cert38305 : SearchTree := .node [(3, .node []), (15, .node []), (23, .node []), (30, .node []), (34, .node [])]
theorem tree38305 : Closed state38305 := by
  apply closeTree state38305 [] cert38305
  · simp
  · decide
def state38353 := stateFrom [33, 10, 1, 7, 0] 5108666568 25870468614
def cert38353 : SearchTree := .node []
theorem tree38353 : Closed state38353 := by
  apply closeTree state38353 [] cert38353
  · simp
  · decide
def state38355 := stateFrom [10, 1, 7, 0] 5100273864 17280534018
def cert38355 : SearchTree := .node [(8, .node []), (16, .node []), (17, .node []), (22, .node []), (23, .node [(30, .node [])]), (24, .node []), (30, .node []), (33, .hole 0)]
theorem tree38355 : Closed state38355 := by
  apply closeTree state38355 [state38353] cert38355
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree38353
  · decide
def state38379 := stateFrom [31, 8, 5, 11, 1, 7, 0] 7247757528 27104681766
def cert38379 : SearchTree := .node [(24, .node []), (25, .node []), (27, .node [])]
theorem tree38379 : Closed state38379 := by
  apply closeTree state38379 [] cert38379
  · simp
  · decide
def state38380 := stateFrom [8, 5, 11, 1, 7, 0] 7247757528 27028098342
def cert38380 : SearchTree := .node [(6, .node []), (28, .node [(21, .node []), (24, .node []), (25, .node [])]), (31, .hole 0)]
theorem tree38380 : Closed state38380 := by
  apply closeTree state38380 [state38379] cert38380
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree38379
  · decide
def state38387 := stateFrom [5, 11, 1, 7, 0] 2952790224 26893880358
def cert38387 : SearchTree := .node [(8, .hole 0)]
theorem tree38387 : Closed state38387 := by
  apply closeTree state38387 [state38380] cert38387
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree38380
  · decide
def state38419 := stateFrom [11, 1, 7, 0] 2952790224 17230203906
def cert38419 : SearchTree := .node [(5, .hole 0), (8, .node []), (15, .node [(32, .node [])]), (32, .node [])]
theorem tree38419 : Closed state38419 := by
  apply closeTree state38419 [state38387] cert38419
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree38387
  · decide
def state38462 := stateFrom [12, 1, 7, 0] 1879048416 17205041154
def cert38462 : SearchTree := .node [(3, .node []), (8, .node []), (17, .node []), (19, .node []), (31, .node [])]
theorem tree38462 : Closed state38462 := by
  apply closeTree state38462 [] cert38462
  · simp
  · decide
def state38511 := stateFrom [9, 13, 1, 7, 0] 3087008208 25849508358
def cert38511 : SearchTree := .node []
theorem tree38511 : Closed state38511 := by
  apply closeTree state38511 [] cert38511
  · simp
  · decide
def state38520 := stateFrom [15, 13, 1, 7, 0] 9397354692 17327763714
def cert38520 : SearchTree := .node []
theorem tree38520 : Closed state38520 := by
  apply closeTree state38520 [] cert38520
  · simp
  · decide
def state38527 := stateFrom [16, 13, 1, 7, 0] 5101355208 17260163586
def cert38527 : SearchTree := .node []
theorem tree38527 : Closed state38527 := by
  apply closeTree state38527 [] cert38527
  · simp
  · decide
def state38533 := stateFrom [17, 13, 1, 7, 0] 2953380048 17226413058
def cert38533 : SearchTree := .node []
theorem tree38533 : Closed state38533 := by
  apply closeTree state38533 [] cert38533
  · simp
  · decide
def state38558 := stateFrom [28, 30, 19, 13, 1, 7, 0] 822479040 27061252902
def cert38558 : SearchTree := .node [(4, .node []), (10, .node []), (34, .node [])]
theorem tree38558 : Closed state38558 := by
  apply closeTree state38558 [] cert38558
  · simp
  · decide
def state38561 := stateFrom [30, 19, 13, 1, 7, 0] 822479040 18266796066
def cert38561 : SearchTree := .node [(11, .node [(4, .node []), (5, .node []), (22, .node [])]), (17, .node [(10, .node []), (34, .node [])]), (28, .hole 0)]
theorem tree38561 : Closed state38561 := by
  apply closeTree state38561 [state38558] cert38561
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree38558
  · decide
def state38564 := stateFrom [19, 13, 1, 7, 0] 805699776 17193054210
def cert38564 : SearchTree := .node [(30, .hole 0)]
theorem tree38564 : Closed state38564 := by
  apply closeTree state38564 [state38561] cert38564
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree38561
  · decide
def state38569 := stateFrom [20, 13, 1, 7, 0] 805896384 17193545730
def cert38569 : SearchTree := .node []
theorem tree38569 : Closed state38569 := by
  apply closeTree state38569 [] cert38569
  · simp
  · decide
def state38573 := stateFrom [21, 13, 1, 7, 0] 940605888 17194577922
def cert38573 : SearchTree := .node []
theorem tree38573 : Closed state38573 := by
  apply closeTree state38573 [] cert38573
  · simp
  · decide
def state38577 := stateFrom [22, 13, 1, 7, 0] 874529472 17193545730
def cert38577 : SearchTree := .node []
theorem tree38577 : Closed state38577 := by
  apply closeTree state38577 [] cert38577
  · simp
  · decide
def state38581 := stateFrom [27, 13, 1, 7, 0] 874529472 17327763714
def cert38581 : SearchTree := .node []
theorem tree38581 : Closed state38581 := by
  apply closeTree state38581 [] cert38581
  · simp
  · decide
def state38585 := stateFrom [30, 13, 1, 7, 0] 805699776 18266206242
def cert38585 : SearchTree := .node []
theorem tree38585 : Closed state38585 := by
  apply closeTree state38585 [] cert38585
  · simp
  · decide
def state38587 := stateFrom [31, 13, 1, 7, 0] 1879441632 19356727314
def cert38587 : SearchTree := .node []
theorem tree38587 : Closed state38587 := by
  apply closeTree state38587 [] cert38587
  · simp
  · decide
def state38589 := stateFrom [32, 13, 1, 7, 0] 2953380048 21520987146
def cert38589 : SearchTree := .node []
theorem tree38589 : Closed state38589 := by
  apply closeTree state38589 [] cert38589
  · simp
  · decide
def state38590 := stateFrom [33, 13, 1, 7, 0] 5101355208 25849508358
def cert38590 : SearchTree := .node []
theorem tree38590 : Closed state38590 := by
  apply closeTree state38590 [] cert38590
  · simp
  · decide
def state38591 := stateFrom [34, 13, 1, 7, 0] 9397354692 17326682370
def cert38591 : SearchTree := .node []
theorem tree38591 : Closed state38591 := by
  apply closeTree state38591 [] cert38591
  · simp
  · decide
end E34C.Sorted35
