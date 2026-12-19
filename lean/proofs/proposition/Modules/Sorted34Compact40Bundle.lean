import Sorted34Compact38Bundle

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state24040 := stateFrom [21, 5, 22, 3, 2, 0] 12886425606 2691215400
def cert24040 : SearchTree := .node [(14, .node [(15, .node []), (30, .node [])]), (32, .node [(15, .node []), (31, .node [])]), (33, .hole 0)]
theorem tree24040 : Closed state24040 := by
  apply closeTree state24040 [state24039] cert24040
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree24039
  · decide
def state24063 := stateFrom [5, 22, 3, 2, 0] 12886097926 2689110056
def cert24063 : SearchTree := .node [(21, .hole 0), (23, .node [(32, .node [(15, .node [])]), (33, .node [(15, .node []), (31, .node [])])])]
theorem tree24063 : Closed state24063 := by
  apply closeTree state24063 [state24040] cert24063
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree24040
  · decide
def state24108 := stateFrom [21, 22, 3, 2, 0] 12886294534 2154344456
def cert24108 : SearchTree := .node [(23, .node [(14, .node []), (32, .node [(15, .node []), (30, .node [])]), (33, .node [(15, .node []), (31, .node [])])])]
theorem tree24108 : Closed state24108 := by
  apply closeTree state24108 [] cert24108
  · simp
  · decide
def state24120 := stateFrom [22, 3, 2, 0] 12885966854 2152239112
def cert24120 : SearchTree := .node [(5, .hole 0), (8, .node []), (17, .node []), (21, .hole 1), (23, .node []), (24, .node [])]
theorem tree24120 : Closed state24120 := by
  apply closeTree state24120 [state24063, state24108] cert24120
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree24063
    · exact tree24108
  · decide
def state24171 := stateFrom [24, 23, 3, 2, 0] 12887007238 2177915912
def cert24171 : SearchTree := .node []
theorem tree24171 : Closed state24171 := by
  apply closeTree state24171 [] cert24171
  · simp
  · decide
def state24176 := stateFrom [25, 23, 3, 2, 0] 12891205638 2190494216
def cert24176 : SearchTree := .node []
theorem tree24176 : Closed state24176 := by
  apply closeTree state24176 [] cert24176
  · simp
  · decide
def state24180 := stateFrom [30, 23, 3, 2, 0] 13021225094 3499116632
def cert24180 : SearchTree := .node []
theorem tree24180 : Closed state24180 := by
  apply closeTree state24180 [] cert24180
  · simp
  · decide
def state24182 := stateFrom [23, 3, 2, 0] 12887007238 2156939272
def cert24182 : SearchTree := .node [(5, .node [(22, .node [])]), (16, .node []), (19, .node []), (22, .node [(24, .node [(19, .node [(6, .node [])])])]), (24, .hole 0), (25, .hole 1), (30, .hole 2)]
theorem tree24182 : Closed state24182 := by
  apply closeTree state24182 [state24171, state24176, state24180] cert24182
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree24171
    · exact tree24176
    · exact tree24180
  · decide
def state24227 := stateFrom [25, 24, 3, 2, 0] 12889100294 2208312840
def cert24227 : SearchTree := .node []
theorem tree24227 : Closed state24227 := by
  apply closeTree state24227 [] cert24227
  · simp
  · decide
def state24229 := stateFrom [26, 24, 3, 2, 0] 12897490950 2233476360
def cert24229 : SearchTree := .node []
theorem tree24229 : Closed state24229 := by
  apply closeTree state24229 [] cert24229
  · simp
  · decide
def state24232 := stateFrom [24, 3, 2, 0] 12889100294 2166367240
def cert24232 : SearchTree := .node [(5, .node []), (15, .node [(26, .node [])]), (23, .node [(25, .node [(33, .node [(19, .node []), (31, .node [])])])]), (25, .hole 0), (26, .hole 1)]
theorem tree24232 : Closed state24232 := by
  apply closeTree state24232 [state24227, state24229] cert24232
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree24227
    · exact tree24229
  · decide
def state24297 := stateFrom [33, 26, 24, 25, 3, 2, 0] 12895397894 3477084056
def cert24297 : SearchTree := .node [(10, .node []), (20, .node []), (31, .node [])]
theorem tree24297 : Closed state24297 := by
  apply closeTree state24297 [] cert24297
  · simp
  · decide
def state24298 := stateFrom [26, 24, 25, 3, 2, 0] 12895397894 2269124360
def cert24298 : SearchTree := .node [(21, .node [(10, .node []), (19, .node [])]), (32, .node [(30, .node [])]), (33, .hole 0)]
theorem tree24298 : Closed state24298 := by
  apply closeTree state24298 [state24297] cert24298
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree24297
  · decide
def state24300 := stateFrom [24, 25, 3, 2, 0] 12895397894 2202015240
def cert24300 : SearchTree := .node [(26, .hole 0)]
theorem tree24300 : Closed state24300 := by
  apply closeTree state24300 [state24298] cert24300
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree24298
  · decide
def state24308 := stateFrom [25, 3, 2, 0] 12893292550 2185237000
def cert24308 : SearchTree := .node [(5, .node []), (14, .node [(27, .node [(11, .node [(22, .node [])])])]), (24, .hole 0), (26, .node []), (27, .node []), (31, .node [])]
theorem tree24308 : Closed state24308 := by
  apply closeTree state24308 [state24300] cert24308
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree24300
  · decide
def state24365 := stateFrom [33, 27, 25, 26, 3, 2, 0] 12905878534 3732933592
def cert24365 : SearchTree := .node [(9, .node []), (11, .node [(31, .node [])]), (21, .node []), (31, .node [])]
theorem tree24365 : Closed state24365 := by
  apply closeTree state24365 [] cert24365
  · simp
  · decide
def state24366 := stateFrom [27, 25, 26, 3, 2, 0] 12905878534 2390756232
def cert24366 : SearchTree := .node [(10, .node [(11, .node [])]), (22, .node [(20, .node []), (21, .node [])]), (32, .node [(30, .node [])]), (33, .hole 0)]
theorem tree24366 : Closed state24366 := by
  apply closeTree state24366 [state24365] cert24366
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree24365
  · decide
def state24367 := stateFrom [25, 26, 3, 2, 0] 12905878534 2256538376
def cert24367 : SearchTree := .node [(27, .hole 0)]
theorem tree24367 : Closed state24367 := by
  apply closeTree state24367 [state24366] cert24367
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree24366
  · decide
def state24370 := stateFrom [26, 3, 2, 0] 12901680134 2222983432
def cert24370 : SearchTree := .node [(5, .node []), (16, .node []), (25, .hole 0), (27, .node []), (28, .node [])]
theorem tree24370 : Closed state24370 := by
  apply closeTree state24370 [state24367] cert24370
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree24367
  · decide
def state24431 := stateFrom [26, 27, 3, 2, 0] 12926847494 2365588872
def cert24431 : SearchTree := .node [(28, .node [(23, .node [(21, .node []), (22, .node [])])])]
theorem tree24431 : Closed state24431 := by
  apply closeTree state24431 [] cert24431
  · simp
  · decide
def state24434 := stateFrom [29, 27, 3, 2, 0] 12985565958 2835350696
def cert24434 : SearchTree := .node []
theorem tree24434 : Closed state24434 := by
  apply closeTree state24434 [] cert24434
  · simp
  · decide
def state24436 := stateFrom [27, 3, 2, 0] 12918456838 2298479752
def cert24436 : SearchTree := .node [(5, .node []), (14, .node []), (15, .node [(26, .node [(23, .node [])])]), (18, .node []), (19, .node []), (26, .hole 0), (28, .node []), (29, .hole 1)]
theorem tree24436 : Closed state24436 := by
  apply closeTree state24436 [state24431, state24434] cert24436
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree24431
    · exact tree24434
  · decide
def state24496 := stateFrom [29, 28, 3, 2, 0] 12952011014 3120562920
def cert24496 : SearchTree := .node []
theorem tree24496 : Closed state24496 := by
  apply closeTree state24496 [] cert24496
  · simp
  · decide
def state24497 := stateFrom [30, 28, 3, 2, 0] 13086228870 3523215960
def cert24497 : SearchTree := .node []
theorem tree24497 : Closed state24497 := by
  apply closeTree state24497 [] cert24497
  · simp
  · decide
def state24498 := stateFrom [28, 3, 2, 0] 12952011014 2449474120
def cert24498 : SearchTree := .node [(5, .node []), (7, .node []), (11, .node [(29, .node [(17, .node [])])]), (20, .node []), (27, .node [(29, .node [])]), (29, .hole 0), (30, .hole 1)]
theorem tree24498 : Closed state24498 := by
  apply closeTree state24498 [state24496, state24497] cert24498
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree24496
    · exact tree24497
  · decide
def state24562 := stateFrom [30, 28, 29, 3, 2, 0] 13052674694 4093641080
def cert24562 : SearchTree := .node [(25, .node [(18, .node [(24, .node [])]), (24, .node [])]), (33, .node [(6, .node []), (8, .node []), (24, .node [])])]
theorem tree24562 : Closed state24562 := by
  apply closeTree state24562 [] cert24562
  · simp
  · decide
def state24563 := stateFrom [28, 29, 3, 2, 0] 13052674694 3019899240
def cert24563 : SearchTree := .node [(30, .hole 0)]
theorem tree24563 : Closed state24563 := by
  apply closeTree state24563 [state24562] cert24563
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree24562
  · decide
end E34C.Sorted34

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state24566 := stateFrom [29, 3, 2, 0] 13019119750 2751463720
def cert24566 : SearchTree := .node [(5, .node []), (12, .node []), (20, .node []), (22, .node []), (28, .hole 0), (30, .node []), (31, .node [])]
theorem tree24566 : Closed state24566 := by
  apply closeTree state24566 [state24563] cert24566
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree24563
  · decide
def state24625 := stateFrom [29, 30, 3, 2, 0] 13220446534 3892314296
def cert24625 : SearchTree := .node [(31, .node [(6, .node [(7, .node []), (12, .node [])]), (26, .node [(18, .node []), (20, .node [])])])]
theorem tree24625 : Closed state24625 := by
  apply closeTree state24625 [] cert24625
  · simp
  · decide
def state24627 := stateFrom [30, 3, 2, 0] 13153337414 3355443352
def cert24627 : SearchTree := .node [(5, .node []), (9, .node []), (29, .hole 0), (31, .node [])]
theorem tree24627 : Closed state24627 := by
  apply closeTree state24627 [state24625] cert24627
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree24625
  · decide
def state24670 := stateFrom [31, 3, 2, 0] 13421772838 2415919176
def cert24670 : SearchTree := .node [(8, .node []), (14, .node []), (17, .node []), (26, .node []), (27, .node []), (30, .node [])]
theorem tree24670 : Closed state24670 := by
  apply closeTree state24670 [] cert24670
  · simp
  · decide
def state24671 := stateFrom [3, 2, 0] 12884901894 2147483656
def cert24671 : SearchTree := .node [(6, .hole 0), (7, .node [(8, .node []), (9, .node []), (12, .node []), (22, .node [])]), (8, .hole 1), (9, .hole 2), (10, .hole 3), (11, .hole 4), (12, .hole 5), (13, .hole 6), (14, .hole 7), (15, .hole 8), (16, .hole 9), (17, .hole 10), (19, .hole 11), (20, .hole 12), (21, .hole 13), (22, .hole 14), (23, .hole 15), (24, .hole 16), (25, .hole 17), (26, .hole 18), (27, .hole 19), (28, .hole 20), (29, .hole 21), (30, .hole 22), (31, .hole 23)]
theorem tree24671 : Closed state24671 := by
  apply closeTree state24671 [state23009, state23116, state23180, state23240, state23325, state23395, state23476, state23551, state23628, state23687, state23753, state23817, state23934, state24009, state24120, state24182, state24232, state24308, state24370, state24436, state24498, state24566, state24627, state24670] cert24671
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree23009
    · exact tree23116
    · exact tree23180
    · exact tree23240
    · exact tree23325
    · exact tree23395
    · exact tree23476
    · exact tree23551
    · exact tree23628
    · exact tree23687
    · exact tree23753
    · exact tree23817
    · exact tree23934
    · exact tree24009
    · exact tree24120
    · exact tree24182
    · exact tree24232
    · exact tree24308
    · exact tree24370
    · exact tree24436
    · exact tree24498
    · exact tree24566
    · exact tree24627
    · exact tree24670
  · decide
def state24727 := stateFrom [12, 5, 4, 2, 0] 6643777932 10221524018
def cert24727 : SearchTree := .node []
theorem tree24727 : Closed state24727 := by
  apply closeTree state24727 [] cert24727
  · simp
  · decide
def state24738 := stateFrom [18, 5, 4, 2, 0] 6445621260 10200875058
def cert24738 : SearchTree := .node []
theorem tree24738 : Closed state24738 := by
  apply closeTree state24738 [] cert24738
  · simp
  · decide
def state24743 := stateFrom [21, 5, 4, 2, 0] 6442909708 10203209778
def cert24743 : SearchTree := .node []
theorem tree24743 : Closed state24743 := by
  apply closeTree state24743 [] cert24743
  · simp
  · decide
def state24745 := stateFrom [22, 5, 4, 2, 0] 6442909708 10205810738
def cert24745 : SearchTree := .node []
theorem tree24745 : Closed state24745 := by
  apply closeTree state24745 [] cert24745
  · simp
  · decide
def state24748 := stateFrom [23, 5, 4, 2, 0] 6443335692 10211043378
def cert24748 : SearchTree := .node []
theorem tree24748 : Closed state24748 := by
  apply closeTree state24748 [] cert24748
  · simp
  · decide
def state24755 := stateFrom [30, 5, 4, 2, 0] 6543115020 10468982898
def cert24755 : SearchTree := .node []
theorem tree24755 : Closed state24755 := by
  apply closeTree state24755 [] cert24755
  · simp
  · decide
def state24756 := stateFrom [5, 4, 2, 0] 6442450956 10200547378
def cert24756 : SearchTree := .node [(7, .node [(21, .node [(17, .node [])]), (22, .node [(16, .node [])]), (23, .node [(16, .node [])])]), (11, .node []), (12, .hole 0), (18, .hole 1), (21, .hole 2), (22, .hole 3), (23, .hole 4), (30, .hole 5)]
theorem tree24756 : Closed state24756 := by
  apply closeTree state24756 [state24727, state24738, state24743, state24745, state24748, state24755] cert24756
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree24727
    · exact tree24738
    · exact tree24743
    · exact tree24745
    · exact tree24748
    · exact tree24755
  · decide
def state24837 := stateFrom [12, 7, 4, 2, 0] 4898947364 3376419992
def cert24837 : SearchTree := .node [(33, .node [(8, .node [(3, .node [])]), (13, .node [(18, .node [])]), (21, .node []), (26, .node [(18, .node [])])])]
theorem tree24837 : Closed state24837 := by
  apply closeTree state24837 [] cert24837
  · simp
  · decide
def state24842 := stateFrom [13, 7, 4, 2, 0] 5133828708 3365939352
def cert24842 : SearchTree := .node []
theorem tree24842 : Closed state24842 := by
  apply closeTree state24842 [] cert24842
  · simp
  · decide
def state24848 := stateFrom [15, 7, 4, 2, 0] 4907338020 3358105752
def cert24848 : SearchTree := .node []
theorem tree24848 : Closed state24848 := by
  apply closeTree state24848 [] cert24848
  · simp
  · decide
def state24852 := stateFrom [16, 7, 4, 2, 0] 4869591588 3356835992
def cert24852 : SearchTree := .node []
theorem tree24852 : Closed state24852 := by
  apply closeTree state24852 [] cert24852
  · simp
  · decide
def state24858 := stateFrom [18, 7, 4, 2, 0] 4841293860 3355771032
def cert24858 : SearchTree := .node []
theorem tree24858 : Closed state24858 := by
  apply closeTree state24858 [] cert24858
  · simp
  · decide
def state24862 := stateFrom [21, 7, 4, 2, 0] 4833034276 3358105752
def cert24862 : SearchTree := .node []
theorem tree24862 : Closed state24862 := by
  apply closeTree state24862 [] cert24862
  · simp
  · decide
def state24866 := stateFrom [22, 7, 4, 2, 0] 4832722980 3360706712
def cert24866 : SearchTree := .node []
theorem tree24866 : Closed state24866 := by
  apply closeTree state24866 [] cert24866
  · simp
  · decide
def state24869 := stateFrom [23, 7, 4, 2, 0] 4832722980 3365939352
def cert24869 : SearchTree := .node []
theorem tree24869 : Closed state24869 := by
  apply closeTree state24869 [] cert24869
  · simp
  · decide
def state24872 := stateFrom [24, 7, 4, 2, 0] 4833034276 3376419992
def cert24872 : SearchTree := .node []
theorem tree24872 : Closed state24872 := by
  apply closeTree state24872 [] cert24872
  · simp
  · decide
def state24875 := stateFrom [25, 7, 4, 2, 0] 4834271268 3397388952
def cert24875 : SearchTree := .node []
theorem tree24875 : Closed state24875 := by
  apply closeTree state24875 [] cert24875
  · simp
  · decide
def state24877 := stateFrom [26, 7, 4, 2, 0] 4836593700 3439330712
def cert24877 : SearchTree := .node []
theorem tree24877 : Closed state24877 := by
  apply closeTree state24877 [] cert24877
  · simp
  · decide
def state24880 := stateFrom [27, 7, 4, 2, 0] 4841293860 3388998296
def cert24880 : SearchTree := .node []
theorem tree24880 : Closed state24880 := by
  apply closeTree state24880 [] cert24880
  · simp
  · decide
def state24881 := stateFrom [28, 7, 4, 2, 0] 4850721828 3690987992
def cert24881 : SearchTree := .node []
theorem tree24881 : Closed state24881 := by
  apply closeTree state24881 [] cert24881
  · simp
  · decide
def state24883 := stateFrom [33, 7, 4, 2, 0] 4898947364 11945377946
def cert24883 : SearchTree := .node []
theorem tree24883 : Closed state24883 := by
  apply closeTree state24883 [] cert24883
  · simp
  · decide
def state24884 := stateFrom [7, 4, 2, 0] 4831838244 3355443352
def cert24884 : SearchTree := .node [(6, .node []), (9, .node [(21, .node [(17, .node [])]), (26, .node []), (33, .node [(24, .node [(22, .node [])])])]), (12, .hole 0), (13, .hole 1), (15, .hole 2), (16, .hole 3), (18, .hole 4), (21, .hole 5), (22, .hole 6), (23, .hole 7), (24, .hole 8), (25, .hole 9), (26, .hole 10), (27, .hole 11), (28, .hole 12), (33, .hole 13)]
theorem tree24884 : Closed state24884 := by
  apply closeTree state24884 [state24837, state24842, state24848, state24852, state24858, state24862, state24866, state24869, state24872, state24875, state24877, state24880, state24881, state24883] cert24884
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree24837
    · exact tree24842
    · exact tree24848
    · exact tree24852
    · exact tree24858
    · exact tree24862
    · exact tree24866
    · exact tree24869
    · exact tree24872
    · exact tree24875
    · exact tree24877
    · exact tree24880
    · exact tree24881
    · exact tree24883
  · decide
def state24920 := stateFrom [31, 10, 7, 8, 4, 2, 0] 15300821070 1839214000
def cert24920 : SearchTree := .node [(25, .node [(29, .node [])]), (29, .node [])]
theorem tree24920 : Closed state24920 := by
  apply closeTree state24920 [] cert24920
  · simp
  · decide
def state24921 := stateFrom [10, 7, 8, 4, 2, 0] 15300821070 1828718000
def cert24921 : SearchTree := .node [(28, .node [(25, .node [(29, .node [])]), (26, .node []), (27, .node []), (29, .node [])]), (31, .hole 0)]
theorem tree24921 : Closed state24921 := by
  apply closeTree state24921 [state24920] cert24921
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree24920
  · decide
def state24930 := stateFrom [7, 8, 4, 2, 0] 15300821070 1811939760
def cert24930 : SearchTree := .node [(10, .hole 0)]
theorem tree24930 : Closed state24930 := by
  apply closeTree state24930 [state24921] cert24930
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree24921
  · decide
def state24994 := stateFrom [25, 10, 8, 4, 2, 0] 4566196292 1199574800
def cert24994 : SearchTree := .node [(13, .node [(11, .node []), (26, .node [])]), (28, .node [(9, .node []), (11, .node [])])]
theorem tree24994 : Closed state24994 := by
  apply closeTree state24994 [] cert24994
  · simp
  · decide
def state25016 := stateFrom [10, 8, 4, 2, 0] 4563402820 1157629200
def cert25016 : SearchTree := .node [(11, .node []), (24, .node []), (25, .hole 0), (26, .node []), (27, .node [])]
theorem tree25016 : Closed state25016 := by
  apply closeTree state25016 [state24994] cert25016
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree24994
  · decide
def state25036 := stateFrom [14, 8, 4, 2, 0] 4580181060 1146114320
def cert25036 : SearchTree := .node []
theorem tree25036 : Closed state25036 := by
  apply closeTree state25036 [] cert25036
  · simp
  · decide
def state25042 := stateFrom [15, 8, 4, 2, 0] 4706011332 1143513360
def cert25042 : SearchTree := .node []
theorem tree25042 : Closed state25042 := by
  apply closeTree state25042 [] cert25042
  · simp
  · decide
def state25049 := stateFrom [17, 8, 4, 2, 0] 4599063108 1141539088
def cert25049 : SearchTree := .node []
theorem tree25049 : Closed state25049 := by
  apply closeTree state25049 [] cert25049
  · simp
  · decide
def state25055 := stateFrom [18, 8, 4, 2, 0] 4581246020 1141178640
def cert25055 : SearchTree := .node []
theorem tree25055 : Closed state25055 := by
  apply closeTree state25055 [] cert25055
  · simp
  · decide
def state25059 := stateFrom [23, 8, 4, 2, 0] 4563959876 1151346960
def cert25059 : SearchTree := .node []
theorem tree25059 : Closed state25059 := by
  apply closeTree state25059 [] cert25059
  · simp
  · decide
def state25064 := stateFrom [24, 8, 4, 2, 0] 4564795460 1161827600
def cert25064 : SearchTree := .node []
theorem tree25064 : Closed state25064 := by
  apply closeTree state25064 [] cert25064
  · simp
  · decide
def state25066 := stateFrom [25, 8, 4, 2, 0] 4565639236 1182796560
def cert25066 : SearchTree := .node []
theorem tree25066 : Closed state25066 := by
  apply closeTree state25066 [] cert25066
  · simp
  · decide
def state25070 := stateFrom [26, 8, 4, 2, 0] 4567928900 1157629200
def cert25070 : SearchTree := .node []
theorem tree25070 : Closed state25070 := by
  apply closeTree state25070 [] cert25070
  · simp
  · decide
def state25071 := stateFrom [27, 8, 4, 2, 0] 4572350532 1308623760
def cert25071 : SearchTree := .node []
theorem tree25071 : Closed state25071 := by
  apply closeTree state25071 [] cert25071
  · simp
  · decide
def state25072 := stateFrom [29, 8, 4, 2, 0] 4599063108 1811939760
def cert25072 : SearchTree := .node []
theorem tree25072 : Closed state25072 := by
  apply closeTree state25072 [] cert25072
  · simp
  · decide
def state25073 := stateFrom [31, 8, 4, 2, 0] 4706011332 3825205560
def cert25073 : SearchTree := .node []
theorem tree25073 : Closed state25073 := by
  apply closeTree state25073 [] cert25073
  · simp
  · decide
def state25074 := stateFrom [33, 8, 4, 2, 0] 5133828708 11878269210
def cert25074 : SearchTree := .node []
theorem tree25074 : Closed state25074 := by
  apply closeTree state25074 [] cert25074
  · simp
  · decide
def state25075 := stateFrom [8, 4, 2, 0] 4563402820 1140850960
def cert25075 : SearchTree := .node [(1, .node []), (7, .hole 0), (9, .node [(10, .node [(28, .node [(27, .node [])]), (29, .node [])])]), (10, .hole 1), (11, .node []), (13, .node []), (14, .hole 2), (15, .hole 3), (17, .hole 4), (18, .hole 5), (23, .hole 6), (24, .hole 7), (25, .hole 8), (26, .hole 9), (27, .hole 10), (29, .hole 11), (31, .hole 12), (33, .hole 13)]
theorem tree25075 : Closed state25075 := by
  apply closeTree state25075 [state24930, state25016, state25036, state25042, state25049, state25055, state25059, state25064, state25066, state25070, state25071, state25072, state25073, state25074] cert25075
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree24930
    · exact tree25016
    · exact tree25036
    · exact tree25042
    · exact tree25049
    · exact tree25055
    · exact tree25059
    · exact tree25064
    · exact tree25066
    · exact tree25070
    · exact tree25071
    · exact tree25072
    · exact tree25073
    · exact tree25074
  · decide
end E34C.Sorted34
