import Sorted16x2Compact30Bundle

namespace E34C.Sorted16x2
set_option maxRecDepth 10000
def state20061 := stateFrom [2, 9, 0] 167772800 1073741828
def cert20061 : SearchTree := .node [(3, .node [(8, .node []), (10, .node []), (11, .node []), (18, .node []), (19, .node []), (28, .node []), (29, .node [])]), (4, .hole 0), (5, .hole 1), (6, .hole 2), (8, .hole 3), (10, .hole 4), (12, .hole 5), (13, .hole 6), (14, .hole 7), (15, .hole 8), (16, .hole 9), (17, .hole 10), (18, .hole 11), (19, .hole 12), (20, .hole 13), (21, .hole 14), (22, .hole 15), (23, .hole 16), (24, .hole 17), (26, .hole 18), (28, .hole 19), (30, .hole 20), (31, .hole 21)]
theorem tree20061 : Closed state20061 := by
  apply closeTree state20061 [state19350, state19364, state19408, state19454, state19484, state19512, state19538, state19604, state19646, state19700, state19727, state19766, state19813, state19836, state19855, state19877, state19907, state19944, state19972, state19991, state20021, state20060] cert20061
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree19350
    · exact tree19364
    · exact tree19408
    · exact tree19454
    · exact tree19484
    · exact tree19512
    · exact tree19538
    · exact tree19604
    · exact tree19646
    · exact tree19700
    · exact tree19727
    · exact tree19766
    · exact tree19813
    · exact tree19836
    · exact tree19855
    · exact tree19877
    · exact tree19907
    · exact tree19944
    · exact tree19972
    · exact tree19991
    · exact tree20021
    · exact tree20060
  · decide
def state20140 := stateFrom [8, 4, 9, 0] 570425890 285212944
def cert20140 : SearchTree := .node [(6, .node []), (10, .node []), (13, .node []), (17, .node [(24, .node [])]), (24, .node [])]
theorem tree20140 : Closed state20140 := by
  apply closeTree state20140 [] cert20140
  · simp
  · decide
def state20168 := stateFrom [10, 4, 9, 0] 2717909544 339739728
def cert20168 : SearchTree := .node [(7, .node []), (11, .node []), (13, .node [])]
theorem tree20168 : Closed state20168 := by
  apply closeTree state20168 [] cert20168
  · simp
  · decide
def state20187 := stateFrom [12, 4, 9, 0] 570425888 286265616
def cert20187 : SearchTree := .node [(1, .node [(17, .node [])]), (13, .node []), (17, .node []), (21, .node [])]
theorem tree20187 : Closed state20187 := by
  apply closeTree state20187 [] cert20187
  · simp
  · decide
def state20204 := stateFrom [14, 4, 9, 0] 704643744 272909328
def cert20204 : SearchTree := .node [(11, .node []), (21, .node []), (31, .node [])]
theorem tree20204 : Closed state20204 := by
  apply closeTree state20204 [] cert20204
  · simp
  · decide
def state20235 := stateFrom [16, 4, 9, 0] 570425888 269553680
def cert20235 : SearchTree := .node [(1, .node []), (10, .node []), (13, .node [(21, .node [])]), (17, .node []), (21, .node [])]
theorem tree20235 : Closed state20235 := by
  apply closeTree state20235 [] cert20235
  · simp
  · decide
def state20247 := stateFrom [20, 4, 9, 0] 572531232 269553680
def cert20247 : SearchTree := .node [(1, .node []), (17, .node [])]
theorem tree20247 : Closed state20247 := by
  apply closeTree state20247 [] cert20247
  · simp
  · decide
def state20300 := stateFrom [21, 4, 9, 0] 571478560 270671888
def cert20300 : SearchTree := .node [(1, .node [(24, .node [(5, .node []), (20, .node []), (25, .node [])])]), (13, .node []), (24, .node []), (28, .node [])]
theorem tree20300 : Closed state20300 := by
  apply closeTree state20300 [] cert20300
  · simp
  · decide
def state20313 := stateFrom [24, 4, 9, 0] 570556960 286265616
def cert20313 : SearchTree := .node [(1, .node []), (14, .node []), (21, .node [])]
theorem tree20313 : Closed state20313 := by
  apply closeTree state20313 [] cert20313
  · simp
  · decide
def state20329 := stateFrom [28, 4, 9, 0] 572531232 285212944
def cert20329 : SearchTree := .node [(1, .node [(17, .node [])]), (17, .node [])]
theorem tree20329 : Closed state20329 := by
  apply closeTree state20329 [] cert20329
  · simp
  · decide
def state20330 := stateFrom [4, 9, 0] 570425888 268435472
def cert20330 : SearchTree := .node [(6, .node [(7, .node []), (11, .node []), (13, .node []), (15, .node [])]), (8, .hole 0), (10, .hole 1), (12, .hole 2), (14, .hole 3), (16, .hole 4), (17, .node [(20, .node [])]), (20, .hole 5), (21, .hole 6), (24, .hole 7), (28, .hole 8)]
theorem tree20330 : Closed state20330 := by
  apply closeTree state20330 [state20140, state20168, state20187, state20204, state20235, state20247, state20300, state20313, state20329] cert20330
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree20140
    · exact tree20168
    · exact tree20187
    · exact tree20204
    · exact tree20235
    · exact tree20247
    · exact tree20300
    · exact tree20313
    · exact tree20329
  · decide
def state20397 := stateFrom [10, 5, 9, 0] 2449474072 675284128
def cert20397 : SearchTree := .node [(11, .node []), (12, .node []), (19, .node []), (24, .node [])]
theorem tree20397 : Closed state20397 := by
  apply closeTree state20397 [] cert20397
  · simp
  · decide
def state20424 := stateFrom [13, 5, 9, 0] 301990416 555753760
def cert20424 : SearchTree := .node [(1, .node [(17, .node [])]), (12, .node []), (17, .node []), (20, .node [])]
theorem tree20424 : Closed state20424 := by
  apply closeTree state20424 [] cert20424
  · simp
  · decide
def state20451 := stateFrom [14, 5, 9, 0] 436208272 545540128
def cert20451 : SearchTree := .node [(10, .node []), (12, .node []), (21, .node []), (30, .node [])]
theorem tree20451 : Closed state20451 := by
  apply closeTree state20451 [] cert20451
  · simp
  · decide
def state20490 := stateFrom [20, 16, 5, 9, 0] 302121488 540094496
def cert20490 : SearchTree := .node []
theorem tree20490 : Closed state20490 := by
  apply closeTree state20490 [] cert20490
  · simp
  · decide
def state20491 := stateFrom [16, 5, 9, 0] 301990416 539041824
def cert20491 : SearchTree := .node [(1, .node []), (2, .node []), (12, .node [(14, .node [(2, .node [])]), (20, .node [])]), (14, .node []), (17, .node []), (20, .hole 0)]
theorem tree20491 : Closed state20491 := by
  apply closeTree state20491 [state20490] cert20491
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree20490
  · decide
def state20496 := stateFrom [17, 5, 9, 0] 318767888 538054688
def cert20496 : SearchTree := .node [(21, .node [])]
theorem tree20496 : Closed state20496 := by
  apply closeTree state20496 [] cert20496
  · simp
  · decide
def state20550 := stateFrom [20, 5, 9, 0] 304095760 538054688
def cert20550 : SearchTree := .node [(1, .node [(24, .node [(4, .node []), (21, .node []), (25, .node [])])]), (12, .node []), (24, .node []), (29, .node [])]
theorem tree20550 : Closed state20550 := by
  apply closeTree state20550 [] cert20550
  · simp
  · decide
def state20557 := stateFrom [21, 5, 9, 0] 303043088 539041824
def cert20557 : SearchTree := .node [(1, .node []), (17, .node [])]
theorem tree20557 : Closed state20557 := by
  apply closeTree state20557 [] cert20557
  · simp
  · decide
def state20566 := stateFrom [24, 5, 9, 0] 302121488 555753760
def cert20566 : SearchTree := .node [(1, .node []), (20, .node [])]
theorem tree20566 : Closed state20566 := by
  apply closeTree state20566 [] cert20566
  · simp
  · decide
def state20590 := stateFrom [29, 5, 9, 0] 303043088 553648416
def cert20590 : SearchTree := .node [(1, .node [(17, .node [])]), (17, .node [])]
theorem tree20590 : Closed state20590 := by
  apply closeTree state20590 [] cert20590
  · simp
  · decide
def state20591 := stateFrom [5, 9, 0] 301990416 536870944
def cert20591 : SearchTree := .node [(8, .node [(2, .node []), (10, .node [(12, .node [])]), (12, .node []), (17, .node [(24, .node [])]), (24, .node [])]), (10, .hole 0), (13, .hole 1), (14, .hole 2), (16, .hole 3), (17, .hole 4), (20, .hole 5), (21, .hole 6), (24, .hole 7), (29, .hole 8)]
theorem tree20591 : Closed state20591 := by
  apply closeTree state20591 [state20397, state20424, state20451, state20491, state20496, state20550, state20557, state20566, state20590] cert20591
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree20397
    · exact tree20424
    · exact tree20451
    · exact tree20491
    · exact tree20496
    · exact tree20550
    · exact tree20557
    · exact tree20566
    · exact tree20590
  · decide
end E34C.Sorted16x2

namespace E34C.Sorted16x2
set_option maxRecDepth 10000
def state20661 := stateFrom [16, 8, 9, 0] 33554946 16843008
def cert20661 : SearchTree := .node [(2, .node []), (6, .node []), (12, .node [(29, .node [])]), (13, .node [(28, .node [])]), (17, .node [])]
theorem tree20661 : Closed state20661 := by
  apply closeTree state20661 [] cert20661
  · simp
  · decide
def state20675 := stateFrom [24, 8, 9, 0] 33686018 16843008
def cert20675 : SearchTree := .node [(2, .node []), (6, .node [])]
theorem tree20675 : Closed state20675 := by
  apply closeTree state20675 [] cert20675
  · simp
  · decide
def state20676 := stateFrom [8, 9, 0] 33554946 16777472
def cert20676 : SearchTree := .node [(12, .node [(10, .node []), (13, .node []), (17, .node [])]), (13, .node [(12, .node []), (17, .node [])]), (16, .hole 0), (24, .hole 1)]
theorem tree20676 : Closed state20676 := by
  apply closeTree state20676 [state20661, state20675] cert20676
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree20661
    · exact tree20675
  · decide
def state20678 := stateFrom [9, 0] 33554944 0
def cert20678 : SearchTree := .node [(1, .hole 0), (2, .hole 1), (4, .hole 2), (5, .hole 3), (8, .hole 4), (16, .node [])]
theorem tree20678 : Closed state20678 := by
  apply closeTree state20678 [state19261, state20061, state20330, state20591, state20676] cert20678
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree19261
    · exact tree20061
    · exact tree20330
    · exact tree20591
    · exact tree20676
  · decide
def state20736 := stateFrom [20, 2, 1, 16, 0] 2580480 3490713630
def cert20736 : SearchTree := .node []
theorem tree20736 : Closed state20736 := by
  apply closeTree state20736 [] cert20736
  · simp
  · decide
def state20741 := stateFrom [21, 2, 1, 16, 0] 2084864 3760201774
def cert20741 : SearchTree := .node []
theorem tree20741 : Closed state20741 := by
  apply closeTree state20741 [] cert20741
  · simp
  · decide
def state20744 := stateFrom [24, 2, 1, 16, 0] 38225408 3238002958
def cert20744 : SearchTree := .node []
theorem tree20744 : Closed state20744 := by
  apply closeTree state20744 [] cert20744
  · simp
  · decide
def state20747 := stateFrom [25, 2, 1, 16, 0] 25643264 3254780430
def cert20747 : SearchTree := .node []
theorem tree20747 : Closed state20747 := by
  apply closeTree state20747 [] cert20747
  · simp
  · decide
def state20752 := stateFrom [2, 1, 16, 0] 475136 3221225486
def cert20752 : SearchTree := .node [(8, .node []), (9, .node []), (15, .node [(19, .node [(14, .node [(10, .node []), (27, .node [])])])]), (19, .node []), (20, .hole 0), (21, .hole 1), (24, .hole 2), (25, .hole 3)]
theorem tree20752 : Closed state20752 := by
  apply closeTree state20752 [state20736, state20741, state20744, state20747] cert20752
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree20736
    · exact tree20741
    · exact tree20744
    · exact tree20747
  · decide
def state20818 := stateFrom [25, 5, 1, 16, 0] 20132096 838861362
def cert20818 : SearchTree := .node []
theorem tree20818 : Closed state20818 := by
  apply closeTree state20818 [] cert20818
  · simp
  · decide
def state20819 := stateFrom [5, 1, 16, 0] 2301952 805306418
def cert20819 : SearchTree := .node [(2, .node [(18, .node [])]), (10, .node [(26, .node [])]), (12, .node [(20, .node [])]), (20, .node []), (24, .node []), (25, .hole 0)]
theorem tree20819 : Closed state20819 := by
  apply closeTree state20819 [state20818] cert20819
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree20818
  · decide
def state20820 := stateFrom [1, 16, 0] 196608 2
def cert20820 : SearchTree := .node [(2, .hole 0), (4, .node [(13, .node [(21, .node [])]), (21, .node []), (24, .node []), (25, .node [])]), (5, .hole 1)]
theorem tree20820 : Closed state20820 := by
  apply closeTree state20820 [state20752, state20819] cert20820
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree20752
    · exact tree20819
  · decide
def state20854 := stateFrom [14, 20, 17, 3, 2, 16, 0] 537772064 3560058974
def cert20854 : SearchTree := .node [(11, .node []), (28, .node [])]
theorem tree20854 : Closed state20854 := by
  apply closeTree state20854 [] cert20854
  · simp
  · decide
def state20859 := stateFrom [15, 20, 17, 3, 2, 16, 0] 537772064 3627167902
def cert20859 : SearchTree := .node [(10, .node []), (28, .node [])]
theorem tree20859 : Closed state20859 := by
  apply closeTree state20859 [] cert20859
  · simp
  · decide
def state20867 := stateFrom [29, 20, 17, 3, 2, 16, 0] 537772064 3727831774
def cert20867 : SearchTree := .node [(10, .node [(11, .node [(28, .node [])])]), (11, .node []), (24, .node [])]
theorem tree20867 : Closed state20867 := by
  apply closeTree state20867 [] cert20867
  · simp
  · decide
def state20868 := stateFrom [20, 17, 3, 2, 16, 0] 537772064 3490844702
def cert20868 : SearchTree := .node [(5, .node [(8, .node []), (22, .node [(23, .node [(9, .node [])])]), (23, .node [])]), (14, .hole 0), (15, .hole 1), (29, .hole 2)]
theorem tree20868 : Closed state20868 := by
  apply closeTree state20868 [state20854, state20859, state20867] cert20868
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree20854
    · exact tree20859
    · exact tree20867
  · decide
def state20884 := stateFrom [14, 21, 17, 3, 2, 16, 0] 269336592 3895603374
def cert20884 : SearchTree := .node [(10, .node []), (29, .node [])]
theorem tree20884 : Closed state20884 := by
  apply closeTree state20884 [] cert20884
  · simp
  · decide
def state20889 := stateFrom [15, 21, 17, 3, 2, 16, 0] 269336592 3828494446
def cert20889 : SearchTree := .node [(11, .node []), (29, .node [])]
theorem tree20889 : Closed state20889 := by
  apply closeTree state20889 [] cert20889
  · simp
  · decide
def state20899 := stateFrom [28, 21, 17, 3, 2, 16, 0] 269336592 3996267246
def cert20899 : SearchTree := .node [(10, .node [(11, .node [(29, .node [])])]), (11, .node []), (24, .node [])]
theorem tree20899 : Closed state20899 := by
  apply closeTree state20899 [] cert20899
  · simp
  · decide
def state20900 := stateFrom [21, 17, 3, 2, 16, 0] 269336592 3760332846
def cert20900 : SearchTree := .node [(4, .node [(8, .node []), (22, .node [(23, .node [(9, .node [])])]), (23, .node [])]), (14, .hole 0), (15, .hole 1), (28, .hole 2)]
theorem tree20900 : Closed state20900 := by
  apply closeTree state20900 [state20884, state20889, state20899] cert20900
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree20884
    · exact tree20889
    · exact tree20899
  · decide
def state20909 := stateFrom [17, 3, 2, 16, 0] 901120 3221356558
def cert20909 : SearchTree := .node [(20, .hole 0), (21, .hole 1)]
theorem tree20909 : Closed state20909 := by
  apply closeTree state20909 [state20868, state20900] cert20909
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree20868
    · exact tree20900
  · decide
def state20928 := stateFrom [3, 2, 16, 0] 901120 3221225486
def cert20928 : SearchTree := .node [(10, .node []), (11, .node []), (17, .hole 0), (20, .node []), (21, .node []), (26, .node []), (27, .node [])]
theorem tree20928 : Closed state20928 := by
  apply closeTree state20928 [state20909] cert20928
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree20909
  · decide
def state20988 := stateFrom [5, 2, 16, 0] 2449408 3758096428
def cert20988 : SearchTree := .node [(15, .node []), (17, .node []), (19, .node []), (20, .node []), (23, .node []), (24, .node [])]
theorem tree20988 : Closed state20988 := by
  apply closeTree state20988 [] cert20988
  · simp
  · decide
def state21005 := stateFrom [6, 2, 16, 0] 4539392 1409286228
def cert21005 : SearchTree := .node [(5, .node []), (20, .node []), (24, .node [])]
theorem tree21005 : Closed state21005 := by
  apply closeTree state21005 [] cert21005
  · simp
  · decide
def state21041 := stateFrom [7, 2, 16, 0] 8734720 1744830628
def cert21041 : SearchTree := .node [(3, .node []), (13, .node []), (20, .node []), (21, .node []), (22, .node []), (25, .node []), (28, .node [])]
theorem tree21041 : Closed state21041 := by
  apply closeTree state21041 [] cert21041
  · simp
  · decide
def state21069 := stateFrom [11, 2, 16, 0] 134561920 1115687428
def cert21069 : SearchTree := .node [(29, .node [])]
theorem tree21069 : Closed state21069 := by
  apply closeTree state21069 [] cert21069
  · simp
  · decide
def state21080 := stateFrom [12, 2, 16, 0] 268779536 1078989828
def cert21080 : SearchTree := .node [(8, .node []), (26, .node [])]
theorem tree21080 : Closed state21080 := by
  apply closeTree state21080 [] cert21080
  · simp
  · decide
def state21108 := stateFrom [13, 2, 16, 0] 537215008 1084237828
def cert21108 : SearchTree := .node [(7, .node []), (8, .node []), (20, .node []), (27, .node []), (31, .node [])]
theorem tree21108 : Closed state21108 := by
  apply closeTree state21108 [] cert21108
  · simp
  · decide
end E34C.Sorted16x2
