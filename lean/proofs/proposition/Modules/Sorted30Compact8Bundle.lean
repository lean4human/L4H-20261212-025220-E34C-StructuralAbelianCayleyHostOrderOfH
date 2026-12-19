import Sorted30Compact6Bundle

namespace E34C.Sorted30
set_option maxRecDepth 10000
def state5651 := stateFrom [24, 16, 1, 0] 545292418 21053760
def cert5651 : SearchTree := .node [(9, .node []), (17, .node []), (25, .node [])]
theorem tree5651 : Closed state5651 := by
  apply closeTree state5651 [] cert5651
  · simp
  · decide
def state5680 := stateFrom [25, 16, 1, 0] 553680962 35734048
def cert5680 : SearchTree := .node [(10, .node [(17, .node [])]), (17, .node []), (19, .node []), (22, .node []), (26, .node [])]
theorem tree5680 : Closed state5680 := by
  apply closeTree state5680 [] cert5680
  · simp
  · decide
def state5702 := stateFrom [26, 16, 1, 0] 570458146 68240400
def cert5702 : SearchTree := .node [(11, .node []), (17, .node []), (21, .node []), (27, .node [])]
theorem tree5702 : Closed state5702 := by
  apply closeTree state5702 [] cert5702
  · simp
  · decide
def state5727 := stateFrom [27, 16, 1, 0] 604012562 134825992
def cert5727 : SearchTree := .node [(12, .node []), (17, .node []), (20, .node []), (28, .node [])]
theorem tree5727 : Closed state5727 := by
  apply closeTree state5727 [] cert5727
  · simp
  · decide
def state5755 := stateFrom [28, 16, 1, 0] 671121418 268783620
def cert5755 : SearchTree := .node [(7, .node []), (13, .node []), (17, .node []), (19, .node []), (22, .node []), (25, .node [])]
theorem tree5755 : Closed state5755 := by
  apply closeTree state5755 [] cert5755
  · simp
  · decide
def state5756 := stateFrom [16, 1, 0] 536903682 81920
def cert5756 : SearchTree := .node [(18, .node [(3, .node []), (5, .node []), (19, .node [])]), (19, .hole 0), (20, .hole 1), (21, .node [(6, .node []), (17, .node []), (22, .node [])]), (22, .hole 2), (23, .hole 3), (24, .hole 4), (25, .hole 5), (26, .hole 6), (27, .hole 7), (28, .hole 8)]
theorem tree5756 : Closed state5756 := by
  apply closeTree state5756 [state5512, state5545, state5595, state5622, state5651, state5680, state5702, state5727, state5755] cert5756
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree5512
    · exact tree5545
    · exact tree5595
    · exact tree5622
    · exact tree5651
    · exact tree5680
    · exact tree5702
    · exact tree5727
    · exact tree5755
  · decide
def state5817 := stateFrom [22, 17, 1, 0] 539050498 37888288
def cert5817 : SearchTree := .node [(8, .node [])]
theorem tree5817 : Closed state5817 := by
  apply closeTree state5817 [] cert5817
  · simp
  · decide
def state5829 := stateFrom [23, 17, 1, 0] 541147394 25305280
def cert5829 : SearchTree := .node []
theorem tree5829 : Closed state5829 := by
  apply closeTree state5829 [] cert5829
  · simp
  · decide
def state5841 := stateFrom [25, 17, 1, 0] 553730114 37888288
def cert5841 : SearchTree := .node [(10, .node [])]
theorem tree5841 : Closed state5841 := by
  apply closeTree state5841 [] cert5841
  · simp
  · decide
def state5852 := stateFrom [26, 17, 1, 0] 570507298 69345808
def cert5852 : SearchTree := .node []
theorem tree5852 : Closed state5852 := by
  apply closeTree state5852 [] cert5852
  · simp
  · decide
def state5870 := stateFrom [27, 17, 1, 0] 604061714 135406600
def cert5870 : SearchTree := .node [(13, .node [])]
theorem tree5870 : Closed state5870 := by
  apply closeTree state5870 [] cert5870
  · simp
  · decide
def state5883 := stateFrom [28, 17, 1, 0] 671170570 269101060
def cert5883 : SearchTree := .node []
theorem tree5883 : Closed state5883 := by
  apply closeTree state5883 [] cert5883
  · simp
  · decide
def state5884 := stateFrom [17, 1, 0] 536952834 139264
def cert5884 : SearchTree := .node [(19, .node [(3, .node []), (5, .node [])]), (20, .node [(18, .node [])]), (21, .node [(7, .node []), (19, .node [])]), (22, .hole 0), (23, .hole 1), (25, .hole 2), (26, .hole 3), (27, .hole 4), (28, .hole 5)]
theorem tree5884 : Closed state5884 := by
  apply closeTree state5884 [state5817, state5829, state5841, state5852, state5870, state5883] cert5884
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree5817
    · exact tree5829
    · exact tree5841
    · exact tree5852
    · exact tree5870
    · exact tree5883
  · decide
def state5942 := stateFrom [22, 18, 1, 0] 539107842 71569680
def cert5942 : SearchTree := .node [(5, .node []), (23, .node []), (27, .node [])]
theorem tree5942 : Closed state5942 := by
  apply closeTree state5942 [] cert5942
  · simp
  · decide
def state5980 := stateFrom [24, 18, 1, 0] 545398914 17043520
def cert5980 : SearchTree := .node [(11, .node []), (19, .node []), (25, .node [])]
theorem tree5980 : Closed state5980 := by
  apply closeTree state5980 [] cert5980
  · simp
  · decide
def state6002 := stateFrom [25, 18, 1, 0] 553787458 42209440
def cert6002 : SearchTree := .node [(12, .node []), (19, .node [])]
theorem tree6002 : Closed state6002 := by
  apply closeTree state6002 [] cert6002
  · simp
  · decide
def state6014 := stateFrom [26, 18, 1, 0] 570564642 71569680
def cert6014 : SearchTree := .node [(27, .node [])]
theorem tree6014 : Closed state6014 := by
  apply closeTree state6014 [] cert6014
  · simp
  · decide
def state6043 := stateFrom [27, 18, 1, 0] 604119058 136581640
def cert6043 : SearchTree := .node [(10, .node []), (22, .node [(23, .node [(4, .node [])])]), (23, .node [])]
theorem tree6043 : Closed state6043 := by
  apply closeTree state6043 [] cert6043
  · simp
  · decide
def state6057 := stateFrom [28, 18, 1, 0] 671227914 269751300
def cert6057 : SearchTree := .node [(15, .node [])]
theorem tree6057 : Closed state6057 := by
  apply closeTree state6057 [] cert6057
  · simp
  · decide
def state6058 := stateFrom [18, 1, 0] 537010178 266240
def cert6058 : SearchTree := .node [(20, .node [(3, .node []), (4, .node []), (7, .node [])]), (21, .node [(8, .node [])]), (22, .hole 0), (23, .node [(10, .node [])]), (24, .hole 1), (25, .hole 2), (26, .hole 3), (27, .hole 4), (28, .hole 5)]
theorem tree6058 : Closed state6058 := by
  apply closeTree state6058 [state5942, state5980, state6002, state6014, state6043, state6057] cert6058
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree5942
    · exact tree5980
    · exact tree6002
    · exact tree6014
    · exact tree6043
    · exact tree6057
  · decide
def state6114 := stateFrom [23, 19, 1, 0] 541331714 76023952
def cert6114 : SearchTree := .node [(11, .node [])]
theorem tree6114 : Closed state6114 := by
  apply closeTree state6114 [] cert6114
  · simp
  · decide
def state6136 := stateFrom [24, 19, 1, 0] 545525890 50858080
def cert6136 : SearchTree := .node [(6, .node [])]
theorem tree6136 : Closed state6136 := by
  apply closeTree state6136 [] cert6136
  · simp
  · decide
def state6159 := stateFrom [26, 19, 1, 0] 570691618 76023952
def cert6159 : SearchTree := .node [(14, .node [(20, .node [(12, .node [])])]), (20, .node [])]
theorem tree6159 : Closed state6159 := by
  apply closeTree state6159 [] cert6159
  · simp
  · decide
def state6175 := stateFrom [27, 19, 1, 0] 604246034 138938632
def cert6175 : SearchTree := .node [(15, .node []), (23, .node [])]
theorem tree6175 : Closed state6175 := by
  apply closeTree state6175 [] cert6175
  · simp
  · decide
def state6189 := stateFrom [28, 19, 1, 0] 671354890 271059460
def cert6189 : SearchTree := .node [(16, .node []), (22, .node [])]
theorem tree6189 : Closed state6189 := by
  apply closeTree state6189 [] cert6189
  · simp
  · decide
def state6190 := stateFrom [19, 1, 0] 537137154 526336
def cert6190 : SearchTree := .node [(21, .node [(9, .node [])]), (22, .node [(4, .node []), (7, .node []), (20, .node []), (28, .node [])]), (23, .hole 0), (24, .hole 1), (26, .hole 2), (27, .hole 3), (28, .hole 4)]
theorem tree6190 : Closed state6190 := by
  apply closeTree state6190 [state6114, state6136, state6159, state6175, state6189] cert6190
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree6114
    · exact tree6136
    · exact tree6159
    · exact tree6175
    · exact tree6189
  · decide
def state6257 := stateFrom [25, 20, 1, 0] 554174530 34604064
def cert6257 : SearchTree := .node [(8, .node []), (14, .node [(26, .node [(18, .node [])])]), (26, .node [])]
theorem tree6257 : Closed state6257 := by
  apply closeTree state6257 [] cert6257
  · simp
  · decide
def state6277 := stateFrom [26, 20, 1, 0] 570951714 84935760
def cert6277 : SearchTree := .node [(8, .node []), (15, .node []), (21, .node [])]
theorem tree6277 : Closed state6277 := by
  apply closeTree state6277 [] cert6277
  · simp
  · decide
def state6311 := stateFrom [28, 20, 1, 0] 671614986 273679620
def cert6311 : SearchTree := .node [(9, .node []), (17, .node []), (24, .node [])]
theorem tree6311 : Closed state6311 := by
  apply closeTree state6311 [] cert6311
  · simp
  · decide
end E34C.Sorted30

namespace E34C.Sorted30
set_option maxRecDepth 10000
def state6312 := stateFrom [20, 1, 0] 537397250 1049600
def cert6312 : SearchTree := .node [(22, .node []), (23, .node [(21, .node [])]), (24, .node [(13, .node [])]), (25, .hole 0), (26, .hole 1), (27, .node [(16, .node []), (28, .node [])]), (28, .hole 2)]
theorem tree6312 : Closed state6312 := by
  apply closeTree state6312 [state6257, state6277, state6311] cert6312
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree6257
    · exact tree6277
    · exact tree6311
  · decide
def state6360 := stateFrom [25, 21, 1, 0] 554697794 102761008
def cert6360 : SearchTree := .node [(15, .node []), (27, .node [])]
theorem tree6360 : Closed state6360 := by
  apply closeTree state6360 [] cert6360
  · simp
  · decide
def state6378 := stateFrom [27, 21, 1, 0] 605029394 153092680
def cert6378 : SearchTree := .node [(17, .node []), (22, .node []), (23, .node []), (25, .node [])]
theorem tree6378 : Closed state6378 := by
  apply closeTree state6378 [] cert6378
  · simp
  · decide
def state6392 := stateFrom [28, 21, 1, 0] 672138250 278921860
def cert6392 : SearchTree := .node [(18, .node []), (24, .node []), (25, .node [])]
theorem tree6392 : Closed state6392 := by
  apply closeTree state6392 [] cert6392
  · simp
  · decide
def state6393 := stateFrom [21, 1, 0] 537920514 2097664
def cert6393 : SearchTree := .node [(23, .node [(3, .node []), (13, .node [])]), (24, .node [(14, .node []), (28, .node [])]), (25, .hole 0), (27, .hole 1), (28, .hole 2)]
theorem tree6393 : Closed state6393 := by
  apply closeTree state6393 [state6360, state6378, state6392] cert6393
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree6360
    · exact tree6378
    · exact tree6392
  · decide
def state6447 := stateFrom [27, 22, 1, 0] 606077458 171966760
def cert6447 : SearchTree := .node [(18, .node []), (23, .node [])]
theorem tree6447 : Closed state6447 := by
  apply closeTree state6447 [] cert6447
  · simp
  · decide
def state6469 := stateFrom [28, 22, 1, 0] 673186314 289407300
def cert6469 : SearchTree := .node [(7, .node []), (13, .node []), (19, .node []), (25, .node [])]
theorem tree6469 : Closed state6469 := by
  apply closeTree state6469 [] cert6469
  · simp
  · decide
def state6470 := stateFrom [22, 1, 0] 538968578 4194560
def cert6470 : SearchTree := .node [(24, .node [(15, .node [])]), (25, .node [(16, .node [])]), (26, .node [(17, .node []), (27, .node [])]), (27, .hole 0), (28, .hole 1)]
theorem tree6470 : Closed state6470 := by
  apply closeTree state6470 [state6447, state6469] cert6470
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree6447
    · exact tree6469
  · decide
def state6506 := stateFrom [23, 1, 0] 541065474 8388736
def cert6506 : SearchTree := .node [(25, .node [(17, .node []), (26, .node [])]), (26, .node [(24, .node [])]), (28, .node [(20, .node []), (24, .node [])])]
theorem tree6506 : Closed state6506 := by
  apply closeTree state6506 [] cert6506
  · simp
  · decide
def state6547 := stateFrom [28, 24, 1, 0] 679477386 352321620
def cert6547 : SearchTree := .node [(21, .node []), (25, .node [])]
theorem tree6547 : Closed state6547 := by
  apply closeTree state6547 [] cert6547
  · simp
  · decide
def state6548 := stateFrom [24, 1, 0] 545259650 16777280
def cert6548 : SearchTree := .node [(26, .node [(19, .node [])]), (27, .node [(20, .node []), (25, .node []), (28, .node [])]), (28, .hole 0)]
theorem tree6548 : Closed state6548 := by
  apply closeTree state6548 [state6547] cert6548
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6547
  · decide
def state6588 := stateFrom [28, 1, 0] 671088650 268435460
def cert6588 : SearchTree := .node []
theorem tree6588 : Closed state6588 := by
  apply closeTree state6588 [] cert6588
  · simp
  · decide
def state6589 := stateFrom [1, 0] 536870914 0
def cert6589 : SearchTree := .node [(2, .hole 0), (3, .hole 1), (4, .hole 2), (5, .hole 3), (6, .hole 4), (7, .hole 5), (8, .hole 6), (9, .hole 7), (10, .hole 8), (11, .hole 9), (12, .hole 10), (13, .hole 11), (14, .hole 12), (15, .hole 13), (16, .hole 14), (17, .hole 15), (18, .hole 16), (19, .hole 17), (20, .hole 18), (21, .hole 19), (22, .hole 20), (23, .hole 21), (24, .hole 22), (25, .node [(27, .node [(3, .node []), (21, .node [])])]), (26, .node [(28, .node [(23, .node [])])]), (27, .node []), (28, .hole 23)]
theorem tree6589 : Closed state6589 := by
  apply closeTree state6589 [state1131, state1789, state2229, state2595, state2961, state3307, state3612, state3945, state4241, state4487, state4763, state4999, state5241, state5455, state5756, state5884, state6058, state6190, state6312, state6393, state6470, state6506, state6548, state6588] cert6589
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1131
    · exact tree1789
    · exact tree2229
    · exact tree2595
    · exact tree2961
    · exact tree3307
    · exact tree3612
    · exact tree3945
    · exact tree4241
    · exact tree4487
    · exact tree4763
    · exact tree4999
    · exact tree5241
    · exact tree5455
    · exact tree5756
    · exact tree5884
    · exact tree6058
    · exact tree6190
    · exact tree6312
    · exact tree6393
    · exact tree6470
    · exact tree6506
    · exact tree6548
    · exact tree6588
  · decide
def state6610 := stateFrom [24, 26, 7, 5, 6, 3, 2, 0] 872415254 201211880
def cert6610 : SearchTree := .node [(27, .node [(23, .node [])])]
theorem tree6610 : Closed state6610 := by
  apply closeTree state6610 [] cert6610
  · simp
  · decide
def state6612 := stateFrom [27, 26, 7, 5, 6, 3, 2, 0] 872415254 200806376
def cert6612 : SearchTree := .node []
theorem tree6612 : Closed state6612 := by
  apply closeTree state6612 [] cert6612
  · simp
  · decide
def state6613 := stateFrom [26, 7, 5, 6, 3, 2, 0] 872415254 196611816
def cert6613 : SearchTree := .node [(22, .node [(25, .node [(21, .node [(23, .node [])]), (23, .node [])]), (27, .node [(23, .node [])])]), (24, .hole 0), (25, .node []), (27, .hole 1)]
theorem tree6613 : Closed state6613 := by
  apply closeTree state6613 [state6610, state6612] cert6613
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree6610
    · exact tree6612
  · decide
def state6614 := stateFrom [7, 5, 6, 3, 2, 0] 872415254 192938216
def cert6614 : SearchTree := .node [(26, .hole 0)]
theorem tree6614 : Closed state6614 := by
  apply closeTree state6614 [state6613] cert6614
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6613
  · decide
def state6626 := stateFrom [5, 6, 3, 2, 0] 872415254 184549480
def cert6626 : SearchTree := .node [(7, .hole 0)]
theorem tree6626 : Closed state6626 := by
  apply closeTree state6626 [state6614] cert6626
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6614
  · decide
def state6663 := stateFrom [6, 3, 2, 0] 872415254 150995016
def cert6663 : SearchTree := .node [(5, .hole 0), (7, .node []), (8, .node []), (10, .node [])]
theorem tree6663 : Closed state6663 := by
  apply closeTree state6663 [state6626] cert6663
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6626
  · decide
def state6748 := stateFrom [9, 3, 2, 0] 813695110 153092680
def cert6748 : SearchTree := .node [(5, .node []), (8, .node []), (10, .node [])]
theorem tree6748 : Closed state6748 := by
  apply closeTree state6748 [] cert6748
  · simp
  · decide
def state6764 := stateFrom [10, 3, 2, 0] 809500934 143656072
def cert6764 : SearchTree := .node [(11, .node []), (25, .node [])]
theorem tree6764 : Closed state6764 := by
  apply closeTree state6764 [] cert6764
  · simp
  · decide
def state6787 := stateFrom [11, 3, 2, 0] 807404038 138938632
def cert6787 : SearchTree := .node [(12, .node []), (13, .node [])]
theorem tree6787 : Closed state6787 := by
  apply closeTree state6787 [] cert6787
  · simp
  · decide
def state6819 := stateFrom [12, 3, 2, 0] 806355974 136581640
def cert6819 : SearchTree := .node [(11, .node []), (13, .node []), (14, .node []), (23, .node [])]
theorem tree6819 : Closed state6819 := by
  apply closeTree state6819 [] cert6819
  · simp
  · decide
def state6851 := stateFrom [13, 3, 2, 0] 805832710 135406600
def cert6851 : SearchTree := .node [(12, .node [(14, .node [])]), (14, .node []), (22, .node [(24, .node [])]), (24, .node [])]
theorem tree6851 : Closed state6851 := by
  apply closeTree state6851 [] cert6851
  · simp
  · decide
def state6866 := stateFrom [14, 3, 2, 0] 805572614 134825992
def cert6866 : SearchTree := .node [(15, .node []), (16, .node [])]
theorem tree6866 : Closed state6866 := by
  apply closeTree state6866 [] cert6866
  · simp
  · decide
def state6889 := stateFrom [15, 3, 2, 0] 805445638 134516744
def cert6889 : SearchTree := .node [(14, .node []), (16, .node [])]
theorem tree6889 : Closed state6889 := by
  apply closeTree state6889 [] cert6889
  · simp
  · decide
def state6919 := stateFrom [17, 3, 2, 0] 805339142 134438920
def cert6919 : SearchTree := .node [(5, .node []), (18, .node [])]
theorem tree6919 : Closed state6919 := by
  apply closeTree state6919 [] cert6919
  · simp
  · decide
end E34C.Sorted30
