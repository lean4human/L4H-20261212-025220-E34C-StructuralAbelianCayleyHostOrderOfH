import Sorted33Compact38Bundle

namespace E34C.Sorted33
set_option maxRecDepth 10000
def state24711 := stateFrom [4, 2, 11, 0] 88083072 2684354580
def cert24711 : SearchTree := .node [(3, .node []), (13, .node [(28, .node [(7, .node [(25, .node [])])])]), (15, .hole 0), (16, .node []), (17, .node [(28, .node [])]), (28, .hole 1), (30, .hole 2)]
theorem tree24711 : Closed state24711 := by
  apply closeTree state24711 [state24687, state24707, state24709] cert24711
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree24687
    · exact tree24707
    · exact tree24709
  · decide
def state24742 := stateFrom [5, 2, 11, 0] 155191872 3489660972
def cert24742 : SearchTree := .node [(14, .node [(26, .node [(12, .node []), (21, .node [])])]), (16, .node []), (26, .node []), (29, .node [])]
theorem tree24742 : Closed state24742 := by
  apply closeTree state24742 [] cert24742
  · simp
  · decide
def state24781 := stateFrom [30, 6, 2, 11, 0] 289409568 3892854876
def cert24781 : SearchTree := .node []
theorem tree24781 : Closed state24781 := by
  apply closeTree state24781 [] cert24781
  · simp
  · decide
def state24783 := stateFrom [6, 2, 11, 0] 289409568 2818572372
def cert24783 : SearchTree := .node [(13, .node []), (15, .node [(26, .node [(9, .node [(18, .node []), (29, .node [])])])]), (17, .node []), (26, .node []), (30, .hole 0)]
theorem tree24783 : Closed state24783 := by
  apply closeTree state24783 [state24781] cert24783
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree24781
  · decide
def state24811 := stateFrom [7, 2, 11, 0] 557845008 2483028132
def cert24811 : SearchTree := .node [(13, .node []), (18, .node []), (26, .node []), (31, .node [])]
theorem tree24811 : Closed state24811 := by
  apply closeTree state24811 [] cert24811
  · simp
  · decide
def state24853 := stateFrom [8, 2, 11, 0] 1094715912 2315256132
def cert24853 : SearchTree := .node [(5, .node []), (13, .node []), (17, .node [(32, .node [(15, .node [(4, .node [])])])]), (19, .node []), (32, .node [])]
theorem tree24853 : Closed state24853 := by
  apply closeTree state24853 [] cert24853
  · simp
  · decide
def state24882 := stateFrom [10, 2, 11, 0] 4315941378 2189427972
def cert24882 : SearchTree := .node [(13, .node []), (19, .node []), (21, .node []), (26, .node [])]
theorem tree24882 : Closed state24882 := by
  apply closeTree state24882 [] cert24882
  · simp
  · decide
def state24918 := stateFrom [12, 2, 11, 0] 4315941378 2157974532
def cert24918 : SearchTree := .node [(3, .node []), (13, .node []), (21, .node [])]
theorem tree24918 : Closed state24918 := by
  apply closeTree state24918 [] cert24918
  · simp
  · decide
def state24953 := stateFrom [14, 2, 11, 0] 1094715912 2150125572
def cert24953 : SearchTree := .node [(5, .node []), (13, .node []), (17, .node [(32, .node [(15, .node []), (18, .node [])])]), (32, .node [])]
theorem tree24953 : Closed state24953 := by
  apply closeTree state24953 [] cert24953
  · simp
  · decide
def state24979 := stateFrom [15, 2, 11, 0] 557845008 2148835332
def cert24979 : SearchTree := .node [(6, .node []), (26, .node []), (31, .node [])]
theorem tree24979 : Closed state24979 := by
  apply closeTree state24979 [] cert24979
  · simp
  · decide
def state25002 := stateFrom [16, 2, 11, 0] 289409568 2148220932
def cert25002 : SearchTree := .node [(7, .node []), (25, .node []), (27, .node [])]
theorem tree25002 : Closed state25002 := by
  apply closeTree state25002 [] cert25002
  · simp
  · decide
def state25040 := stateFrom [17, 2, 11, 0] 155191872 2147975172
def cert25040 : SearchTree := .node [(8, .node [(29, .node [(12, .node [(1, .node [])])])]), (13, .node []), (26, .node []), (28, .node []), (29, .node [])]
theorem tree25040 : Closed state25040 := by
  apply closeTree state25040 [] cert25040
  · simp
  · decide
def state25072 := stateFrom [18, 2, 11, 0] 88083072 2147975172
def cert25072 : SearchTree := .node [(10, .node []), (13, .node []), (27, .node []), (29, .node [])]
theorem tree25072 : Closed state25072 := by
  apply closeTree state25072 [] cert25072
  · simp
  · decide
def state25101 := stateFrom [19, 2, 11, 0] 54528768 2148220932
def cert25101 : SearchTree := .node [(10, .node []), (13, .node []), (27, .node []), (28, .node []), (30, .node [])]
theorem tree25101 : Closed state25101 := by
  apply closeTree state25101 [] cert25101
  · simp
  · decide
def state25135 := stateFrom [29, 8, 20, 2, 11, 0] 157293120 3793002780
def cert25135 : SearchTree := .node [(6, .node []), (12, .node []), (21, .node [])]
theorem tree25135 : Closed state25135 := by
  apply closeTree state25135 [] cert25135
  · simp
  · decide
def state25138 := stateFrom [8, 20, 2, 11, 0] 157293120 3256131852
def cert25138 : SearchTree := .node [(14, .node [(12, .node [(18, .node [])]), (21, .node [(15, .node [])])]), (29, .hole 0)]
theorem tree25138 : Closed state25138 := by
  apply closeTree state25138 [state25135] cert25138
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree25135
  · decide
def state25174 := stateFrom [16, 20, 2, 11, 0] 558385680 2417467428
def cert25174 : SearchTree := .node []
theorem tree25174 : Closed state25174 := by
  apply closeTree state25174 [] cert25174
  · simp
  · decide
def state25179 := stateFrom [21, 20, 2, 11, 0] 4316482050 2159326212
def cert25179 : SearchTree := .node []
theorem tree25179 : Closed state25179 := by
  apply closeTree state25179 [] cert25179
  · simp
  · decide
def state25199 := stateFrom [26, 20, 2, 11, 0] 155191872 2215944324
def cert25199 : SearchTree := .node [(29, .node [(6, .node [(12, .node [])]), (27, .node [(21, .node [])])])]
theorem tree25199 : Closed state25199 := by
  apply closeTree state25199 [] cert25199
  · simp
  · decide
def state25202 := stateFrom [27, 20, 2, 11, 0] 121637760 2283249732
def cert25202 : SearchTree := .node []
theorem tree25202 : Closed state25202 := by
  apply closeTree state25202 [] cert25202
  · simp
  · decide
def state25205 := stateFrom [28, 20, 2, 11, 0] 121637760 2417467428
def cert25205 : SearchTree := .node []
theorem tree25205 : Closed state25205 := by
  apply closeTree state25205 [] cert25205
  · simp
  · decide
def state25207 := stateFrom [29, 20, 2, 11, 0] 155191872 2685706260
def cert25207 : SearchTree := .node []
theorem tree25207 : Closed state25207 := by
  apply closeTree state25207 [] cert25207
  · simp
  · decide
def state25209 := stateFrom [31, 20, 2, 11, 0] 557845008 2148835332
def cert25209 : SearchTree := .node []
theorem tree25209 : Closed state25209 := by
  apply closeTree state25209 [] cert25209
  · simp
  · decide
def state25210 := stateFrom [20, 2, 11, 0] 20974080 2148835332
def cert25210 : SearchTree := .node [(6, .node []), (8, .hole 0), (12, .node []), (13, .node []), (14, .node [(26, .node [(12, .node []), (21, .node []), (27, .node [])])]), (16, .hole 1), (21, .hole 2), (26, .hole 3), (27, .hole 4), (28, .hole 5), (29, .hole 6), (31, .hole 7)]
theorem tree25210 : Closed state25210 := by
  apply closeTree state25210 [state25138, state25174, state25179, state25199, state25202, state25205, state25207, state25209] cert25210
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree25138
    · exact tree25174
    · exact tree25179
    · exact tree25199
    · exact tree25202
    · exact tree25205
    · exact tree25207
    · exact tree25209
  · decide
def state25241 := stateFrom [21, 2, 11, 0] 29363712 2150125572
def cert25241 : SearchTree := .node [(12, .node []), (13, .node []), (30, .node []), (32, .node [])]
theorem tree25241 : Closed state25241 := by
  apply closeTree state25241 [] cert25241
  · simp
  · decide
def state25263 := stateFrom [25, 2, 11, 0] 21514752 2189427972
def cert25263 : SearchTree := .node [(3, .node []), (13, .node []), (16, .node [])]
theorem tree25263 : Closed state25263 := by
  apply closeTree state25263 [] cert25263
  · simp
  · decide
end E34C.Sorted33

namespace E34C.Sorted33
set_option maxRecDepth 10000
def state25289 := stateFrom [27, 2, 11, 0] 21170688 2315256132
def cert25289 : SearchTree := .node [(3, .node []), (5, .node []), (18, .node []), (26, .node [])]
theorem tree25289 : Closed state25289 := by
  apply closeTree state25289 [] cert25289
  · simp
  · decide
def state25314 := stateFrom [28, 2, 11, 0] 21170688 2483028132
def cert25314 : SearchTree := .node [(13, .node []), (15, .node []), (19, .node [])]
theorem tree25314 : Closed state25314 := by
  apply closeTree state25314 [] cert25314
  · simp
  · decide
def state25350 := stateFrom [29, 2, 11, 0] 21268992 2818572372
def cert25350 : SearchTree := .node [(5, .node []), (7, .node []), (13, .node []), (14, .node []), (17, .node []), (32, .node [])]
theorem tree25350 : Closed state25350 := by
  apply closeTree state25350 [] cert25350
  · simp
  · decide
def state25377 := stateFrom [30, 2, 11, 0] 21514752 3489660972
def cert25377 : SearchTree := .node [(8, .node []), (13, .node []), (16, .node []), (21, .node []), (26, .node [])]
theorem tree25377 : Closed state25377 := by
  apply closeTree state25377 [] cert25377
  · simp
  · decide
def state25410 := stateFrom [31, 2, 11, 0] 22030848 2684354580
def cert25410 : SearchTree := .node [(7, .node []), (15, .node []), (18, .node []), (26, .node [])]
theorem tree25410 : Closed state25410 := by
  apply closeTree state25410 [] cert25410
  · simp
  · decide
def state25447 := stateFrom [32, 2, 11, 0] 23075328 7516192782
def cert25447 : SearchTree := .node [(8, .node []), (10, .node []), (13, .node []), (14, .node []), (17, .node []), (26, .node [])]
theorem tree25447 : Closed state25447 := by
  apply closeTree state25447 [] cert25447
  · simp
  · decide
def state25448 := stateFrom [2, 11, 0] 20974080 2147483652
def cert25448 : SearchTree := .node [(3, .node [(12, .node []), (13, .node []), (14, .node []), (27, .node []), (28, .node [])]), (4, .hole 0), (5, .hole 1), (6, .hole 2), (7, .hole 3), (8, .hole 4), (10, .hole 5), (12, .hole 6), (14, .hole 7), (15, .hole 8), (16, .hole 9), (17, .hole 10), (18, .hole 11), (19, .hole 12), (20, .hole 13), (21, .hole 14), (25, .hole 15), (27, .hole 16), (28, .hole 17), (29, .hole 18), (30, .hole 19), (31, .hole 20), (32, .hole 21)]
theorem tree25448 : Closed state25448 := by
  apply closeTree state25448 [state24711, state24742, state24783, state24811, state24853, state24882, state24918, state24953, state24979, state25002, state25040, state25072, state25101, state25210, state25241, state25263, state25289, state25314, state25350, state25377, state25410, state25447] cert25448
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree24711
    · exact tree24742
    · exact tree24783
    · exact tree24811
    · exact tree24853
    · exact tree24882
    · exact tree24918
    · exact tree24953
    · exact tree24979
    · exact tree25002
    · exact tree25040
    · exact tree25072
    · exact tree25101
    · exact tree25210
    · exact tree25241
    · exact tree25263
    · exact tree25289
    · exact tree25314
    · exact tree25350
    · exact tree25377
    · exact tree25410
    · exact tree25447
  · decide
def state25512 := stateFrom [5, 3, 11, 0] 171968832 3489660972
def cert25512 : SearchTree := .node [(9, .node []), (14, .node []), (16, .node []), (30, .node [])]
theorem tree25512 : Closed state25512 := by
  apply closeTree state25512 [] cert25512
  · simp
  · decide
def state25571 := stateFrom [17, 6, 3, 11, 0] 306727200 1208156232
def cert25571 : SearchTree := .node [(31, .node [(5, .node [(24, .node [(27, .node [])]), (27, .node [])])])]
theorem tree25571 : Closed state25571 := by
  apply closeTree state25571 [] cert25571
  · simp
  · decide
def state25582 := stateFrom [21, 6, 3, 11, 0] 306481440 1218450504
def cert25582 : SearchTree := .node []
theorem tree25582 : Closed state25582 := by
  apply closeTree state25582 [] cert25582
  · simp
  · decide
def state25588 := stateFrom [31, 6, 3, 11, 0] 306186528 3356500044
def cert25588 : SearchTree := .node []
theorem tree25588 : Closed state25588 := by
  apply closeTree state25588 [] cert25588
  · simp
  · decide
def state25590 := stateFrom [6, 3, 11, 0] 306186528 1207959624
def cert25590 : SearchTree := .node [(1, .node []), (14, .node [(31, .node [(5, .node [(10, .node []), (21, .node [])])])]), (17, .hole 0), (20, .node [(31, .node [])]), (21, .hole 1), (31, .hole 2)]
theorem tree25590 : Closed state25590 := by
  apply closeTree state25590 [state25571, state25582, state25588] cert25590
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree25571
    · exact tree25582
    · exact tree25588
  · decide
def state25629 := stateFrom [20, 9, 3, 11, 0] 2185431300 1225794120
def cert25629 : SearchTree := .node []
theorem tree25629 : Closed state25629 := by
  apply closeTree state25629 [] cert25629
  · simp
  · decide
def state25635 := stateFrom [28, 9, 3, 11, 0] 2185775364 1493369448
def cert25635 : SearchTree := .node []
theorem tree25635 : Closed state25635 := by
  apply closeTree state25635 [] cert25635
  · simp
  · decide
def state25638 := stateFrom [9, 3, 11, 0] 2185234692 1224737352
def cert25638 : SearchTree := .node [(1, .node []), (5, .node []), (14, .node []), (17, .node [(28, .node [(8, .node [(16, .node []), (27, .node [])])])]), (20, .hole 0), (28, .hole 1)]
theorem tree25638 : Closed state25638 := by
  apply closeTree state25638 [state25629, state25635] cert25638
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree25629
    · exact tree25635
  · decide
def state25708 := stateFrom [20, 12, 3, 11, 0] 4332914946 1093677576
def cert25708 : SearchTree := .node []
theorem tree25708 : Closed state25708 := by
  apply closeTree state25708 [] cert25708
  · simp
  · decide
def state25711 := stateFrom [23, 12, 3, 11, 0] 4333775106 1101010440
def cert25711 : SearchTree := .node []
theorem tree25711 : Closed state25711 := by
  apply closeTree state25711 [] cert25711
  · simp
  · decide
def state25716 := stateFrom [12, 3, 11, 0] 4332718338 1092620808
def cert25716 : SearchTree := .node [(2, .node [(13, .node [(32, .node [(9, .node []), (31, .node [])])])]), (4, .node []), (13, .node []), (14, .node []), (20, .hole 0), (23, .hole 1)]
theorem tree25716 : Closed state25716 := by
  apply closeTree state25716 [state25708, state25711] cert25716
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree25708
    · exact tree25711
  · decide
def state25752 := stateFrom [13, 3, 11, 0] 2185234692 1083188232
def cert25752 : SearchTree := .node [(1, .node []), (5, .node []), (14, .node []), (24, .node [])]
theorem tree25752 : Closed state25752 := by
  apply closeTree state25752 [] cert25752
  · simp
  · decide
def state25774 := stateFrom [15, 3, 11, 0] 574621968 1076137992
def cert25774 : SearchTree := .node [(14, .node []), (26, .node []), (28, .node []), (32, .node [])]
theorem tree25774 : Closed state25774 := by
  apply closeTree state25774 [] cert25774
  · simp
  · decide
def state25795 := stateFrom [16, 3, 11, 0] 306186528 1074995208
def cert25795 : SearchTree := .node [(14, .node []), (21, .node []), (26, .node []), (27, .node [])]
theorem tree25795 : Closed state25795 := by
  apply closeTree state25795 [] cert25795
  · simp
  · decide
def state25822 := stateFrom [17, 3, 11, 0] 171968832 1074479112
def cert25822 : SearchTree := .node [(9, .node []), (28, .node []), (30, .node [])]
theorem tree25822 : Closed state25822 := by
  apply closeTree state25822 [] cert25822
  · simp
  · decide
def state25859 := stateFrom [29, 10, 18, 3, 11, 0] 105400704 5914264602
def cert25859 : SearchTree := .node [(8, .node [(16, .node []), (27, .node [])])]
theorem tree25859 : Closed state25859 := by
  apply closeTree state25859 [] cert25859
  · simp
  · decide
def state25866 := stateFrom [10, 18, 3, 11, 0] 104860032 5377393674
def cert25866 : SearchTree := .node [(14, .node [(8, .node [(12, .node [(30, .node [])]), (30, .node [])])]), (29, .hole 0), (32, .node [])]
theorem tree25866 : Closed state25866 := by
  apply closeTree state25866 [state25859] cert25866
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree25859
  · decide
def state25893 := stateFrom [18, 3, 11, 0] 104860032 1074036744
def cert25893 : SearchTree := .node [(10, .hole 0), (14, .node []), (27, .node []), (28, .node []), (29, .node []), (32, .node [])]
theorem tree25893 : Closed state25893 := by
  apply closeTree state25893 [state25866] cert25893
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree25866
  · decide
end E34C.Sorted33
