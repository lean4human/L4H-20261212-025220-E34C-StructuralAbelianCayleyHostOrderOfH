import Sorted35Compact30Bundle

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state18022 := stateFrom [21, 12, 1, 0] 17197729794 77615616
def cert18022 : SearchTree := .node [(10, .node []), (13, .node []), (22, .hole 0), (23, .node []), (27, .node []), (31, .node []), (32, .node [])]
theorem tree18022 : Closed state18022 := by
  apply closeTree state18022 [state18012] cert18022
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree18012
  · decide
def state18065 := stateFrom [22, 12, 1, 0] 17198761986 46150656
def cert18065 : SearchTree := .node [(8, .node []), (13, .node []), (23, .node []), (26, .node []), (33, .node [])]
theorem tree18065 : Closed state18065 := by
  apply closeTree state18065 [] cert18065
  · simp
  · decide
def state18133 := stateFrom [33, 23, 14, 25, 12, 1, 0] 25853692422 4478039304
def cert18133 : SearchTree := .node [(7, .node []), (31, .node [])]
theorem tree18133 : Closed state18133 := by
  apply closeTree state18133 [] cert18133
  · simp
  · decide
def state18134 := stateFrom [23, 14, 25, 12, 1, 0] 25853692422 48264192
def cert18134 : SearchTree := .node [(9, .node [(7, .node []), (8, .node []), (18, .node []), (20, .node [])]), (20, .node []), (33, .hole 0)]
theorem tree18134 : Closed state18134 := by
  apply closeTree state18134 [state18133] cert18134
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree18133
  · decide
def state18138 := stateFrom [14, 25, 12, 1, 0] 25786583046 48264192
def cert18138 : SearchTree := .node [(23, .hole 0)]
theorem tree18138 : Closed state18138 := by
  apply closeTree state18138 [state18134] cert18138
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree18134
  · decide
def state18181 := stateFrom [23, 25, 12, 1, 0] 25786583046 46150656
def cert18181 : SearchTree := .node [(26, .node [])]
theorem tree18181 : Closed state18181 := by
  apply closeTree state18181 [] cert18181
  · simp
  · decide
def state18187 := stateFrom [26, 25, 12, 1, 0] 17198761986 113260032
def cert18187 : SearchTree := .node []
theorem tree18187 : Closed state18187 := by
  apply closeTree state18187 [] cert18187
  · simp
  · decide
def state18191 := stateFrom [27, 25, 12, 1, 0] 25787664390 247478016
def cert18191 : SearchTree := .node []
theorem tree18191 : Closed state18191 := by
  apply closeTree state18191 [] cert18191
  · simp
  · decide
def state18194 := stateFrom [29, 25, 12, 1, 0] 19344525330 851457216
def cert18194 : SearchTree := .node []
theorem tree18194 : Closed state18194 := by
  apply closeTree state18194 [] cert18194
  · simp
  · decide
def state18196 := stateFrom [31, 25, 12, 1, 0] 17734109250 3267376176
def cert18196 : SearchTree := .node []
theorem tree18196 : Closed state18196 := by
  apply closeTree state18196 [] cert18196
  · simp
  · decide
def state18198 := stateFrom [33, 25, 12, 1, 0] 17332979970 12931052556
def cert18198 : SearchTree := .node []
theorem tree18198 : Closed state18198 := by
  apply closeTree state18198 [] cert18198
  · simp
  · decide
def state18199 := stateFrom [25, 12, 1, 0] 17196648450 46150656
def cert18199 : SearchTree := .node [(4, .node []), (7, .node []), (8, .node []), (10, .node []), (14, .hole 0), (18, .node [(19, .node [(34, .node [])])]), (19, .node []), (23, .hole 1), (26, .hole 2), (27, .hole 3), (29, .hole 4), (31, .hole 5), (33, .hole 6)]
theorem tree18199 : Closed state18199 := by
  apply closeTree state18199 [state18138, state18181, state18187, state18191, state18194, state18196, state18198] cert18199
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree18138
    · exact tree18181
    · exact tree18187
    · exact tree18191
    · exact tree18194
    · exact tree18196
    · exact tree18198
  · decide
def state18244 := stateFrom [26, 12, 1, 0] 17230203906 77615616
def cert18244 : SearchTree := .node [(15, .node []), (16, .node []), (19, .node []), (22, .node []), (23, .node []), (27, .node [])]
theorem tree18244 : Closed state18244 := by
  apply closeTree state18244 [] cert18244
  · simp
  · decide
def state18283 := stateFrom [27, 12, 1, 0] 17263757826 143692032
def cert18283 : SearchTree := .node [(3, .node []), (13, .node []), (18, .node []), (23, .node []), (28, .node [])]
theorem tree18283 : Closed state18283 := by
  apply closeTree state18283 [] cert18283
  · simp
  · decide
def state18341 := stateFrom [23, 28, 12, 1, 0] 18404608290 281620608
def cert18341 : SearchTree := .node []
theorem tree18341 : Closed state18341 := by
  apply closeTree state18341 [] cert18341
  · simp
  · decide
def state18345 := stateFrom [29, 28, 12, 1, 0] 17331259650 814289088
def cert18345 : SearchTree := .node []
theorem tree18345 : Closed state18345 := by
  apply closeTree state18345 [] cert18345
  · simp
  · decide
def state18348 := stateFrom [28, 12, 1, 0] 17330866434 277418112
def cert18348 : SearchTree := .node [(3, .node []), (4, .node []), (10, .node []), (13, .node []), (17, .node []), (20, .node [(29, .node [(26, .node [])])]), (23, .hole 0), (29, .hole 1)]
theorem tree18348 : Closed state18348 := by
  apply closeTree state18348 [state18341, state18345] cert18348
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree18341
    · exact tree18345
  · decide
def state18383 := stateFrom [29, 12, 1, 0] 17465084034 545656896
def cert18383 : SearchTree := .node [(5, .node []), (13, .node []), (19, .node []), (22, .node [])]
theorem tree18383 : Closed state18383 := by
  apply closeTree state18383 [] cert18383
  · simp
  · decide
def state18413 := stateFrom [30, 12, 1, 0] 17733519426 1082527776
def cert18413 : SearchTree := .node [(19, .node []), (23, .node []), (31, .node [])]
theorem tree18413 : Closed state18413 := by
  apply closeTree state18413 [] cert18413
  · simp
  · decide
def state18469 := stateFrom [23, 31, 12, 1, 0] 18404608290 2160668688
def cert18469 : SearchTree := .node []
theorem tree18469 : Closed state18469 := by
  apply closeTree state18469 [] cert18469
  · simp
  · decide
def state18472 := stateFrom [26, 31, 12, 1, 0] 18272503842 2257131024
def cert18472 : SearchTree := .node []
theorem tree18472 : Closed state18472 := by
  apply closeTree state18472 [] cert18472
  · simp
  · decide
def state18474 := stateFrom [32, 31, 12, 1, 0] 18271471650 6451433496
def cert18474 : SearchTree := .node []
theorem tree18474 : Closed state18474 := by
  apply closeTree state18474 [] cert18474
  · simp
  · decide
def state18475 := stateFrom [31, 12, 1, 0] 18270390306 2156466192
def cert18475 : SearchTree := .node [(4, .node []), (7, .node []), (13, .node []), (18, .node []), (20, .node []), (21, .node [(22, .node [])]), (22, .node []), (23, .hole 0), (26, .hole 1), (32, .hole 2)]
theorem tree18475 : Closed state18475 := by
  apply closeTree state18475 [state18469, state18472, state18474] cert18475
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree18469
    · exact tree18472
    · exact tree18474
  · decide
def state18513 := stateFrom [32, 12, 1, 0] 19344132114 4304441352
def cert18513 : SearchTree := .node [(8, .node []), (10, .node []), (13, .node []), (22, .node []), (28, .node []), (33, .node [])]
theorem tree18513 : Closed state18513 := by
  apply closeTree state18513 [] cert18513
  · simp
  · decide
def state18582 := stateFrom [22, 33, 12, 1, 0] 21525171210 8604643332
def cert18582 : SearchTree := .node [(23, .node [(3, .node [(14, .node [(27, .node [])]), (27, .node [])]), (10, .node [(7, .node [])])])]
theorem tree18582 : Closed state18582 := by
  apply closeTree state18582 [] cert18582
  · simp
  · decide
def state18591 := stateFrom [33, 12, 1, 0] 21491615754 8600440836
def cert18591 : SearchTree := .node [(5, .node []), (9, .node []), (13, .node []), (15, .node []), (22, .hole 0), (23, .node []), (30, .node [])]
theorem tree18591 : Closed state18591 := by
  apply closeTree state18591 [state18582] cert18591
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree18582
  · decide
def state18592 := stateFrom [12, 1, 0] 17196648450 8392704
def cert18592 : SearchTree := .node [(14, .node [(3, .node []), (4, .node []), (15, .node []), (27, .node [])]), (15, .hole 0), (16, .hole 1), (17, .hole 2), (19, .hole 3), (20, .hole 4), (21, .hole 5), (22, .hole 6), (25, .hole 7), (26, .hole 8), (27, .hole 9), (28, .hole 10), (29, .hole 11), (30, .hole 12), (31, .hole 13), (32, .hole 14), (33, .hole 15)]
theorem tree18592 : Closed state18592 := by
  apply closeTree state18592 [state17753, state17789, state17831, state17917, state17952, state18022, state18065, state18199, state18244, state18283, state18348, state18383, state18413, state18475, state18513, state18591] cert18592
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree17753
    · exact tree17789
    · exact tree17831
    · exact tree17917
    · exact tree17952
    · exact tree18022
    · exact tree18065
    · exact tree18199
    · exact tree18244
    · exact tree18283
    · exact tree18348
    · exact tree18383
    · exact tree18413
    · exact tree18475
    · exact tree18513
    · exact tree18591
  · decide
def state18627 := stateFrom [15, 13, 1, 0] 17190375426 8595218436
def cert18627 : SearchTree := .node [(3, .node [(27, .node [])]), (4, .node []), (16, .node []), (27, .node []), (29, .node []), (31, .node []), (32, .node [])]
theorem tree18627 : Closed state18627 := by
  apply closeTree state18627 [] cert18627
  · simp
  · decide
end E34C.Sorted35

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state18666 := stateFrom [16, 13, 1, 0] 17189343234 4299759624
def cert18666 : SearchTree := .node [(5, .node []), (9, .node []), (14, .node []), (17, .node []), (25, .node []), (28, .node []), (31, .node []), (33, .node [])]
theorem tree18666 : Closed state18666 := by
  apply closeTree state18666 [] cert18666
  · simp
  · decide
def state18734 := stateFrom [32, 17, 13, 1, 0] 17189933058 6447046680
def cert18734 : SearchTree := .node [(33, .node [(8, .node []), (15, .node [(30, .node [])]), (19, .node [(3, .node []), (4, .node [])])])]
theorem tree18734 : Closed state18734 := by
  apply closeTree state18734 [] cert18734
  · simp
  · decide
def state18736 := stateFrom [17, 13, 1, 0] 17188851714 2152079376
def cert18736 : SearchTree := .node [(5, .node []), (6, .node []), (14, .node []), (15, .node []), (18, .node []), (25, .node []), (29, .node []), (32, .hole 0), (33, .node [])]
theorem tree18736 : Closed state18736 := by
  apply closeTree state18736 [state18734] cert18736
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree18734
  · decide
def state18785 := stateFrom [23, 31, 30, 19, 13, 1, 0] 17205434370 4199097840
def cert18785 : SearchTree := .node [(5, .node []), (22, .node [])]
theorem tree18785 : Closed state18785 := by
  apply closeTree state18785 [] cert18785
  · simp
  · decide
def state18797 := stateFrom [34, 31, 30, 19, 13, 1, 0] 17205434370 16650985596
def cert18797 : SearchTree := .node [(10, .node []), (22, .node []), (33, .node [])]
theorem tree18797 : Closed state18797 := by
  apply closeTree state18797 [] cert18797
  · simp
  · decide
def state18798 := stateFrom [31, 30, 19, 13, 1, 0] 17205434370 3762888816
def cert18798 : SearchTree := .node [(11, .node [(10, .node []), (22, .node []), (28, .node [])]), (17, .node [(5, .node []), (16, .node []), (28, .node [])]), (23, .hole 0), (34, .hole 1)]
theorem tree18798 : Closed state18798 := by
  apply closeTree state18798 [state18785, state18797] cert18798
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree18785
    · exact tree18797
  · decide
def state18799 := stateFrom [30, 19, 13, 1, 0] 17205434370 1615405152
def cert18799 : SearchTree := .node [(31, .hole 0)]
theorem tree18799 : Closed state18799 := by
  apply closeTree state18799 [state18798] cert18799
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree18798
  · decide
def state18802 := stateFrom [19, 13, 1, 0] 17188655106 541663296
def cert18802 : SearchTree := .node [(8, .node []), (14, .node []), (16, .node []), (20, .node []), (30, .hole 0), (31, .node [])]
theorem tree18802 : Closed state18802 := by
  apply closeTree state18802 [state18799] cert18802
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree18799
  · decide
def state18879 := stateFrom [21, 13, 1, 0] 17189343234 140534016
def cert18879 : SearchTree := .node [(6, .node []), (9, .node []), (10, .node []), (14, .node []), (17, .node []), (22, .node []), (25, .node []), (33, .node [])]
theorem tree18879 : Closed state18879 := by
  apply closeTree state18879 [] cert18879
  · simp
  · decide
def state18920 := stateFrom [22, 13, 1, 0] 17190375426 71311872
def cert18920 : SearchTree := .node [(8, .node []), (10, .node []), (20, .node []), (25, .node []), (27, .node []), (28, .node []), (33, .node [])]
theorem tree18920 : Closed state18920 := by
  apply closeTree state18920 [] cert18920
  · simp
  · decide
def state19001 := stateFrom [8, 24, 13, 1, 0] 18262593570 423635328
def cert19001 : SearchTree := .node [(25, .node [])]
theorem tree19001 : Closed state19001 := by
  apply closeTree state19001 [] cert19001
  · simp
  · decide
def state19019 := stateFrom [9, 24, 13, 1, 0] 19336826898 222309120
def cert19019 : SearchTree := .node [(28, .node [(31, .node [])])]
theorem tree19019 : Closed state19019 := by
  apply closeTree state19019 [] cert19019
  · simp
  · decide
def state19054 := stateFrom [14, 24, 13, 1, 0] 17221817346 23095296
def cert19054 : SearchTree := .node [(15, .node []), (19, .node [])]
theorem tree19054 : Closed state19054 := by
  apply closeTree state19054 [] cert19054
  · simp
  · decide
def state19064 := stateFrom [15, 24, 13, 1, 0] 25845305862 24176640
def cert19064 : SearchTree := .node []
theorem tree19064 : Closed state19064 := by
  apply closeTree state19064 [] cert19064
  · simp
  · decide
def state19072 := stateFrom [16, 24, 13, 1, 0] 21617447178 22652928
def cert19072 : SearchTree := .node []
theorem tree19072 : Closed state19072 := by
  apply closeTree state19072 [] cert19072
  · simp
  · decide
def state19080 := stateFrom [17, 24, 13, 1, 0] 19604181138 21964800
def cert19080 : SearchTree := .node []
theorem tree19080 : Closed state19080 := by
  apply closeTree state19080 [] cert19080
  · simp
  · decide
def state19118 := stateFrom [34, 19, 18, 24, 13, 1, 0] 18798874722 8648649732
def cert19118 : SearchTree := .node [(11, .node [(22, .node []), (28, .node [])]), (22, .node []), (28, .node [])]
theorem tree19118 : Closed state19118 := by
  apply closeTree state19118 [] cert19118
  · simp
  · decide
def state19119 := stateFrom [19, 18, 24, 13, 1, 0] 18798874722 21964800
def cert19119 : SearchTree := .node [(5, .node [(4, .node [(11, .node [])]), (10, .node []), (11, .node [(28, .node [])]), (28, .node [])]), (34, .hole 0)]
theorem tree19119 : Closed state19119 := by
  apply closeTree state19119 [state19118] cert19119
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree19118
  · decide
def state19140 := stateFrom [18, 24, 13, 1, 0] 18798874722 21374976
def cert19140 : SearchTree := .node [(19, .hole 0), (25, .node [(5, .node [])])]
theorem tree19140 : Closed state19140 := by
  apply closeTree state19140 [state19119] cert19140
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree19119
  · decide
def state19177 := stateFrom [34, 25, 19, 24, 13, 1, 0] 18798874722 8715759108
def cert19177 : SearchTree := .node [(11, .node [(28, .node [])]), (28, .node [])]
theorem tree19177 : Closed state19177 := by
  apply closeTree state19177 [] cert19177
  · simp
  · decide
def state19178 := stateFrom [25, 19, 24, 13, 1, 0] 18798874722 55520256
def cert19178 : SearchTree := .node [(5, .node [(11, .node [(28, .node [])]), (17, .node [(28, .node [])]), (28, .node [])]), (34, .hole 0)]
theorem tree19178 : Closed state19178 := by
  apply closeTree state19178 [state19177] cert19178
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree19177
  · decide
def state19181 := stateFrom [19, 24, 13, 1, 0] 18798874722 21964800
def cert19181 : SearchTree := .node [(25, .hole 0)]
theorem tree19181 : Closed state19181 := by
  apply closeTree state19181 [state19178] cert19181
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree19178
  · decide
def state19186 := stateFrom [20, 24, 13, 1, 0] 19604181138 22652928
def cert19186 : SearchTree := .node []
theorem tree19186 : Closed state19186 := by
  apply closeTree state19186 [] cert19186
  · simp
  · decide
def state19191 := stateFrom [21, 24, 13, 1, 0] 21617447178 24176640
def cert19191 : SearchTree := .node []
theorem tree19191 : Closed state19191 := by
  apply closeTree state19191 [] cert19191
  · simp
  · decide
def state19204 := stateFrom [22, 24, 13, 1, 0] 25845305862 23095296
def cert19204 : SearchTree := .node [(25, .node [])]
theorem tree19204 : Closed state19204 := by
  apply closeTree state19204 [] cert19204
  · simp
  · decide
def state19224 := stateFrom [25, 24, 13, 1, 0] 17188261890 54537216
def cert19224 : SearchTree := .node [(27, .node []), (31, .node [])]
theorem tree19224 : Closed state19224 := by
  apply closeTree state19224 [] cert19224
  · simp
  · decide
def state19227 := stateFrom [27, 24, 13, 1, 0] 21485342730 222309120
def cert19227 : SearchTree := .node []
theorem tree19227 : Closed state19227 := by
  apply closeTree state19227 [] cert19227
  · simp
  · decide
def state19230 := stateFrom [28, 24, 13, 1, 0] 19336826898 423635328
def cert19230 : SearchTree := .node []
theorem tree19230 : Closed state19230 := by
  apply closeTree state19230 [] cert19230
  · simp
  · decide
def state19232 := stateFrom [29, 24, 13, 1, 0] 18262593570 826288320
def cert19232 : SearchTree := .node []
theorem tree19232 : Closed state19232 := by
  apply closeTree state19232 [] cert19232
  · simp
  · decide
def state19234 := stateFrom [31, 24, 13, 1, 0] 17457090690 3242207280
def cert19234 : SearchTree := .node []
theorem tree19234 : Closed state19234 := by
  apply closeTree state19234 [] cert19234
  · simp
  · decide
def state19236 := stateFrom [32, 24, 13, 1, 0] 17323069698 6463432728
def cert19236 : SearchTree := .node []
theorem tree19236 : Closed state19236 := by
  apply closeTree state19236 [] cert19236
  · simp
  · decide
def state19237 := stateFrom [33, 24, 13, 1, 0] 17256452610 12905883660
def cert19237 : SearchTree := .node []
theorem tree19237 : Closed state19237 := by
  apply closeTree state19237 [] cert19237
  · simp
  · decide
def state19238 := stateFrom [24, 13, 1, 0] 17188261890 20981760
def cert19238 : SearchTree := .node [(3, .node []), (4, .node []), (5, .node [(32, .node [(27, .node [])])]), (6, .node [(25, .node [])]), (8, .hole 0), (9, .hole 1), (10, .node []), (14, .hole 2), (15, .hole 3), (16, .hole 4), (17, .hole 5), (18, .hole 6), (19, .hole 7), (20, .hole 8), (21, .hole 9), (22, .hole 10), (25, .hole 11), (27, .hole 12), (28, .hole 13), (29, .hole 14), (31, .hole 15), (32, .hole 16), (33, .hole 17)]
theorem tree19238 : Closed state19238 := by
  apply closeTree state19238 [state19001, state19019, state19054, state19064, state19072, state19080, state19140, state19181, state19186, state19191, state19204, state19224, state19227, state19230, state19232, state19234, state19236, state19237] cert19238
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree19001
    · exact tree19019
    · exact tree19054
    · exact tree19064
    · exact tree19072
    · exact tree19080
    · exact tree19140
    · exact tree19181
    · exact tree19186
    · exact tree19191
    · exact tree19204
    · exact tree19224
    · exact tree19227
    · exact tree19230
    · exact tree19232
    · exact tree19234
    · exact tree19236
    · exact tree19237
  · decide
end E34C.Sorted35
