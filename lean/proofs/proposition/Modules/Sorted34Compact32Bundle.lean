import Sorted34Compact30Bundle

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state19313 := stateFrom [7, 24, 18, 1, 0] 8598456322 419759296
def cert19313 : SearchTree := .node [(19, .node [(5, .node [(28, .node [])]), (11, .node [(28, .node [])]), (22, .node [(10, .node [])])])]
theorem tree19313 : Closed state19313 := by
  apply closeTree state19313 [] cert19313
  · simp
  · decide
def state19341 := stateFrom [24, 18, 1, 0] 8598456322 285541440
def cert19341 : SearchTree := .node [(4, .node []), (7, .hole 0), (13, .node []), (19, .node []), (21, .node []), (25, .node [])]
theorem tree19341 : Closed state19341 := by
  apply closeTree state19341 [state19313] cert19341
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree19313
  · decide
def state19388 := stateFrom [25, 18, 1, 0] 8606843906 168100480
def cert19388 : SearchTree := .node [(4, .node []), (8, .node []), (12, .node []), (15, .node []), (19, .node []), (21, .node []), (28, .node [])]
theorem tree19388 : Closed state19388 := by
  apply closeTree state19388 [] cert19388
  · simp
  · decide
def state19467 := stateFrom [22, 26, 18, 1, 0] 9697362450 73740544
def cert19467 : SearchTree := .node [(27, .node [(4, .node [(8, .node [])])])]
theorem tree19467 : Closed state19467 := by
  apply closeTree state19467 [] cert19467
  · simp
  · decide
def state19480 := stateFrom [27, 26, 18, 1, 0] 8623620610 201654656
def cert19480 : SearchTree := .node [(28, .node [])]
theorem tree19480 : Closed state19480 := by
  apply closeTree state19480 [] cert19480
  · simp
  · decide
def state19482 := stateFrom [28, 26, 18, 1, 0] 12935366150 470090176
def cert19482 : SearchTree := .node []
theorem tree19482 : Closed state19482 := by
  apply closeTree state19482 [] cert19482
  · simp
  · decide
def state19485 := stateFrom [31, 26, 18, 1, 0] 9162596898 3288662296
def cert19485 : SearchTree := .node []
theorem tree19485 : Closed state19485 := by
  apply closeTree state19485 [] cert19485
  · simp
  · decide
def state19486 := stateFrom [32, 26, 18, 1, 0] 8893121090 6509887756
def cert19486 : SearchTree := .node []
theorem tree19486 : Closed state19486 := by
  apply closeTree state19486 [] cert19486
  · simp
  · decide
def state19487 := stateFrom [26, 18, 1, 0] 8623620610 67436800
def cert19487 : SearchTree := .node [(5, .node [(27, .node [(21, .node [(8, .node [])])])]), (11, .node []), (14, .node []), (16, .node []), (19, .node []), (22, .hole 0), (27, .hole 1), (28, .hole 2), (31, .hole 3), (32, .hole 4)]
theorem tree19487 : Closed state19487 := by
  apply closeTree state19487 [state19467, state19480, state19482, state19485, state19486] cert19487
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree19467
    · exact tree19480
    · exact tree19482
    · exact tree19485
    · exact tree19486
  · decide
def state19553 := stateFrom [27, 18, 1, 0] 8657174786 168100480
def cert19553 : SearchTree := .node [(3, .node []), (5, .node []), (6, .node []), (10, .node []), (19, .node []), (22, .node []), (23, .node []), (28, .node [])]
theorem tree19553 : Closed state19553 := by
  apply closeTree state19553 [] cert19553
  · simp
  · decide
def state19606 := stateFrom [19, 28, 18, 1, 0] 8757838466 286098496
def cert19606 : SearchTree := .node [(20, .node [])]
theorem tree19606 : Closed state19606 := by
  apply closeTree state19606 [] cert19606
  · simp
  · decide
def state19611 := stateFrom [20, 28, 18, 1, 0] 13086359942 287163456
def cert19611 : SearchTree := .node []
theorem tree19611 : Closed state19611 := by
  apply closeTree state19611 [] cert19611
  · simp
  · decide
def state19616 := stateFrom [21, 28, 18, 1, 0] 10871767178 288711744
def cert19616 : SearchTree := .node []
theorem tree19616 : Closed state19616 := by
  apply closeTree state19616 [] cert19616
  · simp
  · decide
def state19619 := stateFrom [23, 28, 18, 1, 0] 9261154466 298130496
def cert19619 : SearchTree := .node []
theorem tree19619 : Closed state19619 := by
  apply closeTree state19619 [] cert19619
  · simp
  · decide
def state19621 := stateFrom [25, 28, 18, 1, 0] 10871767178 319096384
def cert19621 : SearchTree := .node []
theorem tree19621 : Closed state19621 := by
  apply closeTree state19621 [] cert19621
  · simp
  · decide
def state19623 := stateFrom [29, 28, 18, 1, 0] 8732674178 822412384
def cert19623 : SearchTree := .node []
theorem tree19623 : Closed state19623 := by
  apply closeTree state19623 [] cert19623
  · simp
  · decide
def state19625 := stateFrom [32, 28, 18, 1, 0] 9799090322 6727992396
def cert19625 : SearchTree := .node []
theorem tree19625 : Closed state19625 := by
  apply closeTree state19625 [] cert19625
  · simp
  · decide
def state19626 := stateFrom [28, 18, 1, 0] 8724283522 285541440
def cert19626 : SearchTree := .node [(6, .node [(29, .node [])]), (11, .node [(19, .node [(33, .node [(16, .node []), (24, .node [])])])]), (15, .node []), (19, .hole 0), (20, .hole 1), (21, .hole 2), (23, .hole 3), (25, .hole 4), (29, .hole 5), (32, .hole 6)]
theorem tree19626 : Closed state19626 := by
  apply closeTree state19626 [state19606, state19611, state19616, state19619, state19621, state19623, state19625] cert19626
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree19606
    · exact tree19611
    · exact tree19616
    · exact tree19619
    · exact tree19621
    · exact tree19623
    · exact tree19625
  · decide
def state19669 := stateFrom [29, 18, 1, 0] 8858501186 545589280
def cert19669 : SearchTree := .node [(12, .node [(19, .node [(33, .node [(16, .node [])])])]), (19, .node []), (30, .node [])]
theorem tree19669 : Closed state19669 := by
  apply closeTree state19669 [] cert19669
  · simp
  · decide
def state19707 := stateFrom [13, 30, 18, 1, 0] 9126936610 1080373264
def cert19707 : SearchTree := .node [(19, .node [(5, .node [(22, .node [])]), (11, .node [(16, .node []), (22, .node [])]), (28, .node [(22, .node [])])])]
theorem tree19707 : Closed state19707 := by
  apply closeTree state19707 [] cert19707
  · simp
  · decide
def state19739 := stateFrom [25, 30, 18, 1, 0] 9261154466 1128601104
def cert19739 : SearchTree := .node []
theorem tree19739 : Closed state19739 := by
  apply closeTree state19739 [] cert19739
  · simp
  · decide
def state19742 := stateFrom [31, 30, 18, 1, 0] 9129041954 3225751576
def cert19742 : SearchTree := .node []
theorem tree19742 : Closed state19742 := by
  apply closeTree state19742 [] cert19742
  · simp
  · decide
def state19743 := stateFrom [30, 18, 1, 0] 9126936610 1078267920
def cert19743 : SearchTree := .node [(7, .node []), (13, .hole 0), (19, .node []), (23, .node [(24, .node [(5, .node [(4, .node [])])])]), (24, .node [(25, .node [])]), (25, .hole 1), (31, .hole 2)]
theorem tree19743 : Closed state19743 := by
  apply closeTree state19743 [state19707, state19739, state19742] cert19743
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree19707
    · exact tree19739
    · exact tree19742
  · decide
def state19797 := stateFrom [22, 31, 18, 1, 0] 9697362450 2154115080
def cert19797 : SearchTree := .node [(27, .node [(4, .node [(3, .node []), (8, .node [])])])]
theorem tree19797 : Closed state19797 := by
  apply closeTree state19797 [] cert19797
  · simp
  · decide
def state19806 := stateFrom [27, 31, 18, 1, 0] 9697362450 2351243656
def cert19806 : SearchTree := .node []
theorem tree19806 : Closed state19806 := by
  apply closeTree state19806 [] cert19806
  · simp
  · decide
def state19808 := stateFrom [32, 31, 18, 1, 0] 9664872466 6444883980
def cert19808 : SearchTree := .node []
theorem tree19808 : Closed state19808 := by
  apply closeTree state19808 [] cert19808
  · simp
  · decide
def state19809 := stateFrom [31, 18, 1, 0] 9663807506 2149916680
def cert19809 : SearchTree := .node [(6, .node []), (11, .node []), (14, .node [(22, .node [(4, .node []), (25, .node [])])]), (19, .node []), (22, .hole 0), (23, .node []), (27, .hole 1), (32, .hole 2)]
theorem tree19809 : Closed state19809 := by
  apply closeTree state19809 [state19797, state19806, state19808] cert19809
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree19797
    · exact tree19806
    · exact tree19808
  · decide
def state19859 := stateFrom [25, 32, 18, 1, 0] 10871767178 4346693124
def cert19859 : SearchTree := .node []
theorem tree19859 : Closed state19859 := by
  apply closeTree state19859 [] cert19859
  · simp
  · decide
def state19862 := stateFrom [28, 32, 18, 1, 0] 11828069402 4699013316
def cert19862 : SearchTree := .node []
theorem tree19862 : Closed state19862 := by
  apply closeTree state19862 [] cert19862
  · simp
  · decide
def state19863 := stateFrom [29, 32, 18, 1, 0] 10745939978 5101666404
def cert19863 : SearchTree := .node []
theorem tree19863 : Closed state19863 := by
  apply closeTree state19863 [] cert19863
  · simp
  · decide
def state19864 := stateFrom [32, 18, 1, 0] 10737549322 4296359940
def cert19864 : SearchTree := .node [(8, .node []), (15, .node [(19, .node [(3, .node [(7, .node []), (24, .node [])])])]), (19, .node []), (21, .node []), (25, .hole 0), (28, .hole 1), (29, .hole 2)]
theorem tree19864 : Closed state19864 := by
  apply closeTree state19864 [state19859, state19862, state19863] cert19864
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree19859
    · exact tree19862
    · exact tree19863
  · decide
def state19865 := stateFrom [18, 1, 0] 8590065666 327680
def cert19865 : SearchTree := .node [(20, .node [(3, .node []), (5, .node []), (21, .node [])]), (21, .hole 0), (22, .hole 1), (23, .hole 2), (24, .hole 3), (25, .hole 4), (26, .hole 5), (27, .hole 6), (28, .hole 7), (29, .hole 8), (30, .hole 9), (31, .hole 10), (32, .hole 11)]
theorem tree19865 : Closed state19865 := by
  apply closeTree state19865 [state19110, state19189, state19277, state19341, state19388, state19487, state19553, state19626, state19669, state19743, state19809, state19864] cert19865
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree19110
    · exact tree19189
    · exact tree19277
    · exact tree19341
    · exact tree19388
    · exact tree19487
    · exact tree19553
    · exact tree19626
    · exact tree19669
    · exact tree19743
    · exact tree19809
    · exact tree19864
  · decide
end E34C.Sorted34

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state19938 := stateFrom [22, 19, 1, 0] 8592367618 2152239112
def cert19938 : SearchTree := .node [(5, .node []), (6, .node []), (20, .node [])]
theorem tree19938 : Closed state19938 := by
  apply closeTree state19938 [] cert19938
  · simp
  · decide
def state19994 := stateFrom [31, 23, 19, 1, 0] 8661569794 3230173208
def cert19994 : SearchTree := .node []
theorem tree19994 : Closed state19994 := by
  apply closeTree state19994 [] cert19994
  · simp
  · decide
def state19996 := stateFrom [23, 19, 1, 0] 8594460674 1082689552
def cert19996 : SearchTree := .node [(3, .node []), (6, .node []), (7, .node [(24, .node [])]), (11, .node []), (20, .node []), (21, .node []), (24, .node []), (31, .hole 0)]
theorem tree19996 : Closed state19996 := by
  apply closeTree state19996 [state19994] cert19996
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree19994
  · decide
def state20054 := stateFrom [13, 24, 19, 1, 0] 8867088450 560509984
def cert20054 : SearchTree := .node [(30, .node [(11, .node []), (28, .node [])])]
theorem tree20054 : Closed state20054 := by
  apply closeTree state20054 [] cert20054
  · simp
  · decide
def state20061 := stateFrom [20, 24, 19, 1, 0] 9672394770 555271200
def cert20061 : SearchTree := .node []
theorem tree20061 : Closed state20061 := by
  apply closeTree state20061 [] cert20061
  · simp
  · decide
def state20067 := stateFrom [25, 24, 19, 1, 0] 8867088450 587761184
def cert20067 : SearchTree := .node []
theorem tree20067 : Closed state20067 := by
  apply closeTree state20067 [] cert20067
  · simp
  · decide
def state20071 := stateFrom [30, 24, 19, 1, 0] 8867088450 1627948080
def cert20071 : SearchTree := .node []
theorem tree20071 : Closed state20071 := by
  apply closeTree state20071 [] cert20071
  · simp
  · decide
def state20074 := stateFrom [24, 19, 1, 0] 8598652930 554206240
def cert20074 : SearchTree := .node [(3, .node []), (7, .node [(8, .node [(11, .node [(10, .node []), (28, .node [])])])]), (8, .node [(25, .node [])]), (13, .hole 0), (20, .hole 1), (25, .hole 2), (30, .hole 3)]
theorem tree20074 : Closed state20074 := by
  apply closeTree state20074 [state20054, state20061, state20067, state20071] cert20074
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree20054
    · exact tree20061
    · exact tree20067
    · exact tree20071
  · decide
def state20130 := stateFrom [25, 19, 1, 0] 8607040514 302547520
def cert20130 : SearchTree := .node [(5, .node []), (7, .node []), (8, .node []), (9, .node [(26, .node [])]), (15, .node []), (20, .node []), (26, .node [])]
theorem tree20130 : Closed state20130 := by
  apply closeTree state20130 [] cert20130
  · simp
  · decide
def state20166 := stateFrom [26, 19, 1, 0] 8623817218 201884032
def cert20166 : SearchTree := .node [(3, .node []), (8, .node []), (20, .node []), (28, .node [])]
theorem tree20166 : Closed state20166 := by
  apply closeTree state20166 [] cert20166
  · simp
  · decide
def state20208 := stateFrom [28, 19, 1, 0] 8724480130 302547520
def cert20208 : SearchTree := .node [(11, .node [(12, .node [])]), (12, .node [(20, .node [])]), (20, .node []), (21, .node []), (26, .node [])]
theorem tree20208 : Closed state20208 := by
  apply closeTree state20208 [] cert20208
  · simp
  · decide
def state20249 := stateFrom [29, 19, 1, 0] 8858697794 554206240
def cert20249 : SearchTree := .node [(3, .node []), (12, .node []), (13, .node [(30, .node [])]), (20, .node []), (23, .node []), (30, .node [])]
theorem tree20249 : Closed state20249 := by
  apply closeTree state20249 [] cert20249
  · simp
  · decide
def state20290 := stateFrom [30, 19, 1, 0] 9127133218 1082689552
def cert20290 : SearchTree := .node [(13, .node [(14, .node [])]), (14, .node []), (20, .node []), (24, .node [(25, .node [])]), (25, .node [])]
theorem tree20290 : Closed state20290 := by
  apply closeTree state20290 [] cert20290
  · simp
  · decide
def state20347 := stateFrom [31, 19, 1, 0] 9664004114 2152239112
def cert20347 : SearchTree := .node [(3, .node []), (8, .node []), (14, .node []), (15, .node [(32, .node [])]), (20, .node []), (23, .node []), (32, .node [])]
theorem tree20347 : Closed state20347 := by
  apply closeTree state20347 [] cert20347
  · simp
  · decide
def state20382 := stateFrom [32, 19, 1, 0] 10737745930 4297629700
def cert20382 : SearchTree := .node [(14, .node []), (15, .node []), (20, .node []), (22, .node [])]
theorem tree20382 : Closed state20382 := by
  apply closeTree state20382 [] cert20382
  · simp
  · decide
def state20383 := stateFrom [19, 1, 0] 8590262274 557056
def cert20383 : SearchTree := .node [(21, .node [(3, .node []), (5, .node [(22, .node [])]), (7, .node []), (22, .node [])]), (22, .hole 0), (23, .hole 1), (24, .hole 2), (25, .hole 3), (26, .hole 4), (28, .hole 5), (29, .hole 6), (30, .hole 7), (31, .hole 8), (32, .hole 9)]
theorem tree20383 : Closed state20383 := by
  apply closeTree state20383 [state19938, state19996, state20074, state20130, state20166, state20208, state20249, state20290, state20347, state20382] cert20383
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree19938
    · exact tree19996
    · exact tree20074
    · exact tree20130
    · exact tree20166
    · exact tree20208
    · exact tree20249
    · exact tree20290
    · exact tree20347
    · exact tree20382
  · decide
def state20415 := stateFrom [4, 22, 20, 1, 0] 8592924674 7521456156
def cert20415 : SearchTree := .node [(5, .node [(15, .node [(32, .node [])])])]
theorem tree20415 : Closed state20415 := by
  apply closeTree state20415 [] cert20415
  · simp
  · decide
def state20436 := stateFrom [23, 22, 20, 1, 0] 10740080650 4308621316
def cert20436 : SearchTree := .node []
theorem tree20436 : Closed state20436 := by
  apply closeTree state20436 [] cert20436
  · simp
  · decide
def state20442 := stateFrom [22, 20, 1, 0] 8592596994 4300230660
def cert20442 : SearchTree := .node [(3, .node [(4, .node [(15, .node [(31, .node []), (32, .node [])])])]), (4, .hole 0), (5, .node []), (7, .node []), (9, .node []), (23, .hole 1)]
theorem tree20442 : Closed state20442 := by
  apply closeTree state20442 [state20415, state20436] cert20442
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree20415
    · exact tree20436
  · decide
def state20488 := stateFrom [21, 23, 20, 1, 0] 12889657350 2159044616
def cert20488 : SearchTree := .node []
theorem tree20488 : Closed state20488 := by
  apply closeTree state20488 [] cert20488
  · simp
  · decide
def state20492 := stateFrom [24, 23, 20, 1, 0] 9668431890 2173717512
def cert20492 : SearchTree := .node []
theorem tree20492 : Closed state20492 := by
  apply closeTree state20492 [] cert20492
  · simp
  · decide
def state20497 := stateFrom [23, 20, 1, 0] 8594690050 2156939272
def cert20497 : SearchTree := .node [(4, .node [(5, .node [(18, .node []), (33, .node [(14, .node [])])])]), (5, .node []), (8, .node []), (11, .node []), (21, .hole 0), (24, .hole 1)]
theorem tree20497 : Closed state20497 := by
  apply closeTree state20497 [state20488, state20492] cert20497
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree20488
    · exact tree20492
  · decide
def state20562 := stateFrom [25, 20, 1, 0] 8607269890 571490848
def cert20562 : SearchTree := .node [(21, .node []), (26, .node [])]
theorem tree20562 : Closed state20562 := by
  apply closeTree state20562 [] cert20562
  · simp
  · decide
def state20589 := stateFrom [26, 20, 1, 0] 8624046594 336609600
def cert20589 : SearchTree := .node [(7, .node []), (11, .node []), (21, .node [])]
theorem tree20589 : Closed state20589 := by
  apply closeTree state20589 [] cert20589
  · simp
  · decide
def state20644 := stateFrom [12, 27, 20, 1, 0] 8657600770 147871872
def cert20644 : SearchTree := .node [(28, .node [(15, .node [(23, .node [])]), (18, .node [(3, .node [])])])]
theorem tree20644 : Closed state20644 := by
  apply closeTree state20644 [] cert20644
  · simp
  · decide
def state20673 := stateFrom [24, 27, 20, 1, 0] 11878826266 160451712
def cert20673 : SearchTree := .node []
theorem tree20673 : Closed state20673 := by
  apply closeTree state20673 [] cert20673
  · simp
  · decide
end E34C.Sorted34
