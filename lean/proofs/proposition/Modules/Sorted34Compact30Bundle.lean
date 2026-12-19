import Sorted34Compact28Bundle

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state17988 := stateFrom [21, 16, 1, 0] 8591556610 539303968
def cert17988 : SearchTree := .node [(6, .node [(30, .node [(19, .node []), (24, .node [])]), (31, .node [(24, .node [(23, .node [])])])]), (7, .hole 0), (17, .node []), (18, .hole 1), (22, .hole 2), (30, .hole 3), (31, .hole 4)]
theorem tree17988 : Closed state17988 := by
  apply closeTree state17988 [state17952, state17966, state17971, state17986, state17987] cert17988
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree17952
    · exact tree17966
    · exact tree17971
    · exact tree17986
    · exact tree17987
  · decide
def state18043 := stateFrom [22, 16, 1, 0] 8592596994 272961600
def cert18043 : SearchTree := .node [(3, .node []), (7, .node []), (9, .node [(23, .node []), (29, .node [(27, .node [])])]), (23, .node []), (29, .node [])]
theorem tree18043 : Closed state18043 := by
  apply closeTree state18043 [] cert18043
  · simp
  · decide
def state18069 := stateFrom [23, 16, 1, 0] 8594690050 142936192
def cert18069 : SearchTree := .node [(4, .node []), (17, .node []), (24, .node []), (31, .node [])]
theorem tree18069 : Closed state18069 := by
  apply closeTree state18069 [] cert18069
  · simp
  · decide
def state18106 := stateFrom [24, 16, 1, 0] 8598882306 84215040
def cert18106 : SearchTree := .node [(5, .node []), (9, .node []), (13, .node []), (17, .node []), (28, .node []), (31, .node [])]
theorem tree18106 : Closed state18106 := by
  apply closeTree state18106 [] cert18106
  · simp
  · decide
def state18147 := stateFrom [6, 25, 16, 1, 0] 8607269890 839189088
def cert18147 : SearchTree := .node [(26, .node [(14, .node [(13, .node []), (28, .node []), (29, .node [])]), (19, .node [(9, .node []), (29, .node [])])])]
theorem tree18147 : Closed state18147 := by
  apply closeTree state18147 [] cert18147
  · simp
  · decide
def state18182 := stateFrom [25, 16, 1, 0] 8607269890 33882624
def cert18182 : SearchTree := .node [(5, .node []), (6, .hole 0), (17, .node []), (21, .node [(26, .node [])]), (26, .node []), (31, .node [])]
theorem tree18182 : Closed state18182 := by
  apply closeTree state18182 [state18147] cert18182
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree18147
  · decide
def state18227 := stateFrom [31, 26, 16, 1, 0] 9160917538 3305440536
def cert18227 : SearchTree := .node []
theorem tree18227 : Closed state18227 := by
  apply closeTree state18227 [] cert18227
  · simp
  · decide
def state18228 := stateFrom [26, 16, 1, 0] 8624046594 84215040
def cert18228 : SearchTree := .node [(7, .node []), (11, .node [(31, .node [(5, .node [(24, .node [])])])]), (17, .node []), (21, .node []), (27, .node []), (31, .hole 0)]
theorem tree18228 : Closed state18228 := by
  apply closeTree state18228 [state18227] cert18228
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree18227
  · decide
def state18263 := stateFrom [27, 16, 1, 0] 8657600770 142936192
def cert18263 : SearchTree := .node [(12, .node []), (17, .node []), (18, .node []), (24, .node []), (28, .node [])]
theorem tree18263 : Closed state18263 := by
  apply closeTree state18263 [] cert18263
  · simp
  · decide
def state18297 := stateFrom [28, 16, 1, 0] 8724709506 272961600
def cert18297 : SearchTree := .node [(5, .node []), (9, .node [(29, .node [])]), (21, .node []), (29, .node [])]
theorem tree18297 : Closed state18297 := by
  apply closeTree state18297 [] cert18297
  · simp
  · decide
def state18341 := stateFrom [10, 29, 16, 1, 0] 8858927170 589637152
def cert18341 : SearchTree := .node [(30, .node [(6, .node [(5, .node []), (26, .node [])]), (19, .node [(5, .node [])])])]
theorem tree18341 : Closed state18341 := by
  apply closeTree state18341 [] cert18341
  · simp
  · decide
def state18377 := stateFrom [30, 29, 16, 1, 0] 8859992130 1613045808
def cert18377 : SearchTree := .node []
theorem tree18377 : Closed state18377 := by
  apply closeTree state18377 [] cert18377
  · simp
  · decide
def state18378 := stateFrom [31, 29, 16, 1, 0] 13153894470 3760529464
def cert18378 : SearchTree := .node []
theorem tree18378 : Closed state18378 := by
  apply closeTree state18378 [] cert18378
  · simp
  · decide
def state18379 := stateFrom [29, 16, 1, 0] 8858927170 539303968
def cert18379 : SearchTree := .node [(9, .node [(23, .node [])]), (10, .hole 0), (14, .node []), (17, .node []), (22, .node [(23, .node [(27, .node [])])]), (23, .node []), (30, .hole 1), (31, .hole 2)]
theorem tree18379 : Closed state18379 := by
  apply closeTree state18379 [state18341, state18377, state18378] cert18379
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree18341
    · exact tree18377
    · exact tree18378
  · decide
def state18419 := stateFrom [30, 16, 1, 0] 9127362594 1075134480
def cert18419 : SearchTree := .node [(11, .node []), (17, .node []), (21, .node [(31, .node [(24, .node [(14, .node [])])])]), (31, .node [])]
theorem tree18419 : Closed state18419 := by
  apply closeTree state18419 [] cert18419
  · simp
  · decide
def state18463 := stateFrom [17, 13, 32, 16, 1, 0] 11811717146 4301729796
def cert18463 : SearchTree := .node [(3, .node [(6, .node [(22, .node [])]), (7, .node []), (22, .node [])]), (30, .node [(11, .node []), (27, .node [])])]
theorem tree18463 : Closed state18463 := by
  apply closeTree state18463 [] cert18463
  · simp
  · decide
def state18468 := stateFrom [13, 32, 16, 1, 0] 10737975306 4301598724
def cert18468 : SearchTree := .node [(17, .hole 0)]
theorem tree18468 : Closed state18468 := by
  apply closeTree state18468 [state18463] cert18468
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree18463
  · decide
def state18486 := stateFrom [32, 16, 1, 0] 10737975306 4295294980
def cert18486 : SearchTree := .node [(7, .node []), (10, .node []), (13, .hole 0), (17, .node []), (24, .node []), (29, .node [])]
theorem tree18486 : Closed state18486 := by
  apply closeTree state18486 [state18468] cert18486
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree18468
  · decide
def state18487 := stateFrom [16, 1, 0] 8590491650 327680
def cert18487 : SearchTree := .node [(18, .node [(3, .node []), (4, .node []), (21, .node []), (31, .node [])]), (20, .hole 0), (21, .hole 1), (22, .hole 2), (23, .hole 3), (24, .hole 4), (25, .hole 5), (26, .hole 6), (27, .hole 7), (28, .hole 8), (29, .hole 9), (30, .hole 10), (32, .hole 11)]
theorem tree18487 : Closed state18487 := by
  apply closeTree state18487 [state17909, state17988, state18043, state18069, state18106, state18182, state18228, state18263, state18297, state18379, state18419, state18486] cert18487
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree17909
    · exact tree17988
    · exact tree18043
    · exact tree18069
    · exact tree18106
    · exact tree18182
    · exact tree18228
    · exact tree18263
    · exact tree18297
    · exact tree18379
    · exact tree18419
    · exact tree18486
  · decide
def state18554 := stateFrom [22, 19, 17, 1, 0] 11274616874 4301959172
def cert18554 : SearchTree := .node []
theorem tree18554 : Closed state18554 := by
  apply closeTree state18554 [] cert18554
  · simp
  · decide
def state18558 := stateFrom [25, 19, 17, 1, 0] 8925806914 4345988612
def cert18558 : SearchTree := .node []
theorem tree18558 : Closed state18558 := by
  apply closeTree state18558 [] cert18558
  · simp
  · decide
def state18560 := stateFrom [28, 19, 17, 1, 0] 8632207874 4698308804
def cert18560 : SearchTree := .node []
theorem tree18560 : Closed state18560 := by
  apply closeTree state18560 [] cert18560
  · simp
  · decide
def state18562 := stateFrom [29, 19, 17, 1, 0] 8611238914 5100961892
def cert18562 : SearchTree := .node []
theorem tree18562 : Closed state18562 := by
  apply closeTree state18562 [] cert18562
  · simp
  · decide
def state18564 := stateFrom [31, 19, 17, 1, 0] 8595525634 7516880924
def cert18564 : SearchTree := .node []
theorem tree18564 : Closed state18564 := by
  apply closeTree state18564 [] cert18564
  · simp
  · decide
end E34C.Sorted34

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state18565 := stateFrom [19, 17, 1, 0] 8590262274 4295655428
def cert18565 : SearchTree := .node [(3, .node []), (5, .node []), (7, .node []), (8, .node []), (11, .node []), (12, .node []), (14, .node []), (20, .node []), (22, .hole 0), (25, .hole 1), (28, .hole 2), (29, .hole 3), (31, .hole 4)]
theorem tree18565 : Closed state18565 := by
  apply closeTree state18565 [state18554, state18558, state18560, state18562, state18564] cert18565
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree18554
    · exact tree18558
    · exact tree18560
    · exact tree18562
    · exact tree18564
  · decide
def state18639 := stateFrom [21, 17, 1, 0] 8591327234 1075978256
def cert18639 : SearchTree := .node [(3, .node []), (5, .node []), (7, .node []), (22, .node []), (31, .node [])]
theorem tree18639 : Closed state18639 := by
  apply closeTree state18639 [] cert18639
  · simp
  · decide
def state18681 := stateFrom [22, 17, 1, 0] 8592367618 541200416
def cert18681 : SearchTree := .node [(3, .node []), (4, .node []), (6, .node []), (20, .node []), (23, .node []), (30, .node [])]
theorem tree18681 : Closed state18681 := by
  apply closeTree state18681 [] cert18681
  · simp
  · decide
def state18728 := stateFrom [23, 17, 1, 0] 8594460674 276957248
def cert18728 : SearchTree := .node [(3, .node []), (5, .node []), (7, .node []), (20, .node []), (24, .node [])]
theorem tree18728 : Closed state18728 := by
  apply closeTree state18728 [] cert18728
  · simp
  · decide
def state18760 := stateFrom [24, 17, 1, 0] 8598652930 151127168
def cert18760 : SearchTree := .node [(6, .node []), (8, .node []), (13, .node []), (25, .node [])]
theorem tree18760 : Closed state18760 := by
  apply closeTree state18760 [] cert18760
  · simp
  · decide
def state18791 := stateFrom [25, 17, 1, 0] 8607040514 100795136
def cert18791 : SearchTree := .node [(7, .node []), (15, .node []), (27, .node [])]
theorem tree18791 : Closed state18791 := by
  apply closeTree state18791 [] cert18791
  · simp
  · decide
def state18825 := stateFrom [27, 17, 1, 0] 8657371394 151127168
def cert18825 : SearchTree := .node [(5, .node []), (11, .node []), (22, .node []), (25, .node []), (28, .node [])]
theorem tree18825 : Closed state18825 := by
  apply closeTree state18825 [] cert18825
  · simp
  · decide
def state18854 := stateFrom [28, 17, 1, 0] 8724480130 276957248
def cert18854 : SearchTree := .node [(10, .node []), (12, .node []), (29, .node [])]
theorem tree18854 : Closed state18854 := by
  apply closeTree state18854 [] cert18854
  · simp
  · decide
def state18888 := stateFrom [29, 17, 1, 0] 8858697794 541200416
def cert18888 : SearchTree := .node [(11, .node []), (13, .node []), (14, .node []), (23, .node []), (30, .node []), (31, .node [])]
theorem tree18888 : Closed state18888 := by
  apply closeTree state18888 [] cert18888
  · simp
  · decide
def state18925 := stateFrom [30, 17, 1, 0] 9127133218 1075978256
def cert18925 : SearchTree := .node [(7, .node []), (12, .node []), (14, .node []), (22, .node []), (24, .node []), (25, .node []), (31, .node [])]
theorem tree18925 : Closed state18925 := by
  apply closeTree state18925 [] cert18925
  · simp
  · decide
def state18976 := stateFrom [13, 31, 17, 1, 0] 9664004114 2154983432
def cert18976 : SearchTree := .node [(15, .node [(4, .node [(20, .node [])])]), (32, .node [(4, .node [(3, .node [(23, .node [])]), (23, .node [])])])]
theorem tree18976 : Closed state18976 := by
  apply closeTree state18976 [] cert18976
  · simp
  · decide
def state18996 := stateFrom [31, 17, 1, 0] 9664004114 2148679688
def cert18996 : SearchTree := .node [(7, .node []), (13, .hole 0), (15, .node []), (21, .node []), (32, .node [])]
theorem tree18996 : Closed state18996 := by
  apply closeTree state18996 [state18976] cert18996
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree18976
  · decide
def state19024 := stateFrom [32, 17, 1, 0] 10737745930 4295655428
def cert19024 : SearchTree := .node [(14, .node []), (20, .node []), (29, .node [])]
theorem tree19024 : Closed state19024 := by
  apply closeTree state19024 [] cert19024
  · simp
  · decide
def state19025 := stateFrom [17, 1, 0] 8590262274 131072
def cert19025 : SearchTree := .node [(19, .hole 0), (20, .node [(4, .node []), (5, .node []), (21, .node []), (22, .node []), (32, .node [])]), (21, .hole 1), (22, .hole 2), (23, .hole 3), (24, .hole 4), (25, .hole 5), (27, .hole 6), (28, .hole 7), (29, .hole 8), (30, .hole 9), (31, .hole 10), (32, .hole 11)]
theorem tree19025 : Closed state19025 := by
  apply closeTree state19025 [state18565, state18639, state18681, state18728, state18760, state18791, state18825, state18854, state18888, state18925, state18996, state19024] cert19025
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree18565
    · exact tree18639
    · exact tree18681
    · exact tree18728
    · exact tree18760
    · exact tree18791
    · exact tree18825
    · exact tree18854
    · exact tree18888
    · exact tree18925
    · exact tree18996
    · exact tree19024
  · decide
def state19110 := stateFrom [21, 18, 1, 0] 8591130626 2149916680
def cert19110 : SearchTree := .node [(4, .node []), (7, .node []), (16, .node []), (19, .node []), (22, .node []), (25, .node []), (32, .node [])]
theorem tree19110 : Closed state19110 := by
  apply closeTree state19110 [] cert19110
  · simp
  · decide
def state19170 := stateFrom [19, 22, 18, 1, 0] 10739654666 1078824976
def cert19170 : SearchTree := .node [(20, .node [])]
theorem tree19170 : Closed state19170 := by
  apply closeTree state19170 [] cert19170
  · simp
  · decide
def state19175 := stateFrom [20, 22, 18, 1, 0] 12887138310 1079889936
def cert19175 : SearchTree := .node []
theorem tree19175 : Closed state19175 := by
  apply closeTree state19175 [] cert19175
  · simp
  · decide
def state19180 := stateFrom [23, 22, 18, 1, 0] 9129041954 1086658576
def cert19180 : SearchTree := .node []
theorem tree19180 : Closed state19180 := by
  apply closeTree state19180 [] cert19180
  · simp
  · decide
def state19184 := stateFrom [27, 22, 18, 1, 0] 9162596898 1279594896
def cert19184 : SearchTree := .node []
theorem tree19184 : Closed state19184 := by
  apply closeTree state19184 [] cert19184
  · simp
  · decide
def state19187 := stateFrom [31, 22, 18, 1, 0] 8625725954 3225751576
def cert19187 : SearchTree := .node []
theorem tree19187 : Closed state19187 := by
  apply closeTree state19187 [] cert19187
  · simp
  · decide
def state19188 := stateFrom [32, 22, 18, 1, 0] 8610014210 7520718876
def cert19188 : SearchTree := .node []
theorem tree19188 : Closed state19188 := by
  apply closeTree state19188 [] cert19188
  · simp
  · decide
def state19189 := stateFrom [22, 18, 1, 0] 8592171010 1078267920
def cert19189 : SearchTree := .node [(3, .node []), (5, .node [(19, .node [(3, .node [(24, .node [])])]), (31, .node [(8, .node []), (25, .node [])])]), (19, .hole 0), (20, .hole 1), (23, .hole 2), (27, .hole 3), (31, .hole 4), (32, .hole 5)]
theorem tree19189 : Closed state19189 := by
  apply closeTree state19189 [state19170, state19175, state19180, state19184, state19187, state19188] cert19189
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree19170
    · exact tree19175
    · exact tree19180
    · exact tree19184
    · exact tree19187
    · exact tree19188
  · decide
def state19257 := stateFrom [21, 23, 18, 1, 0] 15036715022 548759584
def cert19257 : SearchTree := .node []
theorem tree19257 : Closed state19257 := by
  apply closeTree state19257 [] cert19257
  · simp
  · decide
def state19268 := stateFrom [24, 23, 18, 1, 0] 8862699586 562367520
def cert19268 : SearchTree := .node [(30, .node [])]
theorem tree19268 : Closed state19268 := by
  apply closeTree state19268 [] cert19268
  · simp
  · decide
def state19270 := stateFrom [25, 23, 18, 1, 0] 13023449222 595922464
def cert19270 : SearchTree := .node []
theorem tree19270 : Closed state19270 := by
  apply closeTree state19270 [] cert19270
  · simp
  · decide
def state19273 := stateFrom [30, 23, 18, 1, 0] 8728481922 1619331120
def cert19273 : SearchTree := .node []
theorem tree19273 : Closed state19273 := by
  apply closeTree state19273 [] cert19273
  · simp
  · decide
def state19275 := stateFrom [31, 23, 18, 1, 0] 8663478530 3766814776
def cert19275 : SearchTree := .node []
theorem tree19275 : Closed state19275 := by
  apply closeTree state19275 [] cert19275
  · simp
  · decide
def state19277 := stateFrom [23, 18, 1, 0] 8594264066 545589280
def cert19277 : SearchTree := .node [(3, .node []), (6, .node []), (10, .node [(31, .node [])]), (11, .node []), (14, .node []), (19, .node []), (20, .node []), (21, .hole 0), (24, .hole 1), (25, .hole 2), (30, .hole 3), (31, .hole 4)]
theorem tree19277 : Closed state19277 := by
  apply closeTree state19277 [state19257, state19268, state19270, state19273, state19275] cert19277
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree19257
    · exact tree19268
    · exact tree19270
    · exact tree19273
    · exact tree19275
  · decide
end E34C.Sorted34
