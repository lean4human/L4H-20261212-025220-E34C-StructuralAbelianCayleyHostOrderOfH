import Sorted35Compact34Bundle

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state20320 := stateFrom [28, 14, 1, 0] 17318289666 270549120
def cert20320 : SearchTree := .node [(6, .hole 0), (10, .node []), (15, .node []), (19, .node []), (20, .node []), (26, .node []), (29, .node [])]
theorem tree20320 : Closed state20320 := by
  apply closeTree state20320 [state20276] cert20320
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree20276
  · decide
def state20352 := stateFrom [29, 14, 1, 0] 17452507266 540065856
def cert20352 : SearchTree := .node [(16, .node []), (21, .node []), (27, .node []), (30, .node [])]
theorem tree20352 : Closed state20352 := by
  apply closeTree state20352 [] cert20352
  · simp
  · decide
def state20396 := stateFrom [30, 14, 1, 0] 17720942658 1076445216
def cert20396 : SearchTree := .node [(8, .node [(31, .node [(6, .node [])])]), (17, .node []), (21, .node []), (24, .node []), (31, .node [])]
theorem tree20396 : Closed state20396 := by
  apply closeTree state20396 [] cert20396
  · simp
  · decide
def state20426 := stateFrom [31, 14, 1, 0] 18257813538 2149990416
def cert20426 : SearchTree := .node [(9, .node []), (15, .node []), (19, .node []), (26, .node [])]
theorem tree20426 : Closed state20426 := by
  apply closeTree state20426 [] cert20426
  · simp
  · decide
def state20453 := stateFrom [32, 14, 1, 0] 19331555346 4297474056
def cert20453 : SearchTree := .node [(6, .node []), (10, .node []), (19, .node []), (27, .node []), (33, .node [])]
theorem tree20453 : Closed state20453 := by
  apply closeTree state20453 [] cert20453
  · simp
  · decide
def state20489 := stateFrom [33, 14, 1, 0] 21479038986 8592637956
def cert20489 : SearchTree := .node [(6, .node []), (11, .node []), (15, .node []), (20, .node []), (24, .node []), (27, .node [])]
theorem tree20489 : Closed state20489 := by
  apply closeTree state20489 [] cert20489
  · simp
  · decide
def state20490 := stateFrom [14, 1, 0] 17184071682 2113536
def cert20490 : SearchTree := .node [(16, .hole 0), (17, .node [(4, .node []), (15, .node []), (18, .node []), (27, .node []), (30, .node []), (33, .node [])]), (19, .hole 1), (20, .hole 2), (21, .hole 3), (23, .hole 4), (24, .hole 5), (26, .hole 6), (28, .hole 7), (29, .hole 8), (30, .hole 9), (31, .hole 10), (32, .hole 11), (33, .hole 12)]
theorem tree20490 : Closed state20490 := by
  apply closeTree state20490 [state19747, state19840, state19875, state19921, state20087, state20136, state20231, state20320, state20352, state20396, state20426, state20453, state20489] cert20490
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree19747
    · exact tree19840
    · exact tree19875
    · exact tree19921
    · exact tree20087
    · exact tree20136
    · exact tree20231
    · exact tree20320
    · exact tree20352
    · exact tree20396
    · exact tree20426
    · exact tree20453
    · exact tree20489
  · decide
def state20578 := stateFrom [17, 33, 32, 19, 15, 1, 0] 17186578434 15034056732
def cert20578 : SearchTree := .node [(3, .node []), (4, .node []), (30, .node [])]
theorem tree20578 : Closed state20578 := by
  apply closeTree state20578 [] cert20578
  · simp
  · decide
def state20594 := stateFrom [21, 33, 32, 19, 15, 1, 0] 17186578434 15596099676
def cert20594 : SearchTree := .node [(3, .node [(7, .node [(24, .node [])])]), (4, .node []), (7, .node [])]
theorem tree20594 : Closed state20594 := by
  apply closeTree state20594 [] cert20594
  · simp
  · decide
def state20598 := stateFrom [33, 32, 19, 15, 1, 0] 17186578434 15034056732
def cert20598 : SearchTree := .node [(13, .node [(27, .node [(30, .node [(9, .node [])])]), (30, .node [])]), (17, .hole 0), (21, .hole 1)]
theorem tree20598 : Closed state20598 := by
  apply closeTree state20598 [state20578, state20594] cert20598
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree20578
    · exact tree20594
  · decide
def state20599 := stateFrom [32, 19, 15, 1, 0] 17186578434 6444122136
def cert20599 : SearchTree := .node [(33, .hole 0)]
theorem tree20599 : Closed state20599 := by
  apply closeTree state20599 [state20598] cert20599
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree20598
  · decide
def state20601 := stateFrom [19, 15, 1, 0] 17182375938 2149154832
def cert20601 : SearchTree := .node [(5, .node []), (6, .node []), (16, .node []), (20, .node []), (29, .node []), (32, .hole 0), (33, .node [])]
theorem tree20601 : Closed state20601 := by
  apply closeTree state20601 [state20599] cert20601
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree20599
  · decide
def state20660 := stateFrom [33, 20, 15, 1, 0] 17187168258 13959725100
def cert20660 : SearchTree := .node []
theorem tree20660 : Closed state20660 := by
  apply closeTree state20660 [] cert20660
  · simp
  · decide
def state20661 := stateFrom [20, 15, 1, 0] 17182572546 1074823200
def cert20661 : SearchTree := .node [(3, .node []), (4, .node []), (6, .node []), (7, .node []), (13, .node []), (18, .node []), (29, .node []), (31, .node []), (33, .hole 0)]
theorem tree20661 : Closed state20661 := by
  apply closeTree state20661 [state20660] cert20661
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree20660
  · decide
def state20745 := stateFrom [18, 22, 15, 1, 0] 23624433690 274112640
def cert20745 : SearchTree := .node [(19, .node [(3, .node [(7, .node [])]), (34, .node [(30, .node [])])])]
theorem tree20745 : Closed state20745 := by
  apply closeTree state20745 [] cert20745
  · simp
  · decide
def state20749 := stateFrom [19, 22, 15, 1, 0] 23624433690 274702464
def cert20749 : SearchTree := .node []
theorem tree20749 : Closed state20749 := by
  apply closeTree state20749 [] cert20749
  · simp
  · decide
def state20754 := stateFrom [20, 22, 15, 1, 0] 26845659174 274309248
def cert20754 : SearchTree := .node []
theorem tree20754 : Closed state20754 := by
  apply closeTree state20754 [] cert20754
  · simp
  · decide
def state20760 := stateFrom [23, 22, 15, 1, 0] 17316200706 282112128
def cert20760 : SearchTree := .node []
theorem tree20760 : Closed state20760 := by
  apply closeTree state20760 [] cert20760
  · simp
  · decide
def state20762 := stateFrom [24, 22, 15, 1, 0] 25839026694 298891392
def cert20762 : SearchTree := .node []
theorem tree20762 : Closed state20762 := by
  apply closeTree state20762 [] cert20762
  · simp
  · decide
def state20764 := stateFrom [26, 22, 15, 1, 0] 19346245650 374384256
def cert20764 : SearchTree := .node []
theorem tree20764 : Closed state20764 := by
  apply closeTree state20764 [] cert20764
  · simp
  · decide
def state20768 := stateFrom [32, 22, 15, 1, 0] 17215931394 6716170392
def cert20768 : SearchTree := .node []
theorem tree20768 : Closed state20768 := by
  apply closeTree state20768 [] cert20768
  · simp
  · decide
def state20769 := stateFrom [33, 22, 15, 1, 0] 17199155202 13158621324
def cert20769 : SearchTree := .node []
theorem tree20769 : Closed state20769 := by
  apply closeTree state20769 [] cert20769
  · simp
  · decide
def state20770 := stateFrom [22, 15, 1, 0] 17181982722 273719424
def cert20770 : SearchTree := .node [(3, .node []), (4, .node []), (5, .node []), (10, .node []), (12, .node []), (13, .node []), (16, .node []), (17, .node []), (18, .hole 0), (19, .hole 1), (20, .hole 2), (23, .hole 3), (24, .hole 4), (26, .hole 5), (32, .hole 6), (33, .hole 7)]
theorem tree20770 : Closed state20770 := by
  apply closeTree state20770 [state20745, state20749, state20754, state20760, state20762, state20764, state20768, state20769] cert20770
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree20745
    · exact tree20749
    · exact tree20754
    · exact tree20760
    · exact tree20762
    · exact tree20764
    · exact tree20768
    · exact tree20769
  · decide
def state20801 := stateFrom [34, 16, 9, 23, 15, 1, 0] 17991491778 8852053764
def cert20801 : SearchTree := .node [(20, .node []), (27, .node [])]
theorem tree20801 : Closed state20801 := by
  apply closeTree state20801 [] cert20801
  · simp
  · decide
def state20802 := stateFrom [16, 9, 23, 15, 1, 0] 17991491778 211391232
def cert20802 : SearchTree := .node [(6, .node [(20, .node []), (27, .node [])]), (13, .node [(20, .node []), (27, .node [])]), (34, .hole 0)]
theorem tree20802 : Closed state20802 := by
  apply closeTree state20802 [state20801] cert20802
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree20801
  · decide
def state20808 := stateFrom [9, 23, 15, 1, 0] 17723056194 210801408
def cert20808 : SearchTree := .node [(16, .hole 0)]
theorem tree20808 : Closed state20808 := by
  apply closeTree state20808 [state20802] cert20808
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree20802
  · decide
def state20837 := stateFrom [23, 15, 1, 0] 17186185218 143692032
def cert20837 : SearchTree := .node [(6, .node []), (9, .hole 0), (10, .node []), (16, .node []), (19, .node []), (24, .node []), (28, .node []), (32, .node [])]
theorem tree20837 : Closed state20837 := by
  apply closeTree state20837 [state20808] cert20837
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree20808
  · decide
def state20876 := stateFrom [24, 15, 1, 0] 17190375426 84969984
def cert20876 : SearchTree := .node [(3, .node []), (10, .node []), (16, .node []), (27, .node []), (29, .node [])]
theorem tree20876 : Closed state20876 := by
  apply closeTree state20876 [] cert20876
  · simp
  · decide
end E34C.Sorted35

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state20909 := stateFrom [3, 25, 15, 1, 0] 17211357186 12919538700
def cert20909 : SearchTree := .node [(4, .node [(34, .node [(10, .node []), (33, .node [])])]), (26, .node [(34, .node [(10, .node []), (33, .node [])])])]
theorem tree20909 : Closed state20909 := by
  apply closeTree state20909 [] cert20909
  · simp
  · decide
def state20963 := stateFrom [18, 25, 15, 1, 0] 21762164874 35030016
def cert20963 : SearchTree := .node []
theorem tree20963 : Closed state20963 := by
  apply closeTree state20963 [] cert20963
  · simp
  · decide
def state20971 := stateFrom [20, 25, 15, 1, 0] 18272503842 35226624
def cert20971 : SearchTree := .node []
theorem tree20971 : Closed state20971 := by
  apply closeTree state20971 [] cert20971
  · simp
  · decide
def state20983 := stateFrom [26, 25, 15, 1, 0] 17198761986 101746176
def cert20983 : SearchTree := .node [(27, .node [])]
theorem tree20983 : Closed state20983 := by
  apply closeTree state20983 [] cert20983
  · simp
  · decide
def state20987 := stateFrom [27, 25, 15, 1, 0] 25797089286 235964160
def cert20987 : SearchTree := .node []
theorem tree20987 : Closed state20987 := by
  apply closeTree state20987 [] cert20987
  · simp
  · decide
def state20990 := stateFrom [29, 25, 15, 1, 0] 19346245650 839943360
def cert20990 : SearchTree := .node []
theorem tree20990 : Closed state20990 := by
  apply closeTree state20990 [] cert20990
  · simp
  · decide
def state20993 := stateFrom [32, 25, 15, 1, 0] 17467590786 6477087768
def cert20993 : SearchTree := .node []
theorem tree20993 : Closed state20993 := by
  apply closeTree state20993 [] cert20993
  · simp
  · decide
def state20995 := stateFrom [25, 15, 1, 0] 17198761986 34636800
def cert20995 : SearchTree := .node [(3, .hole 0), (4, .node [(26, .node [(34, .node [(10, .node []), (33, .node [])])]), (27, .node []), (32, .node [])]), (16, .node []), (18, .hole 1), (20, .hole 2), (26, .hole 3), (27, .hole 4), (29, .hole 5), (32, .hole 6)]
theorem tree20995 : Closed state20995 := by
  apply closeTree state20995 [state20909, state20963, state20971, state20983, state20987, state20990, state20993] cert20995
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree20909
    · exact tree20963
    · exact tree20971
    · exact tree20983
    · exact tree20987
    · exact tree20990
    · exact tree20993
  · decide
def state21051 := stateFrom [29, 26, 15, 1, 0] 21510505482 890276544
def cert21051 : SearchTree := .node []
theorem tree21051 : Closed state21051 := by
  apply closeTree state21051 [] cert21051
  · simp
  · decide
def state21053 := stateFrom [33, 26, 15, 1, 0] 17484366978 12969871884
def cert21053 : SearchTree := .node []
theorem tree21053 : Closed state21053 := by
  apply closeTree state21053 [] cert21053
  · simp
  · decide
def state21054 := stateFrom [26, 15, 1, 0] 17215538178 84969984
def cert21054 : SearchTree := .node [(3, .node [(16, .node [(34, .node [])])]), (5, .node []), (12, .node []), (16, .node []), (20, .node []), (27, .node []), (29, .hole 0), (33, .hole 1)]
theorem tree21054 : Closed state21054 := by
  apply closeTree state21054 [state21051, state21053] cert21054
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree21051
    · exact tree21053
  · decide
def state21091 := stateFrom [34, 28, 6, 27, 15, 1, 0] 17253294594 10613264868
def cert21091 : SearchTree := .node [(12, .node []), (33, .node [])]
theorem tree21091 : Closed state21091 := by
  apply closeTree state21091 [] cert21091
  · simp
  · decide
def state21092 := stateFrom [28, 6, 27, 15, 1, 0] 17253294594 2022740448
def cert21092 : SearchTree := .node [(9, .node [(8, .node [(31, .node [])]), (30, .node []), (31, .node [])]), (21, .node [(8, .node [])]), (34, .hole 0)]
theorem tree21092 : Closed state21092 := by
  apply closeTree state21092 [state21091] cert21092
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree21091
  · decide
def state21093 := stateFrom [6, 27, 15, 1, 0] 17249092098 1754304864
def cert21093 : SearchTree := .node [(28, .hole 0)]
theorem tree21093 : Closed state21093 := by
  apply closeTree state21093 [state21092] cert21093
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree21092
  · decide
def state21119 := stateFrom [27, 15, 1, 0] 17249092098 143692032
def cert21119 : SearchTree := .node [(6, .hole 0), (13, .node []), (18, .node []), (24, .node []), (28, .node []), (29, .node [])]
theorem tree21119 : Closed state21119 := by
  apply closeTree state21119 [state21093] cert21119
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree21093
  · decide
def state21164 := stateFrom [28, 15, 1, 0] 17316200706 273719424
def cert21164 : SearchTree := .node [(7, .node []), (16, .node []), (20, .node []), (23, .node []), (29, .node [])]
theorem tree21164 : Closed state21164 := by
  apply closeTree state21164 [] cert21164
  · simp
  · decide
def state21203 := stateFrom [28, 16, 9, 30, 15, 1, 0] 17987289282 9879270180
def cert21203 : SearchTree := .node [(27, .node [])]
theorem tree21203 : Closed state21203 := by
  apply closeTree state21203 [] cert21203
  · simp
  · decide
def state21215 := stateFrom [34, 16, 9, 30, 15, 1, 0] 17987289282 12048107316
def cert21215 : SearchTree := .node [(13, .node []), (20, .node []), (27, .node [])]
theorem tree21215 : Closed state21215 := by
  apply closeTree state21215 [] cert21215
  · simp
  · decide
def state21216 := stateFrom [16, 9, 30, 15, 1, 0] 17987289282 1276740384
def cert21216 : SearchTree := .node [(6, .node [(13, .node []), (20, .node []), (27, .node [])]), (13, .node [(20, .node []), (27, .node [])]), (28, .hole 0), (34, .hole 1)]
theorem tree21216 : Closed state21216 := by
  apply closeTree state21216 [state21203, state21215] cert21216
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree21203
    · exact tree21215
  · decide
def state21223 := stateFrom [9, 30, 15, 1, 0] 17718853698 1276150560
def cert21223 : SearchTree := .node [(16, .hole 0)]
theorem tree21223 : Closed state21223 := by
  apply closeTree state21223 [state21216] cert21223
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree21216
  · decide
def state21261 := stateFrom [34, 23, 16, 30, 15, 1, 0] 18121507266 11842598964
def cert21261 : SearchTree := .node [(13, .node []), (20, .node [])]
theorem tree21261 : Closed state21261 := by
  apply closeTree state21261 [] cert21261
  · simp
  · decide
def state21262 := stateFrom [23, 16, 30, 15, 1, 0] 18121507266 1088008224
def cert21262 : SearchTree := .node [(6, .node [(13, .node []), (20, .node [])]), (27, .node [(13, .node []), (20, .node [])]), (34, .hole 0)]
theorem tree21262 : Closed state21262 := by
  apply closeTree state21262 [state21261] cert21262
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree21261
  · decide
def state21266 := stateFrom [16, 30, 15, 1, 0] 17718853698 1075413024
def cert21266 : SearchTree := .node [(23, .hole 0)]
theorem tree21266 : Closed state21266 := by
  apply closeTree state21266 [state21262] cert21266
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree21262
  · decide
def state21291 := stateFrom [30, 15, 1, 0] 17718853698 1074823200
def cert21291 : SearchTree := .node [(5, .node []), (9, .hole 0), (16, .hole 1), (18, .node []), (23, .node []), (24, .node []), (27, .node []), (28, .node []), (31, .node [])]
theorem tree21291 : Closed state21291 := by
  apply closeTree state21291 [state21223, state21266] cert21291
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree21223
    · exact tree21266
  · decide
def state21325 := stateFrom [31, 15, 1, 0] 18255724578 2149154832
def cert21325 : SearchTree := .node [(10, .node []), (17, .node []), (20, .node []), (26, .node []), (29, .node []), (32, .node [])]
theorem tree21325 : Closed state21325 := by
  apply closeTree state21325 [] cert21325
  · simp
  · decide
def state21350 := stateFrom [32, 15, 1, 0] 19329466386 4296441864
def cert21350 : SearchTree := .node [(11, .node []), (13, .node []), (19, .node []), (28, .node [])]
theorem tree21350 : Closed state21350 := by
  apply closeTree state21350 [] cert21350
  · simp
  · decide
def state21377 := stateFrom [33, 15, 1, 0] 21476950026 8591409156
def cert21377 : SearchTree := .node [(12, .node []), (19, .node []), (24, .node []), (29, .node [])]
theorem tree21377 : Closed state21377 := by
  apply closeTree state21377 [] cert21377
  · simp
  · decide
def state21378 := stateFrom [15, 1, 0] 17181982722 1081344
def cert21378 : SearchTree := .node [(17, .node [(3, .node []), (18, .node []), (31, .node [])]), (19, .hole 0), (20, .hole 1), (22, .hole 2), (23, .hole 3), (24, .hole 4), (25, .hole 5), (26, .hole 6), (27, .hole 7), (28, .hole 8), (30, .hole 9), (31, .hole 10), (32, .hole 11), (33, .hole 12)]
theorem tree21378 : Closed state21378 := by
  apply closeTree state21378 [state20601, state20661, state20770, state20837, state20876, state20995, state21054, state21119, state21164, state21291, state21325, state21350, state21377] cert21378
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree20601
    · exact tree20661
    · exact tree20770
    · exact tree20837
    · exact tree20876
    · exact tree20995
    · exact tree21054
    · exact tree21119
    · exact tree21164
    · exact tree21291
    · exact tree21325
    · exact tree21350
    · exact tree21377
  · decide
def state21494 := stateFrom [14, 34, 31, 6, 21, 16, 1, 0] 17214505986 17052951036
def cert21494 : SearchTree := .node [(19, .node [(4, .node [(29, .node [])]), (29, .node [])]), (33, .node [])]
theorem tree21494 : Closed state21494 := by
  apply closeTree state21494 [] cert21494
  · simp
  · decide
def state21501 := stateFrom [19, 34, 31, 6, 21, 16, 1, 0] 17214505986 16927125756
def cert21501 : SearchTree := .node [(24, .node [(4, .node [])]), (33, .node [])]
theorem tree21501 : Closed state21501 := by
  apply closeTree state21501 [] cert21501
  · simp
  · decide
def state21506 := stateFrom [33, 34, 31, 6, 21, 16, 1, 0] 17214505986 17061343740
def cert21506 : SearchTree := .node []
theorem tree21506 : Closed state21506 := by
  apply closeTree state21506 [] cert21506
  · simp
  · decide
end E34C.Sorted35
