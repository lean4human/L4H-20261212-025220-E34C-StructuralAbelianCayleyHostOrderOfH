import Sorted33Compact8Bundle

namespace E34C.Sorted33
set_option maxRecDepth 10000
def state5880 := stateFrom [5, 1, 0] 4831838226 268435488
def cert5880 : SearchTree := .node [(7, .node [(8, .node [(11, .node [(27, .node []), (29, .node [(26, .node [])])])]), (11, .node []), (13, .node [])]), (8, .hole 0), (10, .hole 1), (11, .hole 2), (12, .hole 3), (13, .hole 4), (14, .hole 5), (15, .hole 6), (16, .hole 7), (18, .hole 8), (19, .hole 9), (20, .hole 10), (21, .hole 11), (22, .hole 12), (23, .hole 13), (24, .hole 14), (25, .hole 15), (26, .hole 16), (27, .hole 17), (28, .hole 18), (30, .hole 19), (31, .hole 20)]
theorem tree5880 : Closed state5880 := by
  apply closeTree state5880 [state5120, state5192, state5237, state5286, state5323, state5353, state5379, state5402, state5428, state5496, state5529, state5546, state5568, state5594, state5637, state5672, state5698, state5720, state5742, state5838, state5879] cert5880
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree5120
    · exact tree5192
    · exact tree5237
    · exact tree5286
    · exact tree5323
    · exact tree5353
    · exact tree5379
    · exact tree5402
    · exact tree5428
    · exact tree5496
    · exact tree5529
    · exact tree5546
    · exact tree5568
    · exact tree5594
    · exact tree5637
    · exact tree5672
    · exact tree5698
    · exact tree5720
    · exact tree5742
    · exact tree5838
    · exact tree5879
  · decide
def state5955 := stateFrom [9, 6, 1, 0] 4596957474 1224737352
def cert5955 : SearchTree := .node [(4, .node []), (7, .node []), (10, .node [(14, .node [])]), (11, .node []), (14, .node []), (31, .node [])]
theorem tree5955 : Closed state5955 := by
  apply closeTree state5955 [] cert5955
  · simp
  · decide
def state6008 := stateFrom [10, 6, 1, 0] 4580180514 679478352
def cert6008 : SearchTree := .node [(7, .node [(8, .node [])]), (8, .node []), (11, .node []), (15, .node []), (19, .node []), (30, .node [])]
theorem tree6008 : Closed state6008 := by
  apply closeTree state6008 [] cert6008
  · simp
  · decide
def state6059 := stateFrom [13, 12, 6, 1, 0] 4634708130 137375808
def cert6059 : SearchTree := .node []
theorem tree6059 : Closed state6059 := by
  apply closeTree state6059 [] cert6059
  · simp
  · decide
def state6068 := stateFrom [17, 12, 6, 1, 0] 4567599138 136515648
def cert6068 : SearchTree := .node []
theorem tree6068 : Closed state6068 := by
  apply closeTree state6068 [] cert6068
  · simp
  · decide
def state6075 := stateFrom [12, 6, 1, 0] 4567599138 136319040
def cert6075 : SearchTree := .node [(7, .node [(17, .node [(10, .node [(21, .node [])]), (32, .node [(21, .node [])])])]), (8, .node []), (9, .node []), (13, .hole 0), (17, .hole 1)]
theorem tree6075 : Closed state6075 := by
  apply closeTree state6075 [state6059, state6068] cert6075
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree6059
    · exact tree6068
  · decide
def state6138 := stateFrom [26, 14, 6, 1, 0] 4566560802 235422144
def cert6138 : SearchTree := .node [(27, .node [(12, .node [(17, .node []), (24, .node [])]), (20, .node [(8, .node [])])])]
theorem tree6138 : Closed state6138 := by
  apply closeTree state6138 [] cert6138
  · simp
  · decide
def state6141 := stateFrom [14, 6, 1, 0] 4564459554 168313152
def cert6141 : SearchTree := .node [(10, .node []), (19, .node []), (26, .hole 0), (27, .node [])]
theorem tree6141 : Closed state6141 := by
  apply closeTree state6141 [state6138] cert6141
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6138
  · decide
def state6176 := stateFrom [11, 10, 15, 6, 1, 0] 5100814386 163876416
def cert6176 : SearchTree := .node [(4, .node [(3, .node []), (8, .node []), (18, .node []), (23, .node [])]), (28, .node [(23, .node []), (27, .node [])])]
theorem tree6176 : Closed state6176 := by
  apply closeTree state6176 [] cert6176
  · simp
  · decide
def state6184 := stateFrom [10, 15, 6, 1, 0] 5100814386 159680064
def cert6184 : SearchTree := .node [(11, .hole 0)]
theorem tree6184 : Closed state6184 := by
  apply closeTree state6184 [state6176] cert6184
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6176
  · decide
def state6207 := stateFrom [15, 6, 1, 0] 4563943458 151290432
def cert6207 : SearchTree := .node [(7, .node []), (10, .hole 0), (11, .node []), (16, .node []), (25, .node [])]
theorem tree6207 : Closed state6207 := by
  apply closeTree state6207 [state6184] cert6207
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6184
  · decide
def state6238 := stateFrom [16, 6, 1, 0] 4563697698 142804032
def cert6238 : SearchTree := .node [(7, .node []), (11, .node []), (17, .node []), (21, .node []), (24, .node []), (30, .node [])]
theorem tree6238 : Closed state6238 := by
  apply closeTree state6238 [] cert6238
  · simp
  · decide
def state6279 := stateFrom [18, 6, 1, 0] 4563599394 136613952
def cert6279 : SearchTree := .node [(7, .node []), (11, .node []), (13, .node []), (19, .node []), (22, .node [(23, .node [])]), (23, .node [])]
theorem tree6279 : Closed state6279 := by
  apply closeTree state6279 [] cert6279
  · simp
  · decide
def state6301 := stateFrom [19, 6, 1, 0] 4563697698 135815232
def cert6301 : SearchTree := .node [(4, .node []), (24, .node [])]
theorem tree6301 : Closed state6301 := by
  apply closeTree state6301 [] cert6301
  · simp
  · decide
def state6347 := stateFrom [21, 6, 1, 0] 4564459554 136613952
def cert6347 : SearchTree := .node [(7, .node [(26, .node [(28, .node [(9, .node [])]), (32, .node [(18, .node [])])])]), (22, .node []), (26, .node [])]
theorem tree6347 : Closed state6347 := by
  apply closeTree state6347 [] cert6347
  · simp
  · decide
def state6368 := stateFrom [22, 6, 1, 0] 4565504034 138610752
def cert6368 : SearchTree := .node [(18, .node []), (27, .node [])]
theorem tree6368 : Closed state6368 := by
  apply closeTree state6368 [] cert6368
  · simp
  · decide
def state6393 := stateFrom [23, 6, 1, 0] 4567599138 142804032
def cert6393 : SearchTree := .node [(18, .node []), (24, .node [])]
theorem tree6393 : Closed state6393 := by
  apply closeTree state6393 [] cert6393
  · simp
  · decide
def state6423 := stateFrom [24, 6, 1, 0] 4571792418 151290432
def cert6423 : SearchTree := .node [(7, .node []), (14, .node []), (16, .node []), (19, .node []), (25, .node [])]
theorem tree6423 : Closed state6423 := by
  apply closeTree state6423 [] cert6423
  · simp
  · decide
def state6453 := stateFrom [16, 15, 25, 6, 1, 0] 4588570146 168804672
def cert6453 : SearchTree := .node [(9, .node [(19, .node [])]), (23, .node [(22, .node [])]), (28, .node [(18, .node []), (19, .node []), (27, .node [])])]
theorem tree6453 : Closed state6453 := by
  apply closeTree state6453 [] cert6453
  · simp
  · decide
def state6458 := stateFrom [15, 25, 6, 1, 0] 4588570146 168608064
def cert6458 : SearchTree := .node [(16, .hole 0)]
theorem tree6458 : Closed state6458 := by
  apply closeTree state6458 [state6453] cert6458
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6453
  · decide
def state6470 := stateFrom [25, 6, 1, 0] 4580180514 168313152
def cert6470 : SearchTree := .node [(15, .hole 0), (16, .node []), (30, .node [])]
theorem tree6470 : Closed state6470 := by
  apply closeTree state6470 [state6458] cert6470
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6458
  · decide
def state6503 := stateFrom [26, 6, 1, 0] 4596957474 202383552
def cert6503 : SearchTree := .node [(7, .node []), (14, .node []), (27, .node []), (31, .node [])]
theorem tree6503 : Closed state6503 := by
  apply closeTree state6503 [] cert6503
  · simp
  · decide
def state6531 := stateFrom [27, 6, 1, 0] 4630511778 136319040
def cert6531 : SearchTree := .node [(11, .node []), (13, .node []), (22, .node [])]
theorem tree6531 : Closed state6531 := by
  apply closeTree state6531 [] cert6531
  · simp
  · decide
def state6588 := stateFrom [17, 29, 6, 1, 0] 4569700386 679674960
def cert6588 : SearchTree := .node [(18, .node [])]
theorem tree6588 : Closed state6588 := by
  apply closeTree state6588 [] cert6588
  · simp
  · decide
def state6591 := stateFrom [18, 29, 6, 1, 0] 4569700386 679969872
def cert6591 : SearchTree := .node []
theorem tree6591 : Closed state6591 := by
  apply closeTree state6591 [] cert6591
  · simp
  · decide
def state6595 := stateFrom [22, 29, 6, 1, 0] 4630708386 685775952
def cert6595 : SearchTree := .node []
theorem tree6595 : Closed state6595 := by
  apply closeTree state6595 [] cert6595
  · simp
  · decide
def state6598 := stateFrom [24, 29, 6, 1, 0] 4563697698 696256080
def cert6598 : SearchTree := .node []
theorem tree6598 : Closed state6598 := by
  apply closeTree state6598 [] cert6598
  · simp
  · decide
end E34C.Sorted33

namespace E34C.Sorted33
set_option maxRecDepth 10000
def state6601 := stateFrom [30, 29, 6, 1, 0] 4580180514 1753220184
def cert6601 : SearchTree := .node []
theorem tree6601 : Closed state6601 := by
  apply closeTree state6601 [] cert6601
  · simp
  · decide
def state6602 := stateFrom [29, 6, 1, 0] 4563402786 679478352
def cert6602 : SearchTree := .node [(4, .node []), (7, .node [(18, .node [(32, .node [(10, .node [])])])]), (11, .node [(30, .node [])]), (13, .node []), (17, .hole 0), (18, .hole 1), (22, .hole 2), (24, .hole 3), (30, .hole 4)]
theorem tree6602 : Closed state6602 := by
  apply closeTree state6602 [state6588, state6591, state6595, state6598, state6601] cert6602
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree6588
    · exact tree6591
    · exact tree6595
    · exact tree6598
    · exact tree6601
  · decide
def state6647 := stateFrom [11, 30, 6, 1, 0] 5100814386 1237323336
def cert6647 : SearchTree := .node [(25, .node [(14, .node [(9, .node [])]), (19, .node [(18, .node []), (23, .node [])]), (28, .node [(9, .node [])])])]
theorem tree6647 : Closed state6647 := by
  apply closeTree state6647 [] cert6647
  · simp
  · decide
def state6660 := stateFrom [30, 6, 1, 0] 5100273714 1224737352
def cert6660 : SearchTree := .node [(7, .node []), (10, .node []), (11, .hole 0), (25, .node []), (26, .node []), (31, .node [])]
theorem tree6660 : Closed state6660 := by
  apply closeTree state6660 [state6647] cert6660
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6647
  · decide
def state6689 := stateFrom [31, 6, 1, 0] 5637144618 2315256132
def cert6689 : SearchTree := .node [(7, .node []), (9, .node [])]
theorem tree6689 : Closed state6689 := by
  apply closeTree state6689 [] cert6689
  · simp
  · decide
def state6690 := stateFrom [6, 1, 0] 4563402786 134217792
def cert6690 : SearchTree := .node [(8, .node [(9, .node []), (11, .node []), (13, .node [])]), (9, .hole 0), (10, .hole 1), (12, .hole 2), (13, .node [(14, .node []), (18, .node []), (27, .node [])]), (14, .hole 3), (15, .hole 4), (16, .hole 5), (18, .hole 6), (19, .hole 7), (21, .hole 8), (22, .hole 9), (23, .hole 10), (24, .hole 11), (25, .hole 12), (26, .hole 13), (27, .hole 14), (29, .hole 15), (30, .hole 16), (31, .hole 17)]
theorem tree6690 : Closed state6690 := by
  apply closeTree state6690 [state5955, state6008, state6075, state6141, state6207, state6238, state6279, state6301, state6347, state6368, state6393, state6423, state6470, state6503, state6531, state6602, state6660, state6689] cert6690
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree5955
    · exact tree6008
    · exact tree6075
    · exact tree6141
    · exact tree6207
    · exact tree6238
    · exact tree6279
    · exact tree6301
    · exact tree6347
    · exact tree6368
    · exact tree6393
    · exact tree6423
    · exact tree6470
    · exact tree6503
    · exact tree6531
    · exact tree6602
    · exact tree6660
    · exact tree6689
  · decide
def state6749 := stateFrom [31, 10, 7, 1, 0] 4448064066 3296724108
def cert6749 : SearchTree := .node []
theorem tree6749 : Closed state6749 := by
  apply closeTree state6749 [] cert6749
  · simp
  · decide
def state6750 := stateFrom [10, 7, 1, 0] 4445962818 1149240456
def cert6750 : SearchTree := .node [(8, .node []), (16, .node []), (19, .node [(31, .node [(12, .node [(3, .node [])]), (21, .node [(15, .node [])])])]), (31, .hole 0)]
theorem tree6750 : Closed state6750 := by
  apply closeTree state6750 [state6749] cert6750
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6749
  · decide
def state6801 := stateFrom [11, 7, 1, 0] 4437574722 608176272
def cert6801 : SearchTree := .node [(5, .node []), (8, .node []), (9, .node []), (12, .node [(17, .node [])]), (13, .node []), (17, .node [])]
theorem tree6801 : Closed state6801 := by
  apply closeTree state6801 [] cert6801
  · simp
  · decide
def state6844 := stateFrom [27, 29, 13, 12, 7, 1, 0] 4433578050 3023892660
def cert6844 : SearchTree := .node [(5, .node [(10, .node [])]), (10, .node [])]
theorem tree6844 : Closed state6844 := by
  apply closeTree state6844 [] cert6844
  · simp
  · decide
def state6846 := stateFrom [29, 13, 12, 7, 1, 0] 4433578050 875573424
def cert6846 : SearchTree := .node [(16, .node [(5, .node [])]), (22, .node [(5, .node []), (21, .node [])]), (27, .hole 0)]
theorem tree6846 : Closed state6846 := by
  apply closeTree state6846 [state6844] cert6846
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6844
  · decide
def state6849 := stateFrom [13, 12, 7, 1, 0] 4433381442 338702496
def cert6849 : SearchTree := .node [(29, .hole 0)]
theorem tree6849 : Closed state6849 := by
  apply closeTree state6849 [state6846] cert6849
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6846
  · decide
def state6863 := stateFrom [12, 7, 1, 0] 4433381442 337645728
def cert6863 : SearchTree := .node [(8, .node []), (13, .hole 0), (18, .node []), (26, .node []), (29, .node [])]
theorem tree6863 : Closed state6863 := by
  apply closeTree state6863 [state6849] cert6863
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6849
  · decide
def state6921 := stateFrom [15, 7, 1, 0] 4429725762 100958592
def cert6921 : SearchTree := .node [(21, .node [])]
theorem tree6921 : Closed state6921 := by
  apply closeTree state6921 [] cert6921
  · simp
  · decide
def state6943 := stateFrom [16, 7, 1, 0] 4429480002 84083328
def cert6943 : SearchTree := .node [(10, .node []), (13, .node []), (22, .node [])]
theorem tree6943 : Closed state6943 := by
  apply closeTree state6943 [] cert6943
  · simp
  · decide
def state6984 := stateFrom [32, 13, 12, 18, 7, 1, 0] 4697817186 2256337284
def cert6984 : SearchTree := .node [(31, .node [])]
theorem tree6984 : Closed state6984 := by
  apply closeTree state6984 [] cert6984
  · simp
  · decide
def state6985 := stateFrom [13, 12, 18, 7, 1, 0] 4697817186 74758272
def cert6985 : SearchTree := .node [(5, .node [(22, .node [])]), (16, .node [(15, .node []), (22, .node [])]), (27, .node [(22, .node [])]), (32, .hole 0)]
theorem tree6985 : Closed state6985 := by
  apply closeTree state6985 [state6984] cert6985
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6984
  · decide
def state6989 := stateFrom [12, 18, 7, 1, 0] 4697817186 73701504
def cert6989 : SearchTree := .node [(13, .hole 0)]
theorem tree6989 : Closed state6989 := by
  apply closeTree state6989 [state6985] cert6989
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6985
  · decide
def state7032 := stateFrom [32, 24, 23, 18, 7, 1, 0] 4697817186 2278346628
def cert7032 : SearchTree := .node [(31, .node [])]
theorem tree7032 : Closed state7032 := by
  apply closeTree state7032 [] cert7032
  · simp
  · decide
def state7033 := stateFrom [24, 23, 18, 7, 1, 0] 4697817186 96767616
def cert7033 : SearchTree := .node [(5, .node [(11, .node [])]), (16, .node [(11, .node [])]), (27, .node [(11, .node []), (26, .node [])]), (32, .hole 0)]
theorem tree7033 : Closed state7033 := by
  apply closeTree state7033 [state7032] cert7033
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree7032
  · decide
def state7035 := stateFrom [23, 18, 7, 1, 0] 4697817186 79989888
def cert7035 : SearchTree := .node [(24, .hole 0)]
theorem tree7035 : Closed state7035 := by
  apply closeTree state7035 [state7033] cert7035
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree7033
  · decide
def state7039 := stateFrom [18, 7, 1, 0] 4429381698 71600256
def cert7039 : SearchTree := .node [(8, .node []), (12, .hole 0), (13, .node []), (19, .node []), (23, .hole 1), (24, .node [])]
theorem tree7039 : Closed state7039 := by
  apply closeTree state7039 [state6989, state7035] cert7039
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree6989
    · exact tree7035
  · decide
def state7061 := stateFrom [19, 7, 1, 0] 4429480002 69750912
def cert7061 : SearchTree := .node [(13, .node []), (22, .node []), (25, .node [])]
theorem tree7061 : Closed state7061 := by
  apply closeTree state7061 [] cert7061
  · simp
  · decide
def state7110 := stateFrom [20, 7, 1, 0] 4429725762 68165760
def cert7110 : SearchTree := .node [(8, .node []), (21, .node [(26, .node [])]), (26, .node [])]
theorem tree7110 : Closed state7110 := by
  apply closeTree state7110 [] cert7110
  · simp
  · decide
def state7146 := stateFrom [21, 7, 1, 0] 4430241858 69750912
def cert7146 : SearchTree := .node [(8, .node []), (15, .node []), (22, .node [])]
theorem tree7146 : Closed state7146 := by
  apply closeTree state7146 [] cert7146
  · simp
  · decide
def state7177 := stateFrom [22, 7, 1, 0] 4431286338 71600256
def cert7177 : SearchTree := .node [(8, .node []), (10, .node []), (16, .node []), (19, .node []), (23, .node []), (31, .node [])]
theorem tree7177 : Closed state7177 := by
  apply closeTree state7177 [] cert7177
  · simp
  · decide
def state7194 := stateFrom [23, 7, 1, 0] 4433381442 75695232
def cert7194 : SearchTree := .node [(18, .node []), (29, .node [])]
theorem tree7194 : Closed state7194 := by
  apply closeTree state7194 [] cert7194
  · simp
  · decide
end E34C.Sorted33
