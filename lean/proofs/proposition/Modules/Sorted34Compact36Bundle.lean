import Sorted34Compact34Bundle

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state21849 := stateFrom [32, 23, 1, 0] 10741616650 4336912900
def cert21849 : SearchTree := .node [(10, .node [(11, .node [(3, .node [(16, .node [(25, .node [])]), (25, .node [])]), (21, .node [(18, .node [])])])]), (11, .hole 0), (20, .hole 1), (24, .hole 2), (26, .hole 3)]
theorem tree21849 : Closed state21849 := by
  apply closeTree state21849 [state21834, state21842, state21844, state21846] cert21849
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree21834
    · exact tree21842
    · exact tree21844
    · exact tree21846
  · decide
def state21850 := stateFrom [23, 1, 0] 8594132994 8390656
def cert21850 : SearchTree := .node [(25, .node [(3, .node []), (7, .node []), (15, .node []), (26, .node [])]), (26, .hole 0), (27, .hole 1), (28, .hole 2), (30, .hole 3), (31, .hole 4), (32, .hole 5)]
theorem tree21850 : Closed state21850 := by
  apply closeTree state21850 [state21635, state21673, state21714, state21758, state21789, state21849] cert21850
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree21635
    · exact tree21673
    · exact tree21714
    · exact tree21758
    · exact tree21789
    · exact tree21849
  · decide
def state21913 := stateFrom [27, 24, 1, 0] 8665434370 2298479752
def cert21913 : SearchTree := .node [(5, .node []), (13, .node []), (16, .node []), (25, .node []), (28, .node [])]
theorem tree21913 : Closed state21913 := by
  apply closeTree state21913 [] cert21913
  · simp
  · decide
def state21939 := stateFrom [28, 24, 1, 0] 8732543106 1358955600
def cert21939 : SearchTree := .node [(6, .node []), (9, .node []), (17, .node []), (25, .node []), (26, .node [])]
theorem tree21939 : Closed state21939 := by
  apply closeTree state21939 [] cert21939
  · simp
  · decide
def state22019 := stateFrom [33, 30, 18, 29, 24, 1, 0] 8870959170 8104412732
def cert22019 : SearchTree := .node [(5, .node [(10, .node [])]), (10, .node []), (21, .node [])]
theorem tree22019 : Closed state22019 := by
  apply closeTree state22019 [] cert22019
  · simp
  · decide
def state22020 := stateFrom [30, 18, 29, 24, 1, 0] 8870959170 1627849776
def cert22020 : SearchTree := .node [(11, .node [(5, .node [(10, .node [])]), (10, .node [])]), (22, .node [(10, .node []), (16, .node []), (21, .node [])]), (33, .hole 0)]
theorem tree22020 : Closed state22020 := by
  apply closeTree state22020 [state22019] cert22020
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree22019
  · decide
def state22022 := stateFrom [18, 29, 24, 1, 0] 8866760770 554107936
def cert22022 : SearchTree := .node [(30, .hole 0)]
theorem tree22022 : Closed state22022 := by
  apply closeTree state22022 [state22020] cert22022
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree22020
  · decide
def state22035 := stateFrom [29, 24, 1, 0] 8866760770 553649184
def cert22035 : SearchTree := .node [(13, .node [(30, .node [])]), (17, .node [(18, .node [])]), (18, .hole 0), (25, .node []), (27, .node []), (30, .node [])]
theorem tree22035 : Closed state22035 := by
  apply closeTree state22035 [state22022] cert22035
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree22022
  · decide
def state22063 := stateFrom [22, 19, 7, 30, 24, 1, 0] 9139525666 8005723612
def cert22063 : SearchTree := .node [(10, .node [])]
theorem tree22063 : Closed state22063 := by
  apply closeTree state22063 [] cert22063
  · simp
  · decide
def state22066 := stateFrom [19, 7, 30, 24, 1, 0] 9139525666 1494058192
def cert22066 : SearchTree := .node [(5, .node [(28, .node [])]), (11, .node [(28, .node [])]), (17, .node [(16, .node []), (28, .node [])]), (22, .hole 0)]
theorem tree22066 : Closed state22066 := by
  apply closeTree state22066 [state22063] cert22066
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree22063
  · decide
def state22077 := stateFrom [7, 30, 24, 1, 0] 9135327266 1493173456
def cert22077 : SearchTree := .node [(19, .hole 0), (25, .node [])]
theorem tree22077 : Closed state22077 := by
  apply closeTree state22077 [state22066] cert22077
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree22066
  · decide
def state22104 := stateFrom [30, 24, 1, 0] 9135196194 1358955600
def cert22104 : SearchTree := .node [(7, .hole 0), (10, .node []), (13, .node []), (19, .node []), (25, .node []), (27, .node []), (31, .node [])]
theorem tree22104 : Closed state22104 := by
  apply closeTree state22104 [state22077] cert22104
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree22077
  · decide
def state22126 := stateFrom [31, 24, 1, 0] 9672067090 2298479752
def cert22126 : SearchTree := .node [(9, .node []), (20, .node []), (32, .node [])]
theorem tree22126 : Closed state22126 := by
  apply closeTree state22126 [] cert22126
  · simp
  · decide
def state22148 := stateFrom [32, 24, 1, 0] 10745808906 4378854660
def cert22148 : SearchTree := .node [(10, .node []), (21, .node []), (27, .node []), (28, .node [])]
theorem tree22148 : Closed state22148 := by
  apply closeTree state22148 [] cert22148
  · simp
  · decide
def state22149 := stateFrom [24, 1, 0] 8598325250 16778240
def cert22149 : SearchTree := .node [(26, .node [(3, .node [(15, .node [])]), (8, .node []), (15, .node []), (17, .node []), (27, .node [])]), (27, .hole 0), (28, .hole 1), (29, .hole 2), (30, .hole 3), (31, .hole 4), (32, .hole 5)]
theorem tree22149 : Closed state22149 := by
  apply closeTree state22149 [state21913, state21939, state22035, state22104, state22126, state22148] cert22149
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree21913
    · exact tree21939
    · exact tree22035
    · exact tree22104
    · exact tree22126
    · exact tree22148
  · decide
def state22202 := stateFrom [28, 25, 1, 0] 8740930690 2449474120
def cert22202 : SearchTree := .node [(15, .node []), (18, .node []), (21, .node []), (26, .node []), (29, .node []), (32, .node [])]
theorem tree22202 : Closed state22202 := by
  apply closeTree state22202 [] cert22202
  · simp
  · decide
def state22255 := stateFrom [26, 29, 25, 1, 0] 11022632010 1711276848
def cert22255 : SearchTree := .node []
theorem tree22255 : Closed state22255 := by
  apply closeTree state22255 [] cert22255
  · simp
  · decide
def state22256 := stateFrom [27, 29, 25, 1, 0] 13170115654 1845494704
def cert22256 : SearchTree := .node []
theorem tree22256 : Closed state22256 := by
  apply closeTree state22256 [] cert22256
  · simp
  · decide
def state22257 := stateFrom [31, 29, 25, 1, 0] 13170115654 3791651384
def cert22257 : SearchTree := .node []
theorem tree22257 : Closed state22257 := by
  apply closeTree state22257 [] cert22257
  · simp
  · decide
def state22258 := stateFrom [29, 25, 1, 0] 8875148354 1644167728
def cert22258 : SearchTree := .node [(5, .node [(19, .node [(10, .node [(16, .node [])]), (14, .node [(8, .node [])])])]), (19, .node []), (23, .node []), (26, .hole 0), (27, .hole 1), (31, .hole 2)]
theorem tree22258 : Closed state22258 := by
  apply closeTree state22258 [state22255, state22256, state22257] cert22258
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree22255
    · exact tree22256
    · exact tree22257
  · decide
def state22300 := stateFrom [21, 31, 25, 1, 0] 9680454674 2452644424
def cert22300 : SearchTree := .node [(26, .node [(10, .node [(9, .node []), (14, .node [])]), (33, .node [(3, .node []), (28, .node [])])])]
theorem tree22300 : Closed state22300 := by
  apply closeTree state22300 [] cert22300
  · simp
  · decide
def state22327 := stateFrom [31, 25, 1, 0] 9680454674 2449474120
def cert22327 : SearchTree := .node [(15, .node []), (21, .hole 0), (26, .node []), (27, .node [(29, .node [(4, .node [(6, .node [])])])]), (29, .node []), (32, .node [])]
theorem tree22327 : Closed state22327 := by
  apply closeTree state22327 [state22300] cert22327
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree22300
  · decide
def state22376 := stateFrom [28, 32, 25, 1, 0] 11827938330 4731175620
def cert22376 : SearchTree := .node [(29, .node [(3, .node [(6, .node []), (7, .node [])])])]
theorem tree22376 : Closed state22376 := by
  apply closeTree state22376 [] cert22376
  · simp
  · decide
end E34C.Sorted34

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state22378 := stateFrom [32, 25, 1, 0] 10754196490 4462740100
def cert22378 : SearchTree := .node [(8, .node []), (15, .node []), (22, .node []), (26, .node []), (28, .hole 0), (29, .node [])]
theorem tree22378 : Closed state22378 := by
  apply closeTree state22378 [state22376] cert22378
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree22376
  · decide
def state22379 := stateFrom [25, 1, 0] 8606712834 33554944
def cert22379 : SearchTree := .node [(27, .node [(3, .node []), (15, .node []), (17, .node []), (19, .node []), (28, .node [])]), (28, .hole 0), (29, .hole 1), (31, .hole 2), (32, .hole 3)]
theorem tree22379 : Closed state22379 := by
  apply closeTree state22379 [state22202, state22258, state22327, state22378] cert22379
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree22202
    · exact tree22258
    · exact tree22327
    · exact tree22378
  · decide
def state22423 := stateFrom [29, 26, 1, 0] 8891925058 2751463720
def cert22423 : SearchTree := .node [(4, .node []), (20, .node []), (27, .node [])]
theorem tree22423 : Closed state22423 := by
  apply closeTree state22423 [] cert22423
  · simp
  · decide
def state22479 := stateFrom [21, 30, 26, 1, 0] 9160360482 1144021264
def cert22479 : SearchTree := .node [(31, .node [(24, .node [(15, .node [])])])]
theorem tree22479 : Closed state22479 := by
  apply closeTree state22479 [] cert22479
  · simp
  · decide
def state22490 := stateFrom [31, 30, 26, 1, 0] 9160360482 3288334616
def cert22490 : SearchTree := .node []
theorem tree22490 : Closed state22490 := by
  apply closeTree state22490 [] cert22490
  · simp
  · decide
def state22491 := stateFrom [30, 26, 1, 0] 9160360482 1140850960
def cert22491 : SearchTree := .node [(11, .node [(31, .node [])]), (16, .node []), (17, .node []), (20, .node []), (21, .hole 0), (27, .node [(28, .node [])]), (28, .node []), (31, .hole 1)]
theorem tree22491 : Closed state22491 := by
  apply closeTree state22491 [state22479, state22490] cert22491
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree22479
    · exact tree22490
  · decide
def state22524 := stateFrom [31, 26, 1, 0] 9697231378 2751463720
def cert22524 : SearchTree := .node [(6, .node []), (11, .node []), (14, .node []), (22, .node []), (27, .node []), (32, .node [])]
theorem tree22524 : Closed state22524 := by
  apply closeTree state22524 [] cert22524
  · simp
  · decide
def state22557 := stateFrom [32, 26, 1, 0] 10770973194 4630511940
def cert22557 : SearchTree := .node [(7, .node []), (12, .node []), (17, .node []), (23, .node []), (27, .node []), (29, .node [])]
theorem tree22557 : Closed state22557 := by
  apply closeTree state22557 [] cert22557
  · simp
  · decide
def state22558 := stateFrom [26, 1, 0] 8623489538 67109120
def cert22558 : SearchTree := .node [(28, .node [(3, .node []), (17, .node []), (19, .node []), (29, .node [])]), (29, .hole 0), (30, .hole 1), (31, .hole 2), (32, .hole 3)]
theorem tree22558 : Closed state22558 := by
  apply closeTree state22558 [state22423, state22491, state22524, state22557] cert22558
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree22423
    · exact tree22491
    · exact tree22524
    · exact tree22557
  · decide
def state22601 := stateFrom [30, 27, 1, 0] 9193914658 3355443352
def cert22601 : SearchTree := .node [(22, .node []), (25, .node []), (28, .node [])]
theorem tree22601 : Closed state22601 := by
  apply closeTree state22601 [] cert22601
  · simp
  · decide
def state22645 := stateFrom [24, 32, 27, 1, 0] 10804527370 4991224996
def cert22645 : SearchTree := .node [(28, .node [(3, .node [(7, .node [])]), (8, .node [(7, .node []), (12, .node [])])])]
theorem tree22645 : Closed state22645 := by
  apply closeTree state22645 [] cert22645
  · simp
  · decide
def state22647 := stateFrom [32, 27, 1, 0] 10804527370 4966056100
def cert22647 : SearchTree := .node [(6, .node []), (19, .node []), (24, .hole 0), (28, .node [])]
theorem tree22647 : Closed state22647 := by
  apply closeTree state22647 [state22645] cert22647
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree22645
  · decide
def state22648 := stateFrom [27, 1, 0] 8657043714 134217856
def cert22648 : SearchTree := .node [(29, .node [(3, .node []), (11, .node []), (19, .node []), (21, .node []), (23, .node []), (30, .node [])]), (30, .hole 0), (32, .hole 1)]
theorem tree22648 : Closed state22648 := by
  apply closeTree state22648 [state22601, state22647] cert22648
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree22601
    · exact tree22647
  · decide
def state22737 := stateFrom [32, 24, 31, 28, 1, 0] 9865003410 6736055372
def cert22737 : SearchTree := .node [(7, .node [(3, .node []), (15, .node [])]), (26, .node [(18, .node []), (19, .node []), (22, .node [])])]
theorem tree22737 : Closed state22737 := by
  apply closeTree state22737 [] cert22737
  · simp
  · decide
def state22738 := stateFrom [24, 31, 28, 1, 0] 9797894290 2441088072
def cert22738 : SearchTree := .node [(26, .node []), (32, .hole 0)]
theorem tree22738 : Closed state22738 := by
  apply closeTree state22738 [state22737] cert22738
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree22737
  · decide
def state22742 := stateFrom [31, 28, 1, 0] 9797894290 2415919176
def cert22742 : SearchTree := .node [(11, .node []), (18, .node []), (20, .node []), (21, .node []), (24, .hole 0), (26, .node []), (29, .node []), (32, .node [])]
theorem tree22742 : Closed state22742 := by
  apply closeTree state22742 [state22738] cert22742
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree22738
  · decide
def state22770 := stateFrom [32, 28, 1, 0] 10871636106 5637144660
def cert22770 : SearchTree := .node [(5, .node []), (15, .node []), (25, .node []), (29, .node [])]
theorem tree22770 : Closed state22770 := by
  apply closeTree state22770 [] cert22770
  · simp
  · decide
def state22771 := stateFrom [28, 1, 0] 8724152450 268435520
def cert22771 : SearchTree := .node [(30, .node [(3, .node []), (12, .node []), (21, .node []), (23, .node []), (25, .node [])]), (31, .hole 0), (32, .hole 1)]
theorem tree22771 : Closed state22771 := by
  apply closeTree state22771 [state22742, state22770] cert22771
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree22742
    · exact tree22770
  · decide
def state22834 := stateFrom [30, 1, 0] 9126805538 1073741840
def cert22834 : SearchTree := .node [(32, .node [(8, .node []), (14, .node []), (24, .node []), (25, .node []), (27, .node [])])]
theorem tree22834 : Closed state22834 := by
  apply closeTree state22834 [] cert22834
  · simp
  · decide
def state22837 := stateFrom [1, 0] 8589934594 0
def cert22837 : SearchTree := .node [(2, .hole 0), (3, .hole 1), (4, .hole 2), (5, .hole 3), (6, .hole 4), (7, .hole 5), (8, .hole 6), (9, .hole 7), (10, .hole 8), (11, .hole 9), (12, .hole 10), (13, .hole 11), (14, .hole 12), (15, .hole 13), (16, .hole 14), (17, .hole 15), (18, .hole 16), (19, .hole 17), (20, .hole 18), (21, .hole 19), (22, .hole 20), (23, .hole 21), (24, .hole 22), (25, .hole 23), (26, .hole 24), (27, .hole 25), (28, .hole 26), (29, .node [(31, .node [(3, .node []), (23, .node []), (25, .node [])])]), (30, .hole 27), (31, .node []), (32, .node [])]
theorem tree22837 : Closed state22837 := by
  apply closeTree state22837 [state4372, state6416, state7670, state8820, state9955, state11127, state12009, state12879, state13795, state14719, state15625, state16353, state17128, state17776, state18487, state19025, state19865, state20383, state20850, state21169, state21574, state21850, state22149, state22379, state22558, state22648, state22771, state22834] cert22837
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree4372
    · exact tree6416
    · exact tree7670
    · exact tree8820
    · exact tree9955
    · exact tree11127
    · exact tree12009
    · exact tree12879
    · exact tree13795
    · exact tree14719
    · exact tree15625
    · exact tree16353
    · exact tree17128
    · exact tree17776
    · exact tree18487
    · exact tree19025
    · exact tree19865
    · exact tree20383
    · exact tree20850
    · exact tree21169
    · exact tree21574
    · exact tree21850
    · exact tree22149
    · exact tree22379
    · exact tree22558
    · exact tree22648
    · exact tree22771
    · exact tree22834
  · decide
def state22863 := stateFrom [15, 17, 7, 5, 6, 3, 2, 0] 13958774806 3220766696
def cert22863 : SearchTree := .node [(18, .node [(14, .node [])]), (21, .node [])]
theorem tree22863 : Closed state22863 := by
  apply closeTree state22863 [] cert22863
  · simp
  · decide
def state22866 := stateFrom [16, 17, 7, 5, 6, 3, 2, 0] 13958774806 3153985256
def cert22866 : SearchTree := .node [(21, .node [])]
theorem tree22866 : Closed state22866 := by
  apply closeTree state22866 [] cert22866
  · simp
  · decide
def state22870 := stateFrom [18, 17, 7, 5, 6, 3, 2, 0] 13958774806 3120430312
def cert22870 : SearchTree := .node [(21, .node [])]
theorem tree22870 : Closed state22870 := by
  apply closeTree state22870 [] cert22870
  · simp
  · decide
end E34C.Sorted34
