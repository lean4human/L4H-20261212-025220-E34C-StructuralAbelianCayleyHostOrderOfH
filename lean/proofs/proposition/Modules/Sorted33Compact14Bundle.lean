import Sorted33Compact12Bundle

namespace E34C.Sorted33
set_option maxRecDepth 10000
def state8501 := stateFrom [21, 9, 1, 0] 4329578754 18878976
def cert8501 : SearchTree := .node [(10, .node []), (15, .node [(22, .node [])]), (17, .node []), (22, .node [(29, .node [(7, .node [(6, .node [])])])]), (28, .hole 0), (29, .hole 1)]
theorem tree8501 : Closed state8501 := by
  apply closeTree state8501 [state8498, state8499] cert8501
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree8498
    · exact tree8499
  · decide
def state8534 := stateFrom [22, 9, 1, 0] 4330623234 22030848
def cert8534 : SearchTree := .node [(10, .node []), (14, .node []), (15, .node []), (17, .node []), (30, .node [])]
theorem tree8534 : Closed state8534 := by
  apply closeTree state8534 [] cert8534
  · simp
  · decide
def state8561 := stateFrom [23, 9, 1, 0] 4332718338 25708032
def cert8561 : SearchTree := .node [(10, .node []), (16, .node []), (20, .node []), (24, .node []), (31, .node [])]
theorem tree8561 : Closed state8561 := by
  apply closeTree state8561 [] cert8561
  · simp
  · decide
def state8606 := stateFrom [24, 9, 1, 0] 4336911618 17072640
def cert8606 : SearchTree := .node [(14, .node []), (16, .node [(17, .node [])]), (17, .node []), (19, .node [])]
theorem tree8606 : Closed state8606 := by
  apply closeTree state8606 [] cert8606
  · simp
  · decide
def state8636 := stateFrom [26, 9, 1, 0] 4328521986 84083328
def cert8636 : SearchTree := .node [(11, .node []), (22, .node []), (24, .node []), (27, .node [])]
theorem tree8636 : Closed state8636 := by
  apply closeTree state8636 [] cert8636
  · simp
  · decide
def state8678 := stateFrom [27, 9, 1, 0] 4395630978 151290432
def cert8678 : SearchTree := .node [(10, .node [(11, .node [])]), (11, .node []), (16, .node []), (17, .node []), (19, .node []), (20, .node []), (28, .node [])]
theorem tree8678 : Closed state8678 := by
  apply closeTree state8678 [] cert8678
  · simp
  · decide
def state8710 := stateFrom [28, 9, 1, 0] 4462739778 285753888
def cert8710 : SearchTree := .node [(3, .node []), (15, .node [(22, .node [])]), (22, .node [])]
theorem tree8710 : Closed state8710 := by
  apply closeTree state8710 [] cert8710
  · simp
  · decide
def state8740 := stateFrom [29, 9, 1, 0] 4596957474 554705424
def cert8740 : SearchTree := .node [(4, .node []), (10, .node []), (17, .node []), (19, .node []), (30, .node [])]
theorem tree8740 : Closed state8740 := by
  apply closeTree state8740 [] cert8740
  · simp
  · decide
def state8789 := stateFrom [30, 9, 1, 0] 4865392914 1092620808
def cert8789 : SearchTree := .node [(3, .node []), (10, .node []), (13, .node []), (14, .node []), (17, .node []), (22, .node []), (31, .node [])]
theorem tree8789 : Closed state8789 := by
  apply closeTree state8789 [] cert8789
  · simp
  · decide
def state8824 := stateFrom [31, 9, 1, 0] 5402263818 2168457732
def cert8824 : SearchTree := .node [(6, .node []), (10, .node []), (12, .node []), (17, .node []), (23, .node []), (28, .node [])]
theorem tree8824 : Closed state8824 := by
  apply closeTree state8824 [] cert8824
  · simp
  · decide
def state8825 := stateFrom [9, 1, 0] 4328521986 16777728
def cert8825 : SearchTree := .node [(11, .node [(19, .node []), (27, .node [])]), (12, .node [(10, .node []), (13, .node []), (20, .node []), (31, .node [])]), (13, .hole 0), (14, .hole 1), (15, .hole 2), (16, .hole 3), (18, .hole 4), (19, .hole 5), (20, .hole 6), (21, .hole 7), (22, .hole 8), (23, .hole 9), (24, .hole 10), (26, .hole 11), (27, .hole 12), (28, .hole 13), (29, .hole 14), (30, .hole 15), (31, .hole 16)]
theorem tree8825 : Closed state8825 := by
  apply closeTree state8825 [state8247, state8277, state8311, state8350, state8402, state8426, state8450, state8501, state8534, state8561, state8606, state8636, state8678, state8710, state8740, state8789, state8824] cert8825
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree8247
    · exact tree8277
    · exact tree8311
    · exact tree8350
    · exact tree8402
    · exact tree8426
    · exact tree8450
    · exact tree8501
    · exact tree8534
    · exact tree8561
    · exact tree8606
    · exact tree8636
    · exact tree8678
    · exact tree8710
    · exact tree8740
    · exact tree8789
    · exact tree8824
  · decide
def state8887 := stateFrom [13, 10, 1, 0] 4313846274 1083188232
def cert8887 : SearchTree := .node [(4, .node []), (11, .node []), (19, .node []), (28, .node []), (31, .node [])]
theorem tree8887 : Closed state8887 := by
  apply closeTree state8887 [] cert8887
  · simp
  · decide
def state8918 := stateFrom [14, 10, 1, 0] 4312801794 545801232
def cert8918 : SearchTree := .node [(12, .node []), (15, .node []), (19, .node []), (23, .node [])]
theorem tree8918 : Closed state8918 := by
  apply closeTree state8918 [] cert8918
  · simp
  · decide
def state8954 := stateFrom [15, 10, 1, 0] 4312285698 277120032
def cert8954 : SearchTree := .node [(6, .node []), (11, .node []), (16, .node []), (29, .node [])]
theorem tree8954 : Closed state8954 := by
  apply closeTree state8954 [] cert8954
  · simp
  · decide
def state8989 := stateFrom [16, 10, 1, 0] 4312039938 142804032
def cert8989 : SearchTree := .node [(7, .node []), (11, .node []), (13, .node []), (17, .node []), (28, .node []), (31, .node [])]
theorem tree8989 : Closed state8989 := by
  apply closeTree state8989 [] cert8989
  · simp
  · decide
def state9058 := stateFrom [20, 10, 1, 0] 4312285698 9446400
def cert9058 : SearchTree := .node [(6, .node []), (11, .node [(29, .node [])]), (21, .node []), (29, .node [])]
theorem tree9058 : Closed state9058 := by
  apply closeTree state9058 [] cert9058
  · simp
  · decide
def state9091 := stateFrom [21, 10, 1, 0] 4312801794 14687232
def cert9091 : SearchTree := .node [(8, .node []), (12, .node []), (19, .node []), (23, .node []), (30, .node [])]
theorem tree9091 : Closed state9091 := by
  apply closeTree state9091 [] cert9091
  · simp
  · decide
def state9117 := stateFrom [23, 10, 1, 0] 4315941378 9446400
def cert9117 : SearchTree := .node [(14, .node []), (21, .node [])]
theorem tree9117 : Closed state9117 := by
  apply closeTree state9117 [] cert9117
  · simp
  · decide
def state9151 := stateFrom [27, 31, 4, 25, 10, 1, 0] 4448064066 3867641244
def cert9151 : SearchTree := .node [(15, .node []), (18, .node [])]
theorem tree9151 : Closed state9151 := by
  apply closeTree state9151 [] cert9151
  · simp
  · decide
def state9152 := stateFrom [31, 4, 25, 10, 1, 0] 4448064066 3800335644
def cert9152 : SearchTree := .node [(6, .node [(15, .node []), (18, .node [])]), (12, .node [(18, .node [])]), (21, .node [(15, .node [])]), (27, .hole 0)]
theorem tree9152 : Closed state9152 := by
  apply closeTree state9152 [state9151] cert9152
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree9151
  · decide
def state9153 := stateFrom [4, 25, 10, 1, 0] 4448064066 1652851992
def cert9153 : SearchTree := .node [(31, .hole 0)]
theorem tree9153 : Closed state9153 := by
  apply closeTree state9153 [state9152] cert9153
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree9152
  · decide
end E34C.Sorted33

namespace E34C.Sorted33
set_option maxRecDepth 10000
def state9205 := stateFrom [31, 19, 25, 10, 1, 0] 4448064066 3264005388
def cert9205 : SearchTree := .node [(6, .node []), (12, .node [(3, .node [])]), (21, .node [(15, .node [])]), (27, .node [(3, .node []), (15, .node [])])]
theorem tree9205 : Closed state9205 := by
  apply closeTree state9205 [] cert9205
  · simp
  · decide
def state9206 := stateFrom [19, 25, 10, 1, 0] 4445962818 42779904
def cert9206 : SearchTree := .node [(31, .hole 0)]
theorem tree9206 : Closed state9206 := by
  apply closeTree state9206 [state9205] cert9206
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree9205
  · decide
def state9220 := stateFrom [26, 25, 10, 1, 0] 4311941634 109348224
def cert9220 : SearchTree := .node [(27, .node [])]
theorem tree9220 : Closed state9220 := by
  apply closeTree state9220 [] cert9220
  · simp
  · decide
def state9223 := stateFrom [31, 25, 10, 1, 0] 4448064066 3263464716
def cert9223 : SearchTree := .node []
theorem tree9223 : Closed state9223 := by
  apply closeTree state9223 [] cert9223
  · simp
  · decide
def state9224 := stateFrom [25, 10, 1, 0] 4311745026 42239232
def cert9224 : SearchTree := .node [(3, .node []), (4, .hole 0), (6, .node []), (8, .node []), (11, .node []), (12, .node []), (16, .node []), (19, .hole 1), (23, .node []), (26, .hole 2), (27, .node []), (31, .hole 3)]
theorem tree9224 : Closed state9224 := by
  apply closeTree state9224 [state9153, state9206, state9220, state9223] cert9224
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree9153
    · exact tree9206
    · exact tree9220
    · exact tree9223
  · decide
def state9247 := stateFrom [26, 10, 1, 0] 4345299714 75695232
def cert9247 : SearchTree := .node [(11, .node []), (18, .node [])]
theorem tree9247 : Closed state9247 := by
  apply closeTree state9247 [] cert9247
  · simp
  · decide
def state9280 := stateFrom [24, 19, 18, 27, 10, 1, 0] 4412408706 1485816936
def cert9280 : SearchTree := .node [(15, .node []), (16, .node [(31, .node [])]), (23, .node []), (31, .node [])]
theorem tree9280 : Closed state9280 := by
  apply closeTree state9280 [] cert9280
  · simp
  · decide
def state9291 := stateFrom [19, 18, 27, 10, 1, 0] 4412408706 143639616
def cert9291 : SearchTree := .node [(7, .node [(6, .node []), (15, .node []), (16, .node [])]), (24, .hole 0), (32, .node [(6, .node []), (23, .node []), (31, .node [])])]
theorem tree9291 : Closed state9291 := by
  apply closeTree state9291 [state9280] cert9291
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree9280
  · decide
def state9295 := stateFrom [18, 27, 10, 1, 0] 4412408706 143098944
def cert9295 : SearchTree := .node [(19, .hole 0)]
theorem tree9295 : Closed state9295 := by
  apply closeTree state9295 [state9291] cert9295
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree9291
  · decide
def state9303 := stateFrom [27, 10, 1, 0] 4378854018 142804032
def cert9303 : SearchTree := .node [(3, .node []), (18, .hole 0), (19, .node [])]
theorem tree9303 : Closed state9303 := by
  apply closeTree state9303 [state9295] cert9303
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree9295
  · decide
def state9334 := stateFrom [28, 10, 1, 0] 4445962818 277120032
def cert9334 : SearchTree := .node [(4, .node []), (11, .node []), (16, .node []), (19, .node []), (29, .node [])]
theorem tree9334 : Closed state9334 := by
  apply closeTree state9334 [] cert9334
  · simp
  · decide
def state9356 := stateFrom [29, 10, 1, 0] 4580180514 545801232
def cert9356 : SearchTree := .node [(11, .node []), (30, .node [])]
theorem tree9356 : Closed state9356 := by
  apply closeTree state9356 [] cert9356
  · simp
  · decide
def state9385 := stateFrom [30, 10, 1, 0] 4848615954 1083188232
def cert9385 : SearchTree := .node [(6, .node []), (11, .node []), (21, .node []), (26, .node []), (31, .node [])]
theorem tree9385 : Closed state9385 := by
  apply closeTree state9385 [] cert9385
  · simp
  · decide
def state9413 := stateFrom [13, 31, 10, 1, 0] 5385781770 2159031300
def cert9413 : SearchTree := .node [(28, .node [(3, .node [(6, .node []), (21, .node [])]), (15, .node [(6, .node [])]), (18, .node [])])]
theorem tree9413 : Closed state9413 := by
  apply closeTree state9413 [] cert9413
  · simp
  · decide
def state9422 := stateFrom [31, 10, 1, 0] 5385486858 2157974532
def cert9422 : SearchTree := .node [(7, .node []), (13, .hole 0), (28, .node [])]
theorem tree9422 : Closed state9422 := by
  apply closeTree state9422 [state9413] cert9422
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree9413
  · decide
def state9423 := stateFrom [10, 1, 0] 4311745026 8389632
def cert9423 : SearchTree := .node [(12, .node [(3, .node []), (13, .node []), (21, .node [])]), (13, .hole 0), (14, .hole 1), (15, .hole 2), (16, .hole 3), (18, .node [(11, .node []), (19, .node []), (27, .node [])]), (20, .hole 4), (21, .hole 5), (23, .hole 6), (25, .hole 7), (26, .hole 8), (27, .hole 9), (28, .hole 10), (29, .hole 11), (30, .hole 12), (31, .hole 13)]
theorem tree9423 : Closed state9423 := by
  apply closeTree state9423 [state8887, state8918, state8954, state8989, state9058, state9091, state9117, state9224, state9247, state9303, state9334, state9356, state9385, state9422] cert9423
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree8887
    · exact tree8918
    · exact tree8954
    · exact tree8989
    · exact tree9058
    · exact tree9091
    · exact tree9117
    · exact tree9224
    · exact tree9247
    · exact tree9303
    · exact tree9334
    · exact tree9356
    · exact tree9385
    · exact tree9422
  · decide
def state9480 := stateFrom [14, 11, 1, 0] 4304413698 1078478856
def cert9480 : SearchTree := .node [(4, .node []), (12, .node []), (27, .node []), (31, .node [])]
theorem tree9480 : Closed state9480 := by
  apply closeTree state9480 [] cert9480
  · simp
  · decide
def state9519 := stateFrom [16, 11, 1, 0] 4303651842 272828448
def cert9519 : SearchTree := .node [(26, .node []), (30, .node []), (31, .node [])]
theorem tree9519 : Closed state9519 := by
  apply closeTree state9519 [] cert9519
  · simp
  · decide
def state9566 := stateFrom [31, 18, 11, 1, 0] 4304610306 3292825740
def cert9566 : SearchTree := .node []
theorem tree9566 : Closed state9566 := by
  apply closeTree state9566 [] cert9566
  · simp
  · decide
def state9567 := stateFrom [18, 11, 1, 0] 4303553538 71600256
def cert9567 : SearchTree := .node [(12, .node []), (19, .node [(27, .node [(16, .node [])]), (28, .node [])]), (27, .node [(28, .node [])]), (28, .node []), (31, .hole 0)]
theorem tree9567 : Closed state9567 := by
  apply closeTree state9567 [state9566] cert9567
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree9566
  · decide
def state9591 := stateFrom [19, 11, 1, 0] 4303651842 38291712
def cert9591 : SearchTree := .node [(20, .node [(29, .node [(15, .node [])])]), (29, .node [])]
theorem tree9591 : Closed state9591 := by
  apply closeTree state9591 [] cert9591
  · simp
  · decide
def state9631 := stateFrom [30, 20, 11, 1, 0] 4303897602 1632643608
def cert9631 : SearchTree := .node []
theorem tree9631 : Closed state9631 := by
  apply closeTree state9631 [] cert9631
  · simp
  · decide
def state9632 := stateFrom [20, 11, 1, 0] 4303897602 22030848
def cert9632 : SearchTree := .node [(16, .node []), (21, .node []), (25, .node [(30, .node [(5, .node []), (14, .node [(9, .node [])]), (28, .node [])])]), (30, .hole 0)]
theorem tree9632 : Closed state9632 := by
  apply closeTree state9632 [state9631] cert9632
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree9631
  · decide
def state9679 := stateFrom [22, 11, 1, 0] 4305458178 4196352
def cert9679 : SearchTree := .node [(5, .node []), (9, .node []), (16, .node []), (17, .node []), (20, .node []), (27, .node []), (31, .node [])]
theorem tree9679 : Closed state9679 := by
  apply closeTree state9679 [] cert9679
  · simp
  · decide
def state9728 := stateFrom [21, 24, 11, 1, 0] 5377098762 24132096
def cert9728 : SearchTree := .node []
theorem tree9728 : Closed state9728 := by
  apply closeTree state9728 [] cert9728
  · simp
  · decide
def state9733 := stateFrom [25, 24, 11, 1, 0] 4303897602 55585536
def cert9733 : SearchTree := .node []
theorem tree9733 : Closed state9733 := by
  apply closeTree state9733 [] cert9733
  · simp
  · decide
def state9736 := stateFrom [27, 24, 11, 1, 0] 5377295370 223357632
def cert9736 : SearchTree := .node []
theorem tree9736 : Closed state9736 := by
  apply closeTree state9736 [] cert9736
  · simp
  · decide
def state9737 := stateFrom [28, 24, 11, 1, 0] 4840424466 424684128
def cert9737 : SearchTree := .node []
theorem tree9737 : Closed state9737 := by
  apply closeTree state9737 [] cert9737
  · simp
  · decide
end E34C.Sorted33
