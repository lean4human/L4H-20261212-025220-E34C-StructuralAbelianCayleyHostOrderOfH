import Sorted16x2Compact24Bundle

namespace E34C.Sorted16x2
set_option maxRecDepth 10000
def state16068 := stateFrom [14, 4, 5, 0] 545261602 272909328
def cert16068 : SearchTree := .node [(9, .node []), (15, .node []), (20, .node []), (21, .node []), (27, .node []), (30, .node []), (31, .node [])]
theorem tree16068 : Closed state16068 := by
  apply closeTree state16068 [] cert16068
  · simp
  · decide
def state16075 := stateFrom [16, 4, 5, 0] 538976290 269553680
def cert16075 : SearchTree := .node [(10, .node []), (17, .node [])]
theorem tree16075 : Closed state16075 := by
  apply closeTree state16075 [] cert16075
  · simp
  · decide
def state16082 := stateFrom [17, 4, 5, 0] 537923618 270671888
def cert16082 : SearchTree := .node [(9, .node []), (16, .node []), (24, .node [])]
theorem tree16082 : Closed state16082 := by
  apply closeTree state16082 [] cert16082
  · simp
  · decide
def state16114 := stateFrom [21, 20, 4, 5, 0] 537002018 271659024
def cert16114 : SearchTree := .node []
theorem tree16114 : Closed state16114 := by
  apply closeTree state16114 [] cert16114
  · simp
  · decide
def state16120 := stateFrom [25, 20, 4, 5, 0] 539107362 303108624
def cert16120 : SearchTree := .node [(28, .node [])]
theorem tree16120 : Closed state16120 := by
  apply closeTree state16120 [] cert16120
  · simp
  · decide
def state16121 := stateFrom [28, 20, 4, 5, 0] 553779490 303108624
def cert16121 : SearchTree := .node []
theorem tree16121 : Closed state16121 := by
  apply closeTree state16121 [] cert16121
  · simp
  · decide
def state16122 := stateFrom [20, 4, 5, 0] 537002018 269553680
def cert16122 : SearchTree := .node [(6, .node []), (9, .node [(12, .node []), (28, .node [])]), (12, .node [(25, .node [])]), (13, .node []), (14, .node []), (21, .hole 0), (25, .hole 1), (28, .hole 2)]
theorem tree16122 : Closed state16122 := by
  apply closeTree state16122 [state16114, state16120, state16121] cert16122
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree16114
    · exact tree16120
    · exact tree16121
  · decide
def state16153 := stateFrom [24, 21, 4, 5, 0] 537989154 287449360
def cert16153 : SearchTree := .node []
theorem tree16153 : Closed state16153 := by
  apply closeTree state16153 [] cert16153
  · simp
  · decide
def state16154 := stateFrom [21, 4, 5, 0] 536936482 270671888
def cert16154 : SearchTree := .node [(6, .node []), (9, .node []), (10, .node [(15, .node [(23, .node [(17, .node [])])])]), (14, .node []), (20, .node []), (24, .hole 0)]
theorem tree16154 : Closed state16154 := by
  apply closeTree state16154 [state16153] cert16154
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree16153
  · decide
def state16180 := stateFrom [24, 4, 5, 0] 538976290 286265616
def cert16180 : SearchTree := .node [(9, .node [(25, .node [])]), (14, .node []), (17, .node []), (25, .node [])]
theorem tree16180 : Closed state16180 := by
  apply closeTree state16180 [] cert16180
  · simp
  · decide
def state16200 := stateFrom [25, 4, 5, 0] 537923618 304095760
def cert16200 : SearchTree := .node [(9, .node [(24, .node [])]), (24, .node []), (28, .node [])]
theorem tree16200 : Closed state16200 := by
  apply closeTree state16200 [] cert16200
  · simp
  · decide
def state16225 := stateFrom [28, 4, 5, 0] 570425890 285212944
def cert16225 : SearchTree := .node [(13, .node [(16, .node [])]), (16, .node [(21, .node [])]), (17, .node []), (21, .node [])]
theorem tree16225 : Closed state16225 := by
  apply closeTree state16225 [] cert16225
  · simp
  · decide
def state16226 := stateFrom [4, 5, 0] 536870946 268435472
def cert16226 : SearchTree := .node [(6, .node [(7, .node []), (9, .node []), (11, .node []), (20, .node []), (21, .node []), (22, .node []), (23, .node [])]), (8, .hole 0), (10, .hole 1), (12, .hole 2), (13, .hole 3), (14, .hole 4), (16, .hole 5), (17, .hole 6), (20, .hole 7), (21, .hole 8), (24, .hole 9), (25, .hole 10), (28, .hole 11)]
theorem tree16226 : Closed state16226 := by
  apply closeTree state16226 [state15950, state15990, state15997, state16038, state16068, state16075, state16082, state16122, state16154, state16180, state16200, state16225] cert16226
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree15950
    · exact tree15990
    · exact tree15997
    · exact tree16038
    · exact tree16068
    · exact tree16075
    · exact tree16082
    · exact tree16122
    · exact tree16154
    · exact tree16180
    · exact tree16200
    · exact tree16225
  · decide
def state16242 := stateFrom [18, 17, 9, 4, 7, 6, 5, 0] 3758227500 536674258
def cert16242 : SearchTree := .node [(19, .node [(16, .node [])])]
theorem tree16242 : Closed state16242 := by
  apply closeTree state16242 [] cert16242
  · simp
  · decide
def state16243 := stateFrom [19, 17, 9, 4, 7, 6, 5, 0] 3758227500 536674258
def cert16243 : SearchTree := .node []
theorem tree16243 : Closed state16243 := by
  apply closeTree state16243 [] cert16243
  · simp
  · decide
def state16244 := stateFrom [17, 9, 4, 7, 6, 5, 0] 3758227500 535838674
def cert16244 : SearchTree := .node [(14, .node [(15, .node [(16, .node [])]), (18, .node [(16, .node [])])]), (15, .node [(19, .node [(16, .node [])])]), (18, .hole 0), (19, .hole 1)]
theorem tree16244 : Closed state16244 := by
  apply closeTree state16244 [state16242, state16243] cert16244
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree16242
    · exact tree16243
  · decide
def state16274 := stateFrom [30, 9, 4, 7, 6, 5, 0] 3758096428 528485330
def cert16274 : SearchTree := .node [(14, .node []), (15, .node []), (27, .node []), (28, .node [])]
theorem tree16274 : Closed state16274 := by
  apply closeTree state16274 [] cert16274
  · simp
  · decide
def state16288 := stateFrom [31, 9, 4, 7, 6, 5, 0] 3758096428 524290002
def cert16288 : SearchTree := .node [(14, .node []), (15, .node []), (26, .node []), (28, .node [])]
theorem tree16288 : Closed state16288 := by
  apply closeTree state16288 [] cert16288
  · simp
  · decide
def state16289 := stateFrom [9, 4, 7, 6, 5, 0] 3758096428 503317202
def cert16289 : SearchTree := .node [(17, .hole 0), (29, .node [(24, .node []), (26, .node [(27, .node [(25, .node [(28, .node [])]), (28, .node [])])]), (27, .node [])]), (30, .hole 1), (31, .hole 2)]
theorem tree16289 : Closed state16289 := by
  apply closeTree state16289 [state16244, state16274, state16288] cert16289
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree16244
    · exact tree16274
    · exact tree16288
  · decide
def state16303 := stateFrom [4, 7, 6, 5, 0] 3758096428 469762258
def cert16303 : SearchTree := .node [(9, .hole 0)]
theorem tree16303 : Closed state16303 := by
  apply closeTree state16303 [state16289] cert16303
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree16289
  · decide
def state16358 := stateFrom [7, 6, 5, 0] 3758096428 201326786
def cert16358 : SearchTree := .node [(4, .hole 0), (9, .node []), (10, .node []), (11, .node []), (22, .node []), (23, .node [])]
theorem tree16358 : Closed state16358 := by
  apply closeTree state16358 [state16303] cert16358
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree16303
  · decide
def state16389 := stateFrom [29, 11, 7, 8, 6, 5, 0] 2952790074 1306815940
def cert16389 : SearchTree := .node [(24, .node [(30, .node [])]), (25, .node [(30, .node [])]), (26, .node []), (30, .node [])]
theorem tree16389 : Closed state16389 := by
  apply closeTree state16389 [] cert16389
  · simp
  · decide
def state16396 := stateFrom [11, 7, 8, 6, 5, 0] 2952790074 1300236740
def cert16396 : SearchTree := .node [(28, .node [(24, .node []), (25, .node []), (27, .node [])]), (29, .hole 0), (31, .node [(26, .node []), (27, .node []), (30, .node [])])]
theorem tree16396 : Closed state16396 := by
  apply closeTree state16396 [state16389] cert16396
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree16389
  · decide
def state16407 := stateFrom [7, 8, 6, 5, 0] 2684354602 1291846084
def cert16407 : SearchTree := .node [(11, .hole 0)]
theorem tree16407 : Closed state16407 := by
  apply closeTree state16407 [state16396] cert16407
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree16396
  · decide
def state16445 := stateFrom [8, 6, 5, 0] 2684354600 1157628228
def cert16445 : SearchTree := .node [(1, .node []), (7, .hole 0), (9, .node []), (11, .node []), (13, .node []), (24, .node [])]
theorem tree16445 : Closed state16445 := by
  apply closeTree state16445 [state16407] cert16445
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree16407
  · decide
end E34C.Sorted16x2

namespace E34C.Sorted16x2
set_option maxRecDepth 10000
def state16499 := stateFrom [10, 6, 5, 0] 2818572456 339739728
def cert16499 : SearchTree := .node [(9, .node [(11, .node [(31, .node [(28, .node [])])])]), (11, .node [(13, .node [(31, .node [])])]), (13, .node [])]
theorem tree16499 : Closed state16499 := by
  apply closeTree state16499 [] cert16499
  · simp
  · decide
def state16578 := stateFrom [13, 6, 5, 0] 2701132072 203432128
def cert16578 : SearchTree := .node [(10, .node []), (11, .node [(14, .node [])]), (14, .node []), (16, .node []), (21, .node [])]
theorem tree16578 : Closed state16578 := by
  apply closeTree state16578 [] cert16578
  · simp
  · decide
def state16616 := stateFrom [15, 6, 5, 0] 2688549928 101220928
def cert16616 : SearchTree := .node [(16, .node [])]
theorem tree16616 : Closed state16616 := by
  apply closeTree state16616 [] cert16616
  · simp
  · decide
def state16632 := stateFrom [16, 6, 5, 0] 2686459944 71369792
def cert16632 : SearchTree := .node [(19, .node [])]
theorem tree16632 : Closed state16632 := by
  apply closeTree state16632 [] cert16632
  · simp
  · decide
def state16661 := stateFrom [17, 6, 5, 0] 2685407272 75630656
def cert16661 : SearchTree := .node [(9, .node []), (14, .node []), (18, .node [])]
theorem tree16661 : Closed state16661 := by
  apply closeTree state16661 [] cert16661
  · simp
  · decide
def state16689 := stateFrom [18, 6, 5, 0] 2684911656 68440128
def cert16689 : SearchTree := .node [(11, .node []), (17, .node []), (21, .node []), (23, .node []), (28, .node [])]
theorem tree16689 : Closed state16689 := by
  apply closeTree state16689 [] cert16689
  · simp
  · decide
def state16711 := stateFrom [19, 6, 5, 0] 2684633128 69771328
def cert16711 : SearchTree := .node [(11, .node []), (20, .node []), (22, .node [])]
theorem tree16711 : Closed state16711 := by
  apply closeTree state16711 [] cert16711
  · simp
  · decide
def state16748 := stateFrom [20, 6, 5, 0] 2684485672 68440128
def cert16748 : SearchTree := .node [(4, .node []), (7, .node []), (19, .node []), (21, .node []), (22, .node []), (23, .node []), (25, .node [])]
theorem tree16748 : Closed state16748 := by
  apply closeTree state16748 [] cert16748
  · simp
  · decide
def state16794 := stateFrom [24, 21, 6, 5, 0] 2684698664 86548800
def cert16794 : SearchTree := .node []
theorem tree16794 : Closed state16794 := by
  apply closeTree state16794 [] cert16794
  · simp
  · decide
def state16796 := stateFrom [30, 21, 6, 5, 0] 2709588264 1277731012
def cert16796 : SearchTree := .node []
theorem tree16796 : Closed state16796 := by
  apply closeTree state16796 [] cert16796
  · simp
  · decide
def state16797 := stateFrom [21, 6, 5, 0] 2684420136 69771328
def cert16797 : SearchTree := .node [(4, .node []), (7, .node []), (9, .node []), (11, .node []), (18, .node []), (20, .node []), (22, .node []), (23, .node []), (24, .hole 0), (30, .hole 1)]
theorem tree16797 : Closed state16797 := by
  apply closeTree state16797 [state16794, state16796] cert16797
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree16794
    · exact tree16796
  · decide
def state16839 := stateFrom [22, 6, 5, 0] 2684911656 71369792
def cert16839 : SearchTree := .node [(9, .node []), (11, .node []), (14, .node []), (21, .node []), (25, .node []), (27, .node []), (30, .node [])]
theorem tree16839 : Closed state16839 := by
  apply closeTree state16839 [] cert16839
  · simp
  · decide
def state16884 := stateFrom [23, 6, 5, 0] 2684633128 75630656
def cert16884 : SearchTree := .node [(9, .node []), (11, .node []), (20, .node []), (24, .node []), (26, .node [])]
theorem tree16884 : Closed state16884 := by
  apply closeTree state16884 [] cert16884
  · simp
  · decide
def state16908 := stateFrom [24, 6, 5, 0] 2686459944 84164928
def cert16908 : SearchTree := .node [(9, .node []), (22, .node []), (23, .node []), (27, .node [])]
theorem tree16908 : Closed state16908 := by
  apply closeTree state16908 [] cert16908
  · simp
  · decide
def state16933 := stateFrom [25, 6, 5, 0] 2685407272 101220928
def cert16933 : SearchTree := .node [(9, .node []), (22, .node []), (26, .node []), (28, .node [])]
theorem tree16933 : Closed state16933 := by
  apply closeTree state16933 [] cert16933
  · simp
  · decide
def state16960 := stateFrom [26, 6, 5, 0] 2692745256 68161600
def cert16960 : SearchTree := .node [(17, .node []), (25, .node [])]
theorem tree16960 : Closed state16960 := by
  apply closeTree state16960 [] cert16960
  · simp
  · decide
def state16980 := stateFrom [27, 6, 5, 0] 2688549928 203432128
def cert16980 : SearchTree := .node [(11, .node []), (28, .node []), (30, .node [])]
theorem tree16980 : Closed state16980 := by
  apply closeTree state16980 [] cert16980
  · simp
  · decide
def state16999 := stateFrom [28, 6, 5, 0] 2717909544 339739728
def cert16999 : SearchTree := .node [(11, .node []), (21, .node [])]
theorem tree16999 : Closed state16999 := by
  apply closeTree state16999 [] cert16999
  · simp
  · decide
def state17022 := stateFrom [30, 6, 5, 0] 2818572456 1157628228
def cert17022 : SearchTree := .node [(1, .node [])]
theorem tree17022 : Closed state17022 := by
  apply closeTree state17022 [] cert17022
  · simp
  · decide
def state17023 := stateFrom [6, 5, 0] 2684354600 67108928
def cert17023 : SearchTree := .node [(7, .hole 0), (8, .hole 1), (10, .hole 2), (12, .node [(11, .node []), (15, .node []), (17, .node []), (21, .node [])]), (13, .hole 3), (14, .node [(17, .node [])]), (15, .hole 4), (16, .hole 5), (17, .hole 6), (18, .hole 7), (19, .hole 8), (20, .hole 9), (21, .hole 10), (22, .hole 11), (23, .hole 12), (24, .hole 13), (25, .hole 14), (26, .hole 15), (27, .hole 16), (28, .hole 17), (30, .hole 18)]
theorem tree17023 : Closed state17023 := by
  apply closeTree state17023 [state16358, state16445, state16499, state16578, state16616, state16632, state16661, state16689, state16711, state16748, state16797, state16839, state16884, state16908, state16933, state16960, state16980, state16999, state17022] cert17023
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree16358
    · exact tree16445
    · exact tree16499
    · exact tree16578
    · exact tree16616
    · exact tree16632
    · exact tree16661
    · exact tree16689
    · exact tree16711
    · exact tree16748
    · exact tree16797
    · exact tree16839
    · exact tree16884
    · exact tree16908
    · exact tree16933
    · exact tree16960
    · exact tree16980
    · exact tree16999
    · exact tree17022
  · decide
def state17081 := stateFrom [13, 10, 9, 8, 5, 0] 4026531900 190850946
def cert17081 : SearchTree := .node [(28, .node []), (29, .node []), (30, .node []), (31, .node [])]
theorem tree17081 : Closed state17081 := by
  apply closeTree state17081 [] cert17081
  · simp
  · decide
def state17086 := stateFrom [10, 9, 8, 5, 0] 4026531900 188745602
def cert17086 : SearchTree := .node [(12, .node [(28, .node []), (29, .node []), (30, .node []), (31, .node [])]), (13, .hole 0)]
theorem tree17086 : Closed state17086 := by
  apply closeTree state17086 [state17081] cert17086
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree17081
  · decide
def state17107 := stateFrom [9, 8, 5, 0] 805306416 50332418
def cert17107 : SearchTree := .node [(2, .node []), (10, .hole 0), (12, .node [(25, .node [])]), (13, .node []), (24, .node []), (25, .node [])]
theorem tree17107 : Closed state17107 := by
  apply closeTree state17107 [state17086] cert17107
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree17086
  · decide
def state17157 := stateFrom [16, 8, 5, 0] 538976288 16843008
def cert17157 : SearchTree := .node [(1, .node []), (2, .node []), (6, .node []), (12, .node [])]
theorem tree17157 : Closed state17157 := by
  apply closeTree state17157 [] cert17157
  · simp
  · decide
def state17217 := stateFrom [21, 8, 5, 0] 536936480 18882816
def cert17217 : SearchTree := .node [(1, .node [(24, .node [])]), (2, .node []), (6, .node []), (9, .node [(24, .node [])]), (24, .node [])]
theorem tree17217 : Closed state17217 := by
  apply closeTree state17217 [] cert17217
  · simp
  · decide
end E34C.Sorted16x2
