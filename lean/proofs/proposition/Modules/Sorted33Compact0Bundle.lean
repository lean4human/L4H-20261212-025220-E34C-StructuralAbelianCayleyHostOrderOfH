import Sorted33CompactBase

namespace E34C.Sorted33
set_option maxRecDepth 10000
def state52 := stateFrom [5, 4, 2, 1, 0] 5368709130 2952790068
def cert52 : SearchTree := .node [(20, .node [(15, .node [(14, .node [])]), (30, .node [(13, .node []), (14, .node [])])]), (21, .node [(14, .node [])])]
theorem tree52 : Closed state52 := by
  apply closeTree state52 [] cert52
  · simp
  · decide
def state120 := stateFrom [17, 4, 2, 1, 0] 5370060810 2684551188
def cert120 : SearchTree := .node []
theorem tree120 : Closed state120 := by
  apply closeTree state120 [] cert120
  · simp
  · decide
def state125 := stateFrom [20, 4, 2, 1, 0] 5369200650 2685952020
def cert125 : SearchTree := .node []
theorem tree125 : Closed state125 := by
  apply closeTree state125 [] cert125
  · simp
  · decide
def state129 := stateFrom [21, 4, 2, 1, 0] 5369446410 2687512596
def cert129 : SearchTree := .node []
theorem tree129 : Closed state129 := by
  apply closeTree state129 [] cert129
  · simp
  · decide
def state132 := stateFrom [22, 4, 2, 1, 0] 5370060810 2690652180
def cert132 : SearchTree := .node []
theorem tree132 : Closed state132 := by
  apply closeTree state132 [] cert132
  · simp
  · decide
def state134 := stateFrom [24, 4, 2, 1, 0] 5373962250 2709521940
def cert134 : SearchTree := .node []
theorem tree134 : Closed state134 := by
  apply closeTree state134 [] cert134
  · simp
  · decide
def state135 := stateFrom [25, 4, 2, 1, 0] 5379200010 2734686996
def cert135 : SearchTree := .node []
theorem tree135 : Closed state135 := by
  apply closeTree state135 [] cert135
  · simp
  · decide
def state136 := stateFrom [26, 4, 2, 1, 0] 5389683210 2785018260
def cert136 : SearchTree := .node []
theorem tree136 : Closed state136 := by
  apply closeTree state136 [] cert136
  · simp
  · decide
def state137 := stateFrom [27, 4, 2, 1, 0] 5410653450 2885681364
def cert137 : SearchTree := .node []
theorem tree137 : Closed state137 := by
  apply closeTree state137 [] cert137
  · simp
  · decide
def state138 := stateFrom [28, 4, 2, 1, 0] 5452595850 3087007860
def cert138 : SearchTree := .node []
theorem tree138 : Closed state138 := by
  apply closeTree state138 [] cert138
  · simp
  · decide
def state139 := stateFrom [29, 4, 2, 1, 0] 5536481610 2952790068
def cert139 : SearchTree := .node []
theorem tree139 : Closed state139 := by
  apply closeTree state139 [] cert139
  · simp
  · decide
def state140 := stateFrom [4, 2, 1, 0] 5368709130 2684354580
def cert140 : SearchTree := .node [(5, .hole 0), (7, .node []), (9, .node []), (10, .node []), (11, .node []), (13, .node []), (14, .node []), (15, .node []), (16, .node []), (17, .hole 1), (20, .hole 2), (21, .hole 3), (22, .hole 4), (24, .hole 5), (25, .hole 6), (26, .hole 7), (27, .hole 8), (28, .hole 9), (29, .hole 10)]
theorem tree140 : Closed state140 := by
  apply closeTree state140 [state52, state120, state125, state129, state132, state134, state135, state136, state137, state138, state139] cert140
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree52
    · exact tree120
    · exact tree125
    · exact tree129
    · exact tree132
    · exact tree134
    · exact tree135
    · exact tree136
    · exact tree137
    · exact tree138
    · exact tree139
  · decide
def state199 := stateFrom [21, 5, 2, 1, 0] 4832575506 3492818988
def cert199 : SearchTree := .node []
theorem tree199 : Closed state199 := by
  apply closeTree state199 [] cert199
  · simp
  · decide
def state201 := stateFrom [22, 5, 2, 1, 0] 4833091602 3495958572
def cert201 : SearchTree := .node []
theorem tree201 : Closed state201 := by
  apply closeTree state201 [] cert201
  · simp
  · decide
def state205 := stateFrom [26, 5, 2, 1, 0] 4850717202 3590324652
def cert205 : SearchTree := .node []
theorem tree205 : Closed state205 := by
  apply closeTree state205 [] cert205
  · simp
  · decide
def state208 := stateFrom [31, 5, 2, 1, 0] 4898947218 3489660972
def cert208 : SearchTree := .node []
theorem tree208 : Closed state208 := by
  apply closeTree state208 [] cert208
  · simp
  · decide
def state209 := stateFrom [5, 2, 1, 0] 4831838226 3489660972
def cert209 : SearchTree := .node [(6, .node [(31, .node [(29, .node [(21, .node []), (22, .node [])])])]), (9, .node []), (17, .node []), (20, .node []), (21, .hole 0), (22, .hole 1), (26, .hole 2), (31, .hole 3)]
theorem tree209 : Closed state209 := by
  apply closeTree state209 [state199, state201, state205, state208] cert209
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree199
    · exact tree201
    · exact tree205
    · exact tree208
  · decide
def state262 := stateFrom [13, 6, 2, 1, 0] 4634708130 2821730388
def cert262 : SearchTree := .node []
theorem tree262 : Closed state262 := by
  apply closeTree state262 [] cert262
  · simp
  · decide
def state268 := stateFrom [15, 6, 2, 1, 0] 4581237282 2819407956
def cert268 : SearchTree := .node []
theorem tree268 : Closed state268 := by
  apply closeTree state268 [] cert268
  · simp
  · decide
def state272 := stateFrom [16, 6, 2, 1, 0] 4572333090 2819063892
def cert272 : SearchTree := .node []
theorem tree272 : Closed state272 := by
  apply closeTree state272 [] cert272
  · simp
  · decide
def state277 := stateFrom [17, 6, 2, 1, 0] 4567894050 2818768980
def cert277 : SearchTree := .node []
theorem tree277 : Closed state277 := by
  apply closeTree state277 [] cert277
  · simp
  · decide
def state281 := stateFrom [19, 6, 2, 1, 0] 4564656162 2819407956
def cert281 : SearchTree := .node []
theorem tree281 : Closed state281 := by
  apply closeTree state281 [] cert281
  · simp
  · decide
def state284 := stateFrom [21, 6, 2, 1, 0] 4564238370 2821730388
def cert284 : SearchTree := .node []
theorem tree284 : Closed state284 := by
  apply closeTree state284 [] cert284
  · simp
  · decide
def state288 := stateFrom [23, 6, 2, 1, 0] 4565700642 2831158356
def cert288 : SearchTree := .node []
theorem tree288 : Closed state288 := by
  apply closeTree state288 [] cert288
  · simp
  · decide
def state290 := stateFrom [25, 6, 2, 1, 0] 4572333090 2868904788
def cert290 : SearchTree := .node []
theorem tree290 : Closed state290 := by
  apply closeTree state290 [] cert290
  · simp
  · decide
def state293 := stateFrom [30, 6, 2, 1, 0] 4580180514 3892314204
def cert293 : SearchTree := .node []
theorem tree293 : Closed state293 := by
  apply closeTree state293 [] cert293
  · simp
  · decide
def state294 := stateFrom [6, 2, 1, 0] 4563402786 2818572372
def cert294 : SearchTree := .node [(7, .node [(23, .node [])]), (9, .node []), (11, .node [(30, .node [(14, .node []), (19, .node []), (24, .node [])])]), (13, .hole 0), (15, .hole 1), (16, .hole 2), (17, .hole 3), (19, .hole 4), (21, .hole 5), (23, .hole 6), (25, .hole 7), (30, .hole 8)]
theorem tree294 : Closed state294 := by
  apply closeTree state294 [state262, state268, state272, state277, state281, state284, state288, state290, state293] cert294
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree262
    · exact tree268
    · exact tree272
    · exact tree277
    · exact tree281
    · exact tree284
    · exact tree288
    · exact tree290
    · exact tree293
  · decide
def state345 := stateFrom [8, 7, 2, 1, 0] 4429185090 2516582820
def cert345 : SearchTree := .node [(24, .node [(11, .node []), (22, .node [(5, .node [])])]), (29, .node [(11, .node []), (21, .node [])])]
theorem tree345 : Closed state345 := by
  apply closeTree state345 [] cert345
  · simp
  · decide
def state406 := stateFrom [27, 29, 13, 7, 2, 1, 0] 4433578050 3057152436
def cert406 : SearchTree := .node [(5, .node []), (10, .node [])]
theorem tree406 : Closed state406 := by
  apply closeTree state406 [] cert406
  · simp
  · decide
def state408 := stateFrom [29, 13, 7, 2, 1, 0] 4433578050 3023057076
def cert408 : SearchTree := .node [(11, .node [(5, .node [])]), (16, .node [(5, .node [])]), (22, .node [(5, .node [])]), (27, .hole 0)]
theorem tree408 : Closed state408 := by
  apply closeTree state408 [state406] cert408
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree406
  · decide
def state410 := stateFrom [13, 7, 2, 1, 0] 4433381442 2486186148
def cert410 : SearchTree := .node [(24, .node [(11, .node [(5, .node [])]), (16, .node []), (22, .node [(5, .node [])])]), (29, .hole 0)]
theorem tree410 : Closed state410 := by
  apply closeTree state410 [state408] cert410
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree408
  · decide
def state436 := stateFrom [29, 7, 2, 1, 0] 4433381442 3019899060
def cert436 : SearchTree := .node []
theorem tree436 : Closed state436 := by
  apply closeTree state436 [] cert436
  · simp
  · decide
def state437 := stateFrom [31, 7, 2, 1, 0] 4982833746 3556769964
def cert437 : SearchTree := .node []
theorem tree437 : Closed state437 := by
  apply closeTree state437 [] cert437
  · simp
  · decide
def state438 := stateFrom [7, 2, 1, 0] 4429185090 2483028132
def cert438 : SearchTree := .node [(3, .node []), (8, .hole 0), (10, .node []), (13, .hole 1), (15, .node []), (19, .node []), (21, .node []), (22, .node []), (23, .node []), (24, .node []), (29, .hole 2), (31, .hole 3)]
theorem tree438 : Closed state438 := by
  apply closeTree state438 [state345, state410, state436, state437] cert438
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree345
    · exact tree410
    · exact tree436
    · exact tree437
  · decide
def state490 := stateFrom [26, 22, 9, 8, 2, 1, 0] 4363673730 2875693908
def cert490 : SearchTree := .node [(6, .node [(12, .node [])]), (12, .node [])]
theorem tree490 : Closed state490 := by
  apply closeTree state490 [] cert490
  · simp
  · decide
def state501 := stateFrom [22, 9, 8, 2, 1, 0] 4363673730 2338331460
def cert501 : SearchTree := .node [(13, .node [(6, .node [(12, .node [])]), (12, .node [])]), (19, .node [(6, .node [])]), (26, .hole 0), (32, .node [(6, .node [])])]
theorem tree501 : Closed state501 := by
  apply closeTree state501 [state490] cert501
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree490
  · decide
def state539 := stateFrom [26, 28, 9, 8, 2, 1, 0] 4363673730 2600960868
def cert539 : SearchTree := .node [(6, .node [(12, .node [])]), (12, .node [])]
theorem tree539 : Closed state539 := by
  apply closeTree state539 [] cert539
  · simp
  · decide
def state552 := stateFrom [28, 9, 8, 2, 1, 0] 4363673730 2600469348
def cert552 : SearchTree := .node [(13, .node [(6, .node [(12, .node [])]), (12, .node [])]), (19, .node [(6, .node [])]), (26, .hole 0), (32, .node [(6, .node [])])]
theorem tree552 : Closed state552 := by
  apply closeTree state552 [state539] cert552
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree539
  · decide
def state555 := stateFrom [9, 8, 2, 1, 0] 4362076290 2332033860
def cert555 : SearchTree := .node [(22, .hole 0), (25, .node []), (28, .hole 1)]
theorem tree555 : Closed state555 := by
  apply closeTree state555 [state501, state552] cert555
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree501
    · exact tree552
  · decide
end E34C.Sorted33

namespace E34C.Sorted33
set_option maxRecDepth 10000
def state583 := stateFrom [13, 28, 15, 8, 2, 1, 0] 4363133058 2590824804
def cert583 : SearchTree := .node [(6, .node [(12, .node [(5, .node []), (19, .node [])])]), (12, .node [])]
theorem tree583 : Closed state583 := by
  apply closeTree state583 [] cert583
  · simp
  · decide
def state611 := stateFrom [26, 28, 15, 8, 2, 1, 0] 4363133058 2605501284
def cert611 : SearchTree := .node [(5, .node []), (6, .node [(25, .node [(5, .node [])])]), (19, .node [(25, .node [(12, .node [])])]), (25, .node [])]
theorem tree611 : Closed state611 := by
  apply closeTree state611 [] cert611
  · simp
  · decide
def state634 := stateFrom [19, 32, 28, 15, 8, 2, 1, 0] 4363133058 4216310652
def cert634 : SearchTree := .node [(25, .node [(18, .node [])]), (31, .node [])]
theorem tree634 : Closed state634 := by
  apply closeTree state634 [] cert634
  · simp
  · decide
def state639 := stateFrom [25, 32, 28, 15, 8, 2, 1, 0] 4363133058 4220503932
def cert639 : SearchTree := .node [(31, .node [])]
theorem tree639 : Closed state639 := by
  apply closeTree state639 [] cert639
  · simp
  · decide
def state640 := stateFrom [31, 32, 28, 15, 8, 2, 1, 0] 4363133058 4220503932
def cert640 : SearchTree := .node []
theorem tree640 : Closed state640 := by
  apply closeTree state640 [] cert640
  · simp
  · decide
def state641 := stateFrom [32, 28, 15, 8, 2, 1, 0] 4363133058 4212114300
def cert641 : SearchTree := .node [(6, .node [(12, .node [(5, .node [])]), (25, .node [(5, .node [])]), (31, .node [])]), (12, .node [(31, .node [])]), (19, .hole 0), (25, .hole 1), (31, .hole 2)]
theorem tree641 : Closed state641 := by
  apply closeTree state641 [state634, state639, state640] cert641
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree634
    · exact tree639
    · exact tree640
  · decide
def state642 := stateFrom [28, 15, 8, 2, 1, 0] 4363133058 2584527204
def cert642 : SearchTree := .node [(12, .node [(24, .node []), (25, .node [])]), (13, .hole 0), (20, .node [(19, .node [])]), (26, .hole 1), (32, .hole 2)]
theorem tree642 : Closed state642 := by
  apply closeTree state642 [state583, state611, state641] cert642
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree583
    · exact tree611
    · exact tree641
  · decide
def state644 := stateFrom [15, 8, 2, 1, 0] 4363133058 2316091716
def cert644 : SearchTree := .node [(28, .hole 0)]
theorem tree644 : Closed state644 := by
  apply closeTree state644 [state642] cert644
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree642
  · decide
def state670 := stateFrom [25, 8, 2, 1, 0] 4370662530 2332033860
def cert670 : SearchTree := .node []
theorem tree670 : Closed state670 := by
  apply closeTree state670 [] cert670
  · simp
  · decide
def state671 := stateFrom [28, 8, 2, 1, 0] 4363133058 2583691620
def cert671 : SearchTree := .node []
theorem tree671 : Closed state671 := by
  apply closeTree state671 [] cert671
  · simp
  · decide
def state674 := stateFrom [8, 2, 1, 0] 4362076290 2315256132
def cert674 : SearchTree := .node [(3, .node []), (5, .node []), (9, .hole 0), (11, .node []), (15, .hole 1), (17, .node []), (19, .node []), (20, .node []), (22, .node []), (24, .node []), (25, .hole 2), (28, .hole 3)]
theorem tree674 : Closed state674 := by
  apply closeTree state674 [state555, state644, state670, state671] cert674
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree555
    · exact tree644
    · exact tree670
    · exact tree671
  · decide
def state734 := stateFrom [10, 9, 2, 1, 0] 4328521986 2239760004
def cert734 : SearchTree := .node [(27, .node [(15, .node [(7, .node []), (31, .node [])]), (32, .node [(7, .node []), (31, .node [])])])]
theorem tree734 : Closed state734 := by
  apply closeTree state734 [] cert734
  · simp
  · decide
def state760 := stateFrom [19, 9, 2, 1, 0] 4337108226 2232205956
def cert760 : SearchTree := .node []
theorem tree760 : Closed state760 := by
  apply closeTree state760 [] cert760
  · simp
  · decide
def state763 := stateFrom [22, 9, 2, 1, 0] 4329578754 2237667972
def cert763 : SearchTree := .node []
theorem tree763 : Closed state763 := by
  apply closeTree state763 [] cert763
  · simp
  · decide
def state767 := stateFrom [24, 9, 2, 1, 0] 4333013250 2239760004
def cert767 : SearchTree := .node []
theorem tree767 : Closed state767 := by
  apply closeTree state767 [] cert767
  · simp
  · decide
def state769 := stateFrom [27, 9, 2, 1, 0] 4328816898 2365588164
def cert769 : SearchTree := .node []
theorem tree769 : Closed state769 := by
  apply closeTree state769 [] cert769
  · simp
  · decide
def state772 := stateFrom [31, 9, 2, 1, 0] 4869589266 3305112204
def cert772 : SearchTree := .node []
theorem tree772 : Closed state772 := by
  apply closeTree state772 [] cert772
  · simp
  · decide
def state773 := stateFrom [9, 2, 1, 0] 4328521986 2231370372
def cert773 : SearchTree := .node [(3, .node []), (6, .node [(10, .node [(29, .node [(28, .node [])])])]), (10, .hole 0), (15, .node []), (17, .node [(27, .node [])]), (19, .hole 1), (22, .hole 2), (24, .hole 3), (27, .hole 4), (31, .hole 5)]
theorem tree773 : Closed state773 := by
  apply closeTree state773 [state734, state760, state763, state767, state769, state772] cert773
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree734
    · exact tree760
    · exact tree763
    · exact tree767
    · exact tree769
    · exact tree772
  · decide
def state823 := stateFrom [7, 10, 2, 1, 0] 5653922346 2390754756
def cert823 : SearchTree := .node []
theorem tree823 : Closed state823 := by
  apply closeTree state823 [] cert823
  · simp
  · decide
def state859 := stateFrom [32, 26, 11, 10, 2, 1, 0] 4312236546 3470794188
def cert859 : SearchTree := .node [(14, .node []), (31, .node [])]
theorem tree859 : Closed state859 := by
  apply closeTree state859 [] cert859
  · simp
  · decide
def state860 := stateFrom [26, 11, 10, 2, 1, 0] 4312236546 2260733316
def cert860 : SearchTree := .node [(15, .node [(30, .node [])]), (24, .node [(6, .node []), (7, .node []), (23, .node [])]), (32, .hole 0)]
theorem tree860 : Closed state860 := by
  apply closeTree state860 [state859] cert860
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree859
  · decide
def state865 := stateFrom [11, 10, 2, 1, 0] 4311745026 2193624324
def cert865 : SearchTree := .node [(23, .node []), (26, .hole 0)]
theorem tree865 : Closed state865 := by
  apply closeTree state865 [state860] cert865
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree860
  · decide
def state871 := stateFrom [13, 10, 2, 1, 0] 5389683210 2192585988
def cert871 : SearchTree := .node []
theorem tree871 : Closed state871 := by
  apply closeTree state871 [] cert871
  · simp
  · decide
def state881 := stateFrom [17, 10, 2, 1, 0] 4379148930 2189624580
def cert881 : SearchTree := .node []
theorem tree881 : Closed state881 := by
  apply closeTree state881 [] cert881
  · simp
  · decide
def state885 := stateFrom [19, 10, 2, 1, 0] 4311941634 2190263556
def cert885 : SearchTree := .node []
theorem tree885 : Closed state885 := by
  apply closeTree state885 [] cert885
  · simp
  · decide
def state888 := stateFrom [21, 10, 2, 1, 0] 4316482050 2192585988
def cert888 : SearchTree := .node []
theorem tree888 : Closed state888 := by
  apply closeTree state888 [] cert888
  · simp
  · decide
def state892 := stateFrom [23, 10, 2, 1, 0] 4314903042 2193624324
def cert892 : SearchTree := .node []
theorem tree892 : Closed state892 := by
  apply closeTree state892 [] cert892
  · simp
  · decide
def state895 := stateFrom [26, 10, 2, 1, 0] 4311941634 2256536964
def cert895 : SearchTree := .node []
theorem tree895 : Closed state895 := by
  apply closeTree state895 [] cert895
  · simp
  · decide
def state896 := stateFrom [28, 10, 2, 1, 0] 4379148930 2592081252
def cert896 : SearchTree := .node []
theorem tree896 : Closed state896 := by
  apply closeTree state896 [] cert896
  · simp
  · decide
def state900 := stateFrom [10, 2, 1, 0] 4311745026 2189427972
def cert900 : SearchTree := .node [(3, .node [(19, .node [(7, .node []), (16, .node []), (24, .node []), (32, .node [(15, .node [])])])]), (6, .node []), (7, .hole 0), (11, .hole 1), (13, .hole 2), (17, .hole 3), (19, .hole 4), (21, .hole 5), (23, .hole 6), (26, .hole 7), (28, .hole 8)]
theorem tree900 : Closed state900 := by
  apply closeTree state900 [state823, state865, state871, state881, state885, state888, state892, state895, state896] cert900
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree823
    · exact tree865
    · exact tree871
    · exact tree881
    · exact tree885
    · exact tree888
    · exact tree892
    · exact tree895
    · exact tree896
  · decide
def state967 := stateFrom [12, 11, 2, 1, 0] 4303356930 2170558980
def cert967 : SearchTree := .node [(25, .node [(19, .node [(29, .node [])]), (23, .node [(4, .node [])])])]
theorem tree967 : Closed state967 := by
  apply closeTree state967 [] cert967
  · simp
  · decide
def state990 := stateFrom [19, 11, 2, 1, 0] 4337108226 2169293316
def cert990 : SearchTree := .node [(27, .node [(8, .node []), (16, .node [])])]
theorem tree990 : Closed state990 := by
  apply closeTree state990 [] cert990
  · simp
  · decide
def state994 := stateFrom [21, 11, 2, 1, 0] 4303897602 2171615748
def cert994 : SearchTree := .node []
theorem tree994 : Closed state994 := by
  apply closeTree state994 [] cert994
  · simp
  · decide
def state1012 := stateFrom [25, 11, 2, 1, 0] 4303897602 2202012420
def cert1012 : SearchTree := .node [(30, .node [(5, .node []), (19, .node [])])]
theorem tree1012 : Closed state1012 := by
  apply closeTree state1012 [] cert1012
  · simp
  · decide
def state1014 := stateFrom [27, 11, 2, 1, 0] 4337108226 2369784516
def cert1014 : SearchTree := .node []
theorem tree1014 : Closed state1014 := by
  apply closeTree state1014 [] cert1014
  · simp
  · decide
def state1015 := stateFrom [28, 11, 2, 1, 0] 4370662530 2571111012
def cert1015 : SearchTree := .node []
theorem tree1015 : Closed state1015 := by
  apply closeTree state1015 [] cert1015
  · simp
  · decide
def state1017 := stateFrom [30, 11, 2, 1, 0] 4572333090 3779070492
def cert1017 : SearchTree := .node []
theorem tree1017 : Closed state1017 := by
  apply closeTree state1017 [] cert1017
  · simp
  · decide
def state1019 := stateFrom [11, 2, 1, 0] 4303356930 2168457732
def cert1019 : SearchTree := .node [(3, .node [(19, .node [(8, .node []), (16, .node [])])]), (5, .node []), (7, .node []), (12, .hole 0), (14, .node []), (16, .node []), (19, .hole 1), (21, .hole 2), (25, .hole 3), (27, .hole 4), (28, .hole 5), (30, .hole 6)]
theorem tree1019 : Closed state1019 := by
  apply closeTree state1019 [state967, state990, state994, state1012, state1014, state1015, state1017] cert1019
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree967
    · exact tree990
    · exact tree994
    · exact tree1012
    · exact tree1014
    · exact tree1015
    · exact tree1017
  · decide
end E34C.Sorted33
