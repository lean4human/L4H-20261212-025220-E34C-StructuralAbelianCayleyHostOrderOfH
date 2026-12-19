import Sorted30CompactBase

namespace E34C.Sorted30
set_option maxRecDepth 10000
def state85 := stateFrom [5, 2, 1, 0] 603979794 436207660
def cert85 : SearchTree := .node [(6, .node []), (9, .node []), (28, .node [])]
theorem tree85 : Closed state85 := by
  apply closeTree state85 [] cert85
  · simp
  · decide
def state117 := stateFrom [6, 2, 1, 0] 570425378 352321620
def cert117 : SearchTree := .node [(7, .node []), (11, .node []), (19, .node []), (21, .node []), (27, .node [])]
theorem tree117 : Closed state117 := by
  apply closeTree state117 [] cert117
  · simp
  · decide
def state168 := stateFrom [26, 7, 2, 1, 0] 554174530 377487540
def cert168 : SearchTree := .node []
theorem tree168 : Closed state168 := by
  apply closeTree state168 [] cert168
  · simp
  · decide
def state170 := stateFrom [7, 2, 1, 0] 553648194 310378660
def cert170 : SearchTree := .node [(3, .node []), (8, .node [(20, .node [(12, .node [])]), (26, .node [(24, .node [])])]), (13, .node []), (20, .node []), (26, .hole 0)]
theorem tree170 : Closed state170 := by
  apply closeTree state170 [state168] cert170
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree168
  · decide
def state214 := stateFrom [8, 2, 1, 0] 545259650 289407300
def cert214 : SearchTree := .node [(3, .node []), (5, .node []), (9, .node []), (15, .node []), (17, .node []), (20, .node []), (25, .node [])]
theorem tree214 : Closed state214 := by
  apply closeTree state214 [] cert214
  · simp
  · decide
def state252 := stateFrom [29, 24, 10, 9, 2, 1, 0] 541180162 465047276
def cert252 : SearchTree := .node [(7, .node []), (13, .node [])]
theorem tree252 : Closed state252 := by
  apply closeTree state252 [] cert252
  · simp
  · decide
def state253 := stateFrom [24, 10, 9, 2, 1, 0] 541180162 296748740
def cert253 : SearchTree := .node [(14, .node [(28, .node [])]), (22, .node [(6, .node []), (7, .node []), (21, .node [])]), (29, .hole 0)]
theorem tree253 : Closed state253 := by
  apply closeTree state253 [state252] cert253
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree252
  · decide
def state257 := stateFrom [10, 9, 2, 1, 0] 541065474 279971460
def cert257 : SearchTree := .node [(24, .hole 0)]
theorem tree257 : Closed state257 := by
  apply closeTree state257 [state253] cert257
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree253
  · decide
def state275 := stateFrom [9, 2, 1, 0] 541065474 278921860
def cert275 : SearchTree := .node [(3, .node []), (6, .node []), (10, .hole 0), (17, .node []), (21, .node []), (24, .node [])]
theorem tree275 : Closed state275 := by
  apply closeTree state275 [state257] cert275
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree257
  · decide
def state314 := stateFrom [10, 2, 1, 0] 538968578 273679620
def cert314 : SearchTree := .node [(3, .node []), (6, .node []), (11, .node []), (17, .node []), (19, .node []), (23, .node []), (25, .node [])]
theorem tree314 : Closed state314 := by
  apply closeTree state314 [] cert314
  · simp
  · decide
def state346 := stateFrom [11, 2, 1, 0] 537920514 271059460
def cert346 : SearchTree := .node [(3, .node []), (12, .node []), (26, .node [])]
theorem tree346 : Closed state346 := by
  apply closeTree state346 [] cert346
  · simp
  · decide
def state377 := stateFrom [12, 2, 1, 0] 537397250 269751300
def cert377 : SearchTree := .node [(3, .node []), (7, .node []), (13, .node []), (23, .node [])]
theorem tree377 : Closed state377 := by
  apply closeTree state377 [] cert377
  · simp
  · decide
def state420 := stateFrom [20, 13, 2, 1, 0] 545525890 270150660
def cert420 : SearchTree := .node []
theorem tree420 : Closed state420 := by
  apply closeTree state420 [] cert420
  · simp
  · decide
def state422 := stateFrom [23, 13, 2, 1, 0] 540284418 281684356
def cert422 : SearchTree := .node []
theorem tree422 : Closed state422 := by
  apply closeTree state422 [] cert422
  · simp
  · decide
def state423 := stateFrom [25, 13, 2, 1, 0] 545525890 319432804
def cert423 : SearchTree := .node []
theorem tree423 : Closed state423 := by
  apply closeTree state423 [] cert423
  · simp
  · decide
def state426 := stateFrom [13, 2, 1, 0] 537137154 269101060
def cert426 : SearchTree := .node [(3, .node [(23, .node [])]), (8, .node [(14, .node [(24, .node [])])]), (14, .node [(20, .node [(18, .node [])])]), (20, .hole 0), (23, .hole 1), (25, .hole 2)]
theorem tree426 : Closed state426 := by
  apply closeTree state426 [state420, state422, state423] cert426
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree420
    · exact tree422
    · exact tree423
  · decide
def state458 := stateFrom [14, 2, 1, 0] 537010178 268783620
def cert458 : SearchTree := .node [(3, .node []), (8, .node []), (15, .node []), (19, .node []), (23, .node []), (27, .node [])]
theorem tree458 : Closed state458 := by
  apply closeTree state458 [] cert458
  · simp
  · decide
def state492 := stateFrom [15, 2, 1, 0] 536952834 268607492
def cert492 : SearchTree := .node [(3, .node []), (9, .node []), (18, .node []), (24, .node [])]
theorem tree492 : Closed state492 := by
  apply closeTree state492 [] cert492
  · simp
  · decide
def state557 := stateFrom [13, 16, 2, 1, 0] 671647754 268922884
def cert557 : SearchTree := .node []
theorem tree557 : Closed state557 := by
  apply closeTree state557 [] cert557
  · simp
  · decide
def state571 := stateFrom [17, 16, 2, 1, 0] 536903682 268656644
def cert571 : SearchTree := .node [(25, .node [])]
theorem tree571 : Closed state571 := by
  apply closeTree state571 [] cert571
  · simp
  · decide
def state575 := stateFrom [19, 16, 2, 1, 0] 671260682 269309956
def cert575 : SearchTree := .node []
theorem tree575 : Closed state575 := by
  apply closeTree state575 [] cert575
  · simp
  · decide
def state580 := stateFrom [21, 16, 2, 1, 0] 570984482 271664644
def cert580 : SearchTree := .node []
theorem tree580 : Closed state580 := by
  apply closeTree state580 [] cert580
  · simp
  · decide
def state583 := stateFrom [22, 16, 2, 1, 0] 554730562 274809604
def cert583 : SearchTree := .node []
theorem tree583 : Closed state583 := by
  apply closeTree state583 [] cert583
  · simp
  · decide
def state585 := stateFrom [24, 16, 2, 1, 0] 541098242 293683396
def cert585 : SearchTree := .node []
theorem tree585 : Closed state585 := by
  apply closeTree state585 [] cert585
  · simp
  · decide
def state586 := stateFrom [25, 16, 2, 1, 0] 547390082 318849124
def cert586 : SearchTree := .node []
theorem tree586 : Closed state586 := by
  apply closeTree state586 [] cert586
  · simp
  · decide
def state587 := stateFrom [26, 16, 2, 1, 0] 554730562 369180724
def cert587 : SearchTree := .node []
theorem tree587 : Closed state587 := by
  apply closeTree state587 [] cert587
  · simp
  · decide
def state589 := stateFrom [28, 16, 2, 1, 0] 604278802 402735116
def cert589 : SearchTree := .node []
theorem tree589 : Closed state589 := by
  apply closeTree state589 [] cert589
  · simp
  · decide
def state590 := stateFrom [16, 2, 1, 0] 536903682 268517380
def cert590 : SearchTree := .node [(3, .node []), (5, .node []), (6, .node []), (9, .node []), (10, .node [(17, .node [])]), (11, .node []), (12, .node []), (13, .hole 0), (17, .hole 1), (19, .hole 2), (21, .hole 3), (22, .hole 4), (24, .hole 5), (25, .hole 6), (26, .hole 7), (28, .hole 8)]
theorem tree590 : Closed state590 := by
  apply closeTree state590 [state557, state571, state575, state580, state583, state585, state586, state587, state589] cert590
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree557
    · exact tree571
    · exact tree575
    · exact tree580
    · exact tree583
    · exact tree585
    · exact tree586
    · exact tree587
    · exact tree589
  · decide
def state644 := stateFrom [8, 17, 2, 1, 0] 555827778 281190788
def cert644 : SearchTree := .node []
theorem tree644 : Closed state644 := by
  apply closeTree state644 [] cert644
  · simp
  · decide
def state660 := stateFrom [10, 17, 2, 1, 0] 549536130 271754756
def cert660 : SearchTree := .node [(18, .node [(7, .node []), (22, .node [])])]
theorem tree660 : Closed state660 := by
  apply closeTree state660 [] cert660
  · simp
  · decide
def state683 := stateFrom [18, 17, 2, 1, 0] 536952834 268873732
def cert683 : SearchTree := .node [(25, .node [(7, .node []), (22, .node [])])]
theorem tree683 : Closed state683 := by
  apply closeTree state683 [] cert683
  · simp
  · decide
def state686 := stateFrom [20, 17, 2, 1, 0] 671436810 270183428
def cert686 : SearchTree := .node []
theorem tree686 : Closed state686 := by
  apply closeTree state686 [] cert686
  · simp
  · decide
def state691 := stateFrom [23, 17, 2, 1, 0] 555827778 281190788
def cert691 : SearchTree := .node []
theorem tree691 : Closed state691 := by
  apply closeTree state691 [] cert691
  · simp
  · decide
def state692 := stateFrom [25, 17, 2, 1, 0] 549536130 318939236
def cert692 : SearchTree := .node []
theorem tree692 : Closed state692 := by
  apply closeTree state692 [] cert692
  · simp
  · decide
def state696 := stateFrom [17, 2, 1, 0] 536952834 268607492
def cert696 : SearchTree := .node [(3, .node [(10, .node [(7, .node []), (22, .node [])]), (25, .node [(7, .node []), (22, .node [])])]), (5, .node []), (8, .hole 0), (10, .hole 1), (18, .hole 2), (20, .hole 3), (23, .hole 4), (25, .hole 5)]
theorem tree696 : Closed state696 := by
  apply closeTree state696 [state644, state660, state683, state686, state691, state692] cert696
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree644
    · exact tree660
    · exact tree683
    · exact tree686
    · exact tree691
    · exact tree692
  · decide
end E34C.Sorted30

namespace E34C.Sorted30
set_option maxRecDepth 10000
def state743 := stateFrom [18, 2, 1, 0] 537010178 268783620
def cert743 : SearchTree := .node [(3, .node []), (5, .node []), (10, .node []), (15, .node []), (19, .node []), (25, .node [])]
theorem tree743 : Closed state743 := by
  apply closeTree state743 [] cert743
  · simp
  · decide
def state789 := stateFrom [20, 19, 2, 1, 0] 537137154 270150660
def cert789 : SearchTree := .node [(26, .node [(6, .node [])])]
theorem tree789 : Closed state789 := by
  apply closeTree state789 [] cert789
  · simp
  · decide
def state796 := stateFrom [19, 2, 1, 0] 537137154 269101060
def cert796 : SearchTree := .node [(3, .node []), (7, .node []), (11, .node []), (14, .node [(20, .node [(12, .node [])])]), (20, .hole 0), (26, .node [])]
theorem tree796 : Closed state796 := by
  apply closeTree state796 [state789] cert796
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree789
  · decide
def state827 := stateFrom [20, 2, 1, 0] 537397250 269751300
def cert827 : SearchTree := .node [(3, .node []), (9, .node []), (13, .node []), (21, .node []), (26, .node [])]
theorem tree827 : Closed state827 := by
  apply closeTree state827 [] cert827
  · simp
  · decide
def state858 := stateFrom [21, 2, 1, 0] 537920514 271059460
def cert858 : SearchTree := .node [(3, .node []), (6, .node []), (22, .node [])]
theorem tree858 : Closed state858 := by
  apply closeTree state858 [] cert858
  · simp
  · decide
def state884 := stateFrom [22, 2, 1, 0] 538968578 273679620
def cert884 : SearchTree := .node [(3, .node []), (13, .node []), (23, .node []), (27, .node [])]
theorem tree884 : Closed state884 := by
  apply closeTree state884 [] cert884
  · simp
  · decide
def state925 := stateFrom [23, 2, 1, 0] 541065474 278921860
def cert925 : SearchTree := .node [(3, .node [(13, .node [])]), (10, .node []), (13, .node []), (15, .node []), (17, .node []), (24, .node [])]
theorem tree925 : Closed state925 := by
  apply closeTree state925 [] cert925
  · simp
  · decide
def state959 := stateFrom [29, 25, 9, 24, 2, 1, 0] 545374338 527435644
def cert959 : SearchTree := .node [(13, .node []), (22, .node [])]
theorem tree959 : Closed state959 := by
  apply closeTree state959 [] cert959
  · simp
  · decide
def state960 := stateFrom [25, 9, 24, 2, 1, 0] 545374338 325059428
def cert960 : SearchTree := .node [(7, .node [(6, .node []), (21, .node []), (22, .node [])]), (14, .node [(28, .node [])]), (29, .hole 0)]
theorem tree960 : Closed state960 := by
  apply closeTree state960 [state959] cert960
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree959
  · decide
def state962 := stateFrom [9, 24, 2, 1, 0] 545292418 291504964
def cert962 : SearchTree := .node [(25, .hole 0)]
theorem tree962 : Closed state962 := by
  apply closeTree state962 [state960] cert962
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree960
  · decide
def state978 := stateFrom [24, 2, 1, 0] 545259650 289407300
def cert978 : SearchTree := .node [(3, .node []), (9, .hole 0), (13, .node []), (17, .node []), (25, .node []), (28, .node [])]
theorem tree978 : Closed state978 := by
  apply closeTree state978 [state962] cert978
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree962
  · decide
def state1019 := stateFrom [17, 25, 2, 1, 0] 557875522 310599844
def cert1019 : SearchTree := .node []
theorem tree1019 : Closed state1019 := by
  apply closeTree state1019 [] cert1019
  · simp
  · decide
def state1021 := stateFrom [19, 25, 2, 1, 0] 553787458 311171236
def cert1021 : SearchTree := .node []
theorem tree1021 : Closed state1021 := by
  apply closeTree state1021 [] cert1021
  · simp
  · decide
def state1024 := stateFrom [26, 25, 2, 1, 0] 553648194 377487540
def cert1024 : SearchTree := .node []
theorem tree1024 : Closed state1024 := by
  apply closeTree state1024 [] cert1024
  · simp
  · decide
def state1025 := stateFrom [25, 2, 1, 0] 553648194 310378660
def cert1025 : SearchTree := .node [(3, .node []), (8, .node [(26, .node [(6, .node [])])]), (10, .node []), (14, .node [(26, .node [(18, .node [])])]), (17, .hole 0), (19, .hole 1), (26, .hole 2)]
theorem tree1025 : Closed state1025 := by
  apply closeTree state1025 [state1019, state1021, state1024] cert1025
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree1019
    · exact tree1021
    · exact tree1024
  · decide
def state1063 := stateFrom [26, 2, 1, 0] 570425378 352321620
def cert1063 : SearchTree := .node [(3, .node []), (7, .node []), (11, .node []), (14, .node []), (21, .node []), (27, .node [])]
theorem tree1063 : Closed state1063 := by
  apply closeTree state1063 [] cert1063
  · simp
  · decide
def state1098 := stateFrom [27, 2, 1, 0] 603979794 436207660
def cert1098 : SearchTree := .node [(3, .node []), (6, .node []), (23, .node []), (28, .node [])]
theorem tree1098 : Closed state1098 := by
  apply closeTree state1098 [] cert1098
  · simp
  · decide
def state1130 := stateFrom [28, 2, 1, 0] 671088650 335544340
def cert1130 : SearchTree := .node [(5, .node []), (15, .node []), (25, .node [])]
theorem tree1130 : Closed state1130 := by
  apply closeTree state1130 [] cert1130
  · simp
  · decide
def state1131 := stateFrom [2, 1, 0] 536870914 268435460
def cert1131 : SearchTree := .node [(4, .node [(5, .node [(19, .node [])]), (7, .node []), (18, .node []), (19, .node []), (26, .node [])]), (5, .hole 0), (6, .hole 1), (7, .hole 2), (8, .hole 3), (9, .hole 4), (10, .hole 5), (11, .hole 6), (12, .hole 7), (13, .hole 8), (14, .hole 9), (15, .hole 10), (16, .hole 11), (17, .hole 12), (18, .hole 13), (19, .hole 14), (20, .hole 15), (21, .hole 16), (22, .hole 17), (23, .hole 18), (24, .hole 19), (25, .hole 20), (26, .hole 21), (27, .hole 22), (28, .hole 23)]
theorem tree1131 : Closed state1131 := by
  apply closeTree state1131 [state85, state117, state170, state214, state275, state314, state346, state377, state426, state458, state492, state590, state696, state743, state796, state827, state858, state884, state925, state978, state1025, state1063, state1098, state1130] cert1131
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree85
    · exact tree117
    · exact tree170
    · exact tree214
    · exact tree275
    · exact tree314
    · exact tree346
    · exact tree377
    · exact tree426
    · exact tree458
    · exact tree492
    · exact tree590
    · exact tree696
    · exact tree743
    · exact tree796
    · exact tree827
    · exact tree858
    · exact tree884
    · exact tree925
    · exact tree978
    · exact tree1025
    · exact tree1063
    · exact tree1098
    · exact tree1130
  · decide
def state1218 := stateFrom [7, 3, 1, 0] 822083654 209715352
def cert1218 : SearchTree := .node [(5, .node []), (8, .node []), (9, .node [])]
theorem tree1218 : Closed state1218 := by
  apply closeTree state1218 [] cert1218
  · simp
  · decide
def state1241 := stateFrom [8, 3, 1, 0] 813695110 171966760
def cert1241 : SearchTree := .node [(9, .node []), (10, .node [])]
theorem tree1241 : Closed state1241 := by
  apply closeTree state1241 [] cert1241
  · simp
  · decide
def state1269 := stateFrom [9, 3, 1, 0] 809500934 153092680
def cert1269 : SearchTree := .node [(4, .node []), (7, .node []), (10, .node []), (11, .node [])]
theorem tree1269 : Closed state1269 := by
  apply closeTree state1269 [] cert1269
  · simp
  · decide
def state1293 := stateFrom [10, 3, 1, 0] 807404038 143656072
def cert1293 : SearchTree := .node [(11, .node []), (12, .node [])]
theorem tree1293 : Closed state1293 := by
  apply closeTree state1293 [] cert1293
  · simp
  · decide
def state1320 := stateFrom [11, 3, 1, 0] 806355974 138938632
def cert1320 : SearchTree := .node [(12, .node [(13, .node [])]), (13, .node []), (23, .node [])]
theorem tree1320 : Closed state1320 := by
  apply closeTree state1320 [] cert1320
  · simp
  · decide
def state1357 := stateFrom [23, 12, 3, 1, 0] 806882310 149164936
def cert1357 : SearchTree := .node []
theorem tree1357 : Closed state1357 := by
  apply closeTree state1357 [] cert1357
  · simp
  · decide
def state1361 := stateFrom [12, 3, 1, 0] 805832710 136581640
def cert1361 : SearchTree := .node [(13, .node [(14, .node []), (23, .node [])]), (14, .node []), (22, .node [(23, .node [(19, .node [(9, .node [])])])]), (23, .hole 0)]
theorem tree1361 : Closed state1361 := by
  apply closeTree state1361 [state1357] cert1361
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1357
  · decide
end E34C.Sorted30
