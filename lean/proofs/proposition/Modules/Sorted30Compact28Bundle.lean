import Sorted30Compact26Bundle

namespace E34C.Sorted30
set_option maxRecDepth 10000
def state20252 := stateFrom [11, 4, 6, 0] 318767204 76023952
def cert20252 : SearchTree := .node [(9, .node [(10, .node [])]), (10, .node [])]
theorem tree20252 : Closed state20252 := by
  apply closeTree state20252 [] cert20252
  · simp
  · decide
def state20283 := stateFrom [12, 4, 6, 0] 285212740 71569680
def cert20283 : SearchTree := .node [(10, .node []), (14, .node []), (18, .node []), (23, .node [])]
theorem tree20283 : Closed state20283 := by
  apply closeTree state20283 [] cert20283
  · simp
  · decide
def state20318 := stateFrom [14, 4, 6, 0] 289407300 68240400
def cert20318 : SearchTree := .node [(16, .node []), (26, .node [])]
theorem tree20318 : Closed state20318 := by
  apply closeTree state20318 [] cert20318
  · simp
  · decide
def state20335 := stateFrom [15, 4, 6, 0] 287310404 67667984
def cert20335 : SearchTree := .node [(13, .node [])]
theorem tree20335 : Closed state20335 := by
  apply closeTree state20335 [] cert20335
  · simp
  · decide
def state20353 := stateFrom [16, 4, 6, 0] 286262340 67457040
def cert20353 : SearchTree := .node [(14, .node [])]
theorem tree20353 : Closed state20353 := by
  apply closeTree state20353 [] cert20353
  · simp
  · decide
def state20376 := stateFrom [17, 4, 6, 0] 285739076 67248144
def cert20376 : SearchTree := .node [(15, .node []), (23, .node [])]
theorem tree20376 : Closed state20376 := by
  apply closeTree state20376 [] cert20376
  · simp
  · decide
def state20402 := stateFrom [19, 4, 6, 0] 285352004 67667984
def cert20402 : SearchTree := .node [(10, .node []), (21, .node []), (25, .node [])]
theorem tree20402 : Closed state20402 := by
  apply closeTree state20402 [] cert20402
  · simp
  · decide
def state20429 := stateFrom [21, 4, 6, 0] 285245508 69345808
def cert20429 : SearchTree := .node [(10, .node []), (19, .node []), (23, .node []), (27, .node [])]
theorem tree20429 : Closed state20429 := by
  apply closeTree state20429 [] cert20429
  · simp
  · decide
def state20441 := stateFrom [22, 4, 6, 0] 285294660 71569680
def cert20441 : SearchTree := .node []
theorem tree20441 : Closed state20441 := by
  apply closeTree state20441 [] cert20441
  · simp
  · decide
def state20465 := stateFrom [23, 4, 6, 0] 285352004 76023952
def cert20465 : SearchTree := .node [(10, .node [(25, .node [])]), (21, .node []), (25, .node [])]
theorem tree20465 : Closed state20465 := by
  apply closeTree state20465 [] cert20465
  · simp
  · decide
def state20482 := stateFrom [25, 4, 6, 0] 285739076 102761008
def cert20482 : SearchTree := .node [(10, .node []), (23, .node [])]
theorem tree20482 : Closed state20482 := by
  apply closeTree state20482 [] cert20482
  · simp
  · decide
def state20501 := stateFrom [26, 4, 6, 0] 286262340 71303440
def cert20501 : SearchTree := .node [(14, .node [])]
theorem tree20501 : Closed state20501 := by
  apply closeTree state20501 [] cert20501
  · simp
  · decide
def state20514 := stateFrom [27, 4, 6, 0] 287310404 209715352
def cert20514 : SearchTree := .node [(25, .node [])]
theorem tree20514 : Closed state20514 := by
  apply closeTree state20514 [] cert20514
  · simp
  · decide
def state20527 := stateFrom [29, 4, 6, 0] 293601476 637534258
def cert20527 : SearchTree := .node [(27, .node [])]
theorem tree20527 : Closed state20527 := by
  apply closeTree state20527 [] cert20527
  · simp
  · decide
def state20528 := stateFrom [4, 6, 0] 285212740 67108880
def cert20528 : SearchTree := .node [(7, .node [(9, .node [])]), (8, .hole 0), (9, .node [(7, .node []), (10, .node [])]), (11, .hole 1), (12, .hole 2), (13, .node [(11, .node []), (19, .node [])]), (14, .hole 3), (15, .hole 4), (16, .hole 5), (17, .hole 6), (19, .hole 7), (21, .hole 8), (22, .hole 9), (23, .hole 10), (25, .hole 11), (26, .hole 12), (27, .hole 13), (29, .hole 14)]
theorem tree20528 : Closed state20528 := by
  apply closeTree state20528 [state20206, state20252, state20283, state20318, state20335, state20353, state20376, state20402, state20429, state20441, state20465, state20482, state20501, state20514, state20527] cert20528
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree20206
    · exact tree20252
    · exact tree20283
    · exact tree20318
    · exact tree20335
    · exact tree20353
    · exact tree20376
    · exact tree20402
    · exact tree20429
    · exact tree20441
    · exact tree20465
    · exact tree20482
    · exact tree20501
    · exact tree20514
    · exact tree20527
  · decide
def state20606 := stateFrom [8, 5, 6, 0] 822083654 171966760
def cert20606 : SearchTree := .node [(9, .node [])]
theorem tree20606 : Closed state20606 := by
  apply closeTree state20606 [] cert20606
  · simp
  · decide
def state20631 := stateFrom [9, 5, 6, 0] 687865930 102761008
def cert20631 : SearchTree := .node [(8, .node []), (11, .node [])]
theorem tree20631 : Closed state20631 := by
  apply closeTree state20631 [] cert20631
  · simp
  · decide
def state20664 := stateFrom [10, 5, 6, 0] 620757074 34604064
def cert20664 : SearchTree := .node [(9, .node [(11, .node [])]), (11, .node [])]
theorem tree20664 : Closed state20664 := by
  apply closeTree state20664 [] cert20664
  · simp
  · decide
def state20701 := stateFrom [12, 5, 6, 0] 553648194 42209440
def cert20701 : SearchTree := .node [(4, .node []), (8, .node []), (11, .node []), (13, .node []), (18, .node []), (20, .node [])]
theorem tree20701 : Closed state20701 := by
  apply closeTree state20701 [] cert20701
  · simp
  · decide
def state20715 := stateFrom [13, 5, 6, 0] 562036930 37888288
def cert20715 : SearchTree := .node [(20, .node []), (28, .node [])]
theorem tree20715 : Closed state20715 := by
  apply closeTree state20715 [] cert20715
  · simp
  · decide
def state20731 := stateFrom [14, 5, 6, 0] 557842754 35734048
def cert20731 : SearchTree := .node [(13, .node []), (20, .node [])]
theorem tree20731 : Closed state20731 := by
  apply closeTree state20731 [] cert20731
  · simp
  · decide
def state20754 := stateFrom [15, 5, 6, 0] 555745858 34636832
def cert20754 : SearchTree := .node [(14, .node []), (16, .node []), (26, .node [])]
theorem tree20754 : Closed state20754 := by
  apply closeTree state20754 [] cert20754
  · simp
  · decide
def state20771 := stateFrom [16, 5, 6, 0] 554697794 34162720
def cert20771 : SearchTree := .node [(15, .node []), (17, .node [])]
theorem tree20771 : Closed state20771 := by
  apply closeTree state20771 [] cert20771
  · simp
  · decide
def state20786 := stateFrom [17, 5, 6, 0] 554174530 33959968
def cert20786 : SearchTree := .node [(16, .node [])]
theorem tree20786 : Closed state20786 := by
  apply closeTree state20786 [] cert20786
  · simp
  · decide
def state20804 := stateFrom [19, 5, 6, 0] 553787458 34162720
def cert20804 : SearchTree := .node [(18, .node [])]
theorem tree20804 : Closed state20804 := by
  apply closeTree state20804 [] cert20804
  · simp
  · decide
def state20829 := stateFrom [20, 5, 6, 0] 553730114 34636832
def cert20829 : SearchTree := .node [(4, .node []), (19, .node []), (21, .node [])]
theorem tree20829 : Closed state20829 := by
  apply closeTree state20829 [] cert20829
  · simp
  · decide
def state20856 := stateFrom [21, 5, 6, 0] 553680962 35734048
def cert20856 : SearchTree := .node [(11, .node []), (13, .node []), (20, .node []), (27, .node []), (28, .node [])]
theorem tree20856 : Closed state20856 := by
  apply closeTree state20856 [] cert20856
  · simp
  · decide
def state20873 := stateFrom [22, 5, 6, 0] 553730114 37888288
def cert20873 : SearchTree := .node [(21, .node [(28, .node [])]), (28, .node [])]
theorem tree20873 : Closed state20873 := by
  apply closeTree state20873 [] cert20873
  · simp
  · decide
def state20888 := stateFrom [23, 5, 6, 0] 553787458 42209440
def cert20888 : SearchTree := .node [(22, .node [])]
theorem tree20888 : Closed state20888 := by
  apply closeTree state20888 [] cert20888
  · simp
  · decide
def state20907 := stateFrom [25, 5, 6, 0] 554174530 34604064
def cert20907 : SearchTree := .node [(16, .node []), (26, .node [])]
theorem tree20907 : Closed state20907 := by
  apply closeTree state20907 [] cert20907
  · simp
  · decide
def state20925 := stateFrom [26, 5, 6, 0] 554697794 102761008
def cert20925 : SearchTree := .node [(11, .node []), (25, .node [])]
theorem tree20925 : Closed state20925 := by
  apply closeTree state20925 [] cert20925
  · simp
  · decide
def state20938 := stateFrom [27, 5, 6, 0] 555745858 171966760
def cert20938 : SearchTree := .node []
theorem tree20938 : Closed state20938 := by
  apply closeTree state20938 [] cert20938
  · simp
  · decide
def state20960 := stateFrom [28, 5, 6, 0] 557842754 310378660
def cert20960 : SearchTree := .node [(4, .node []), (13, .node []), (20, .node []), (27, .node [])]
theorem tree20960 : Closed state20960 := by
  apply closeTree state20960 [] cert20960
  · simp
  · decide
def state20961 := stateFrom [5, 6, 0] 553648194 33554464
def cert20961 : SearchTree := .node [(7, .node [(4, .node []), (8, .node [(11, .node [])]), (11, .node []), (13, .node [(21, .node [])]), (21, .node [])]), (8, .hole 0), (9, .hole 1), (10, .hole 2), (12, .hole 3), (13, .hole 4), (14, .hole 5), (15, .hole 6), (16, .hole 7), (17, .hole 8), (19, .hole 9), (20, .hole 10), (21, .hole 11), (22, .hole 12), (23, .hole 13), (25, .hole 14), (26, .hole 15), (27, .hole 16), (28, .hole 17)]
theorem tree20961 : Closed state20961 := by
  apply closeTree state20961 [state20606, state20631, state20664, state20701, state20715, state20731, state20754, state20771, state20786, state20804, state20829, state20856, state20873, state20888, state20907, state20925, state20938, state20960] cert20961
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree20606
    · exact tree20631
    · exact tree20664
    · exact tree20701
    · exact tree20715
    · exact tree20731
    · exact tree20754
    · exact tree20771
    · exact tree20786
    · exact tree20804
    · exact tree20829
    · exact tree20856
    · exact tree20873
    · exact tree20888
    · exact tree20907
    · exact tree20925
    · exact tree20938
    · exact tree20960
  · decide
def state21022 := stateFrom [10, 7, 6, 0] 620757074 143656072
def cert21022 : SearchTree := .node [(9, .node [(11, .node [])]), (11, .node [])]
theorem tree21022 : Closed state21022 := by
  apply closeTree state21022 [] cert21022
  · simp
  · decide
end E34C.Sorted30

namespace E34C.Sorted30
set_option maxRecDepth 10000
def state21050 := stateFrom [11, 7, 6, 0] 587202658 76023952
def cert21050 : SearchTree := .node [(8, .node []), (9, .node []), (10, .node [])]
theorem tree21050 : Closed state21050 := by
  apply closeTree state21050 [] cert21050
  · simp
  · decide
def state21089 := stateFrom [12, 7, 6, 0] 553648194 42209440
def cert21089 : SearchTree := .node [(8, .node []), (10, .node []), (11, .node []), (13, .node []), (18, .node [])]
theorem tree21089 : Closed state21089 := by
  apply closeTree state21089 [] cert21089
  · simp
  · decide
def state21134 := stateFrom [15, 7, 6, 0] 555745858 12616064
def cert21134 : SearchTree := .node [(16, .node [])]
theorem tree21134 : Closed state21134 := by
  apply closeTree state21134 [] cert21134
  · simp
  · decide
def state21147 := stateFrom [16, 7, 6, 0] 554697794 10568320
def cert21147 : SearchTree := .node [(17, .node []), (22, .node [])]
theorem tree21147 : Closed state21147 := by
  apply closeTree state21147 [] cert21147
  · simp
  · decide
def state21165 := stateFrom [17, 7, 6, 0] 554174530 9577600
def cert21165 : SearchTree := .node [(18, .node [])]
theorem tree21165 : Closed state21165 := by
  apply closeTree state21165 [] cert21165
  · simp
  · decide
def state21180 := stateFrom [19, 7, 6, 0] 553787458 9181312
def cert21180 : SearchTree := .node [(20, .node [])]
theorem tree21180 : Closed state21180 := by
  apply closeTree state21180 [] cert21180
  · simp
  · decide
def state21194 := stateFrom [20, 7, 6, 0] 553730114 9577600
def cert21194 : SearchTree := .node [(21, .node [])]
theorem tree21194 : Closed state21194 := by
  apply closeTree state21194 [] cert21194
  · simp
  · decide
def state21219 := stateFrom [21, 7, 6, 0] 553680962 10568320
def cert21219 : SearchTree := .node [(13, .node []), (20, .node []), (22, .node []), (27, .node [])]
theorem tree21219 : Closed state21219 := by
  apply closeTree state21219 [] cert21219
  · simp
  · decide
def state21253 := stateFrom [22, 7, 6, 0] 553730114 12616064
def cert21253 : SearchTree := .node [(8, .node []), (13, .node []), (21, .node []), (23, .node []), (28, .node [])]
theorem tree21253 : Closed state21253 := by
  apply closeTree state21253 [] cert21253
  · simp
  · decide
def state21271 := stateFrom [23, 7, 6, 0] 553787458 8470656
def cert21271 : SearchTree := .node [(22, .node [])]
theorem tree21271 : Closed state21271 := by
  apply closeTree state21271 [] cert21271
  · simp
  · decide
def state21285 := stateFrom [25, 7, 6, 0] 554174530 42209440
def cert21285 : SearchTree := .node [(26, .node [])]
theorem tree21285 : Closed state21285 := by
  apply closeTree state21285 [] cert21285
  · simp
  · decide
def state21300 := stateFrom [26, 7, 6, 0] 554697794 76023952
def cert21300 : SearchTree := .node [(2, .node []), (25, .node []), (27, .node [])]
theorem tree21300 : Closed state21300 := by
  apply closeTree state21300 [] cert21300
  · simp
  · decide
def state21314 := stateFrom [27, 7, 6, 0] 555745858 143656072
def cert21314 : SearchTree := .node [(28, .node [])]
theorem tree21314 : Closed state21314 := by
  apply closeTree state21314 [] cert21314
  · simp
  · decide
def state21330 := stateFrom [28, 7, 6, 0] 557842754 278921860
def cert21330 : SearchTree := .node [(13, .node [])]
theorem tree21330 : Closed state21330 := by
  apply closeTree state21330 [] cert21330
  · simp
  · decide
def state21331 := stateFrom [7, 6, 0] 553648194 8388736
def cert21331 : SearchTree := .node [(9, .node [(4, .node [(10, .node [])]), (8, .node []), (10, .node [])]), (10, .hole 0), (11, .hole 1), (12, .hole 2), (14, .node [(13, .node []), (15, .node [])]), (15, .hole 3), (16, .hole 4), (17, .hole 5), (19, .hole 6), (20, .hole 7), (21, .hole 8), (22, .hole 9), (23, .hole 10), (25, .hole 11), (26, .hole 12), (27, .hole 13), (28, .hole 14)]
theorem tree21331 : Closed state21331 := by
  apply closeTree state21331 [state21022, state21050, state21089, state21134, state21147, state21165, state21180, state21194, state21219, state21253, state21271, state21285, state21300, state21314, state21330] cert21331
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree21022
    · exact tree21050
    · exact tree21089
    · exact tree21134
    · exact tree21147
    · exact tree21165
    · exact tree21180
    · exact tree21194
    · exact tree21219
    · exact tree21253
    · exact tree21271
    · exact tree21285
    · exact tree21300
    · exact tree21314
    · exact tree21330
  · decide
def state21390 := stateFrom [11, 8, 6, 0] 318767204 138938632
def cert21390 : SearchTree := .node [(9, .node [(10, .node [(29, .node [])])]), (10, .node [])]
theorem tree21390 : Closed state21390 := by
  apply closeTree state21390 [] cert21390
  · simp
  · decide
def state21431 := stateFrom [25, 12, 8, 6, 0] 285352004 105650480
def cert21431 : SearchTree := .node []
theorem tree21431 : Closed state21431 := by
  apply closeTree state21431 [] cert21431
  · simp
  · decide
def state21434 := stateFrom [12, 8, 6, 0] 285212740 71569680
def cert21434 : SearchTree := .node [(10, .node [(25, .node [(15, .node []), (17, .node [])])]), (11, .node []), (14, .node []), (18, .node []), (23, .node []), (25, .hole 0)]
theorem tree21434 : Closed state21434 := by
  apply closeTree state21434 [state21431] cert21434
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree21431
  · decide
def state21493 := stateFrom [16, 8, 6, 0] 286262340 4276480
def cert21493 : SearchTree := .node [(14, .node [(18, .node [])]), (18, .node [])]
theorem tree21493 : Closed state21493 := by
  apply closeTree state21493 [] cert21493
  · simp
  · decide
def state21506 := stateFrom [17, 8, 6, 0] 285739076 6431488
def cert21506 : SearchTree := .node [(23, .node [])]
theorem tree21506 : Closed state21506 := by
  apply closeTree state21506 [] cert21506
  · simp
  · decide
def state21538 := stateFrom [19, 8, 6, 0] 285352004 4720896
def cert21538 : SearchTree := .node [(10, .node [(25, .node [])]), (21, .node [(25, .node [(28, .node [])])]), (25, .node [])]
theorem tree21538 : Closed state21538 := by
  apply closeTree state21538 [] cert21538
  · simp
  · decide
def state21550 := stateFrom [20, 8, 6, 0] 285294660 5510400
def cert21550 : SearchTree := .node []
theorem tree21550 : Closed state21550 := by
  apply closeTree state21550 [] cert21550
  · simp
  · decide
def state21569 := stateFrom [21, 8, 6, 0] 285245508 6431488
def cert21569 : SearchTree := .node [(10, .node []), (14, .node []), (23, .node []), (27, .node [])]
theorem tree21569 : Closed state21569 := by
  apply closeTree state21569 [] cert21569
  · simp
  · decide
def state21610 := stateFrom [21, 23, 8, 6, 0] 285352004 14713728
def cert21610 : SearchTree := .node [(25, .node [(13, .node [(11, .node [])]), (28, .node [])])]
theorem tree21610 : Closed state21610 := by
  apply closeTree state21610 [] cert21610
  · simp
  · decide
def state21617 := stateFrom [23, 8, 6, 0] 285352004 12616064
def cert21617 : SearchTree := .node [(10, .node [(21, .node [(13, .node [(26, .node [])]), (28, .node [])])]), (21, .hole 0), (25, .node [])]
theorem tree21617 : Closed state21617 := by
  apply closeTree state21617 [state21610] cert21617
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree21610
  · decide
def state21638 := stateFrom [25, 8, 6, 0] 285739076 37888288
def cert21638 : SearchTree := .node [(10, .node []), (14, .node []), (23, .node []), (27, .node [])]
theorem tree21638 : Closed state21638 := by
  apply closeTree state21638 [] cert21638
  · simp
  · decide
def state21650 := stateFrom [26, 8, 6, 0] 286262340 71569680
def cert21650 : SearchTree := .node []
theorem tree21650 : Closed state21650 := by
  apply closeTree state21650 [] cert21650
  · simp
  · decide
def state21663 := stateFrom [27, 8, 6, 0] 287310404 138938632
def cert21663 : SearchTree := .node []
theorem tree21663 : Closed state21663 := by
  apply closeTree state21663 [] cert21663
  · simp
  · decide
def state21685 := stateFrom [29, 8, 6, 0] 293601476 543163138
def cert21685 : SearchTree := .node [(1, .node []), (14, .node [])]
theorem tree21685 : Closed state21685 := by
  apply closeTree state21685 [] cert21685
  · simp
  · decide
def state21686 := stateFrom [8, 6, 0] 285212740 4194560
def cert21686 : SearchTree := .node [(9, .node [(5, .node [(11, .node [(28, .node [])])]), (11, .node [])]), (11, .hole 0), (12, .hole 1), (13, .node []), (15, .node [(17, .node [])]), (16, .hole 2), (17, .hole 3), (19, .hole 4), (20, .hole 5), (21, .hole 6), (23, .hole 7), (25, .hole 8), (26, .hole 9), (27, .hole 10), (29, .hole 11)]
theorem tree21686 : Closed state21686 := by
  apply closeTree state21686 [state21390, state21434, state21493, state21506, state21538, state21550, state21569, state21617, state21638, state21650, state21663, state21685] cert21686
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree21390
    · exact tree21434
    · exact tree21493
    · exact tree21506
    · exact tree21538
    · exact tree21550
    · exact tree21569
    · exact tree21617
    · exact tree21638
    · exact tree21650
    · exact tree21663
    · exact tree21685
  · decide
def state21745 := stateFrom [16, 9, 6, 0] 152044616 10568320
def cert21745 : SearchTree := .node [(13, .node []), (19, .node []), (22, .node []), (29, .node [])]
theorem tree21745 : Closed state21745 := by
  apply closeTree state21745 [] cert21745
  · simp
  · decide
end E34C.Sorted30
