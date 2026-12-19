import Sorted30Compact14Bundle

namespace E34C.Sorted30
set_option maxRecDepth 10000
def state11327 := stateFrom [27, 14, 2, 0] 302256164 134438920
def cert11327 : SearchTree := .node [(9, .node [])]
theorem tree11327 : Closed state11327 := by
  apply closeTree state11327 [] cert11327
  · simp
  · decide
def state11361 := stateFrom [29, 14, 2, 0] 402919436 536985602
def cert11361 : SearchTree := .node [(1, .node []), (11, .node []), (16, .node []), (17, .node []), (26, .node [])]
theorem tree11361 : Closed state11361 := by
  apply closeTree state11361 [] cert11361
  · simp
  · decide
def state11362 := stateFrom [14, 2, 0] 268701700 81920
def cert11362 : SearchTree := .node [(15, .node [(3, .node []), (27, .node [])]), (17, .node [(5, .node []), (16, .node []), (26, .node []), (29, .node [])]), (19, .hole 0), (20, .hole 1), (21, .hole 2), (22, .hole 3), (24, .hole 4), (25, .hole 5), (27, .hole 6), (29, .hole 7)]
theorem tree11362 : Closed state11362 := by
  apply closeTree state11362 [state11207, state11230, state11250, state11271, state11298, state11314, state11327, state11361] cert11362
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree11207
    · exact tree11230
    · exact tree11250
    · exact tree11271
    · exact tree11298
    · exact tree11314
    · exact tree11327
    · exact tree11361
  · decide
def state11447 := stateFrom [19, 15, 2, 0] 268574724 67667984
def cert11447 : SearchTree := .node [(1, .node [(3, .node [])]), (3, .node []), (6, .node []), (16, .node [(18, .node [])]), (18, .node []), (21, .node [])]
theorem tree11447 : Closed state11447 := by
  apply closeTree state11447 [] cert11447
  · simp
  · decide
def state11493 := stateFrom [21, 15, 2, 0] 269101060 18907712
def cert11493 : SearchTree := .node [(8, .node []), (10, .node []), (23, .node [])]
theorem tree11493 : Closed state11493 := by
  apply closeTree state11493 [] cert11493
  · simp
  · decide
def state11509 := stateFrom [22, 15, 2, 0] 269624324 12616064
def cert11509 : SearchTree := .node [(5, .node []), (25, .node [])]
theorem tree11509 : Closed state11509 := by
  apply closeTree state11509 [] cert11509
  · simp
  · decide
def state11548 := stateFrom [24, 15, 2, 0] 272769284 18907712
def cert11548 : SearchTree := .node [(7, .node []), (11, .node []), (26, .node [])]
theorem tree11548 : Closed state11548 := by
  apply closeTree state11548 [] cert11548
  · simp
  · decide
def state11576 := stateFrom [25, 15, 2, 0] 276963460 34636832
def cert11576 : SearchTree := .node [(8, .node []), (12, .node []), (22, .node [])]
theorem tree11576 : Closed state11576 := by
  apply closeTree state11576 [] cert11576
  · simp
  · decide
def state11596 := stateFrom [26, 15, 2, 0] 285352004 67667984
def cert11596 : SearchTree := .node [(9, .node [])]
theorem tree11596 : Closed state11596 := by
  apply closeTree state11596 [] cert11596
  · simp
  · decide
def state11619 := stateFrom [27, 15, 2, 0] 302129188 134516744
def cert11619 : SearchTree := .node [(10, .node []), (20, .node []), (22, .node [])]
theorem tree11619 : Closed state11619 := by
  apply closeTree state11619 [] cert11619
  · simp
  · decide
def state11642 := stateFrom [29, 15, 2, 0] 402792460 536985602
def cert11642 : SearchTree := .node [(12, .node []), (18, .node [])]
theorem tree11642 : Closed state11642 := by
  apply closeTree state11642 [] cert11642
  · simp
  · decide
def state11643 := stateFrom [15, 2, 0] 268574724 32768
def cert11643 : SearchTree := .node [(18, .node [(1, .node []), (29, .node [])]), (19, .hole 0), (20, .node [(3, .node []), (27, .node [])]), (21, .hole 1), (22, .hole 2), (23, .node [(6, .node [])]), (24, .hole 3), (25, .hole 4), (26, .hole 5), (27, .hole 6), (29, .hole 7)]
theorem tree11643 : Closed state11643 := by
  apply closeTree state11643 [state11447, state11493, state11509, state11548, state11576, state11596, state11619, state11642] cert11643
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree11447
    · exact tree11493
    · exact tree11509
    · exact tree11548
    · exact tree11576
    · exact tree11596
    · exact tree11619
    · exact tree11642
  · decide
def state11701 := stateFrom [20, 17, 2, 0] 268734468 135406600
def cert11701 : SearchTree := .node [(5, .node [(19, .node [])]), (8, .node []), (19, .node []), (22, .node []), (29, .node [])]
theorem tree11701 : Closed state11701 := by
  apply closeTree state11701 [] cert11701
  · simp
  · decide
def state11753 := stateFrom [22, 17, 2, 0] 269517828 37888288
def cert11753 : SearchTree := .node [(7, .node []), (19, .node []), (24, .node [])]
theorem tree11753 : Closed state11753 := by
  apply closeTree state11753 [] cert11753
  · simp
  · decide
def state11789 := stateFrom [23, 17, 2, 0] 270565892 25305280
def cert11789 : SearchTree := .node [(5, .node []), (8, .node []), (14, .node []), (19, .node []), (20, .node []), (25, .node []), (26, .node [])]
theorem tree11789 : Closed state11789 := by
  apply closeTree state11789 [] cert11789
  · simp
  · decide
def state11814 := stateFrom [24, 17, 2, 0] 272662788 25305280
def cert11814 : SearchTree := .node [(9, .node []), (16, .node []), (25, .node []), (26, .node [])]
theorem tree11814 : Closed state11814 := by
  apply closeTree state11814 [] cert11814
  · simp
  · decide
def state11849 := stateFrom [25, 17, 2, 0] 276856964 37888288
def cert11849 : SearchTree := .node [(6, .node []), (10, .node []), (18, .node []), (21, .node []), (24, .node []), (27, .node [])]
theorem tree11849 : Closed state11849 := by
  apply closeTree state11849 [] cert11849
  · simp
  · decide
def state11874 := stateFrom [26, 17, 2, 0] 285245508 69345808
def cert11874 : SearchTree := .node [(11, .node []), (19, .node []), (20, .node []), (23, .node [])]
theorem tree11874 : Closed state11874 := by
  apply closeTree state11874 [] cert11874
  · simp
  · decide
def state11902 := stateFrom [27, 17, 2, 0] 302022692 135406600
def cert11902 : SearchTree := .node [(12, .node []), (19, .node []), (22, .node []), (29, .node [])]
theorem tree11902 : Closed state11902 := by
  apply closeTree state11902 [] cert11902
  · simp
  · decide
def state11948 := stateFrom [29, 17, 2, 0] 402685964 537276418
def cert11948 : SearchTree := .node [(1, .node []), (8, .node []), (14, .node []), (19, .node []), (20, .node []), (23, .node []), (26, .node [])]
theorem tree11948 : Closed state11948 := by
  apply closeTree state11948 [] cert11948
  · simp
  · decide
def state11949 := stateFrom [17, 2, 0] 268468228 139264
def cert11949 : SearchTree := .node [(18, .node [(3, .node []), (20, .node [])]), (20, .hole 0), (21, .node [(6, .node []), (10, .node []), (23, .node [])]), (22, .hole 1), (23, .hole 2), (24, .hole 3), (25, .hole 4), (26, .hole 5), (27, .hole 6), (29, .hole 7)]
theorem tree11949 : Closed state11949 := by
  apply closeTree state11949 [state11701, state11753, state11789, state11814, state11849, state11874, state11902, state11948] cert11949
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree11701
    · exact tree11753
    · exact tree11789
    · exact tree11814
    · exact tree11849
    · exact tree11874
    · exact tree11902
    · exact tree11948
  · decide
def state11968 := stateFrom [28, 5, 3, 19, 18, 2, 0] 268689412 784080570
def cert11968 : SearchTree := .node [(26, .node [])]
theorem tree11968 : Closed state11968 := by
  apply closeTree state11968 [] cert11968
  · simp
  · decide
def state11969 := stateFrom [5, 3, 19, 18, 2, 0] 268689412 705435690
def cert11969 : SearchTree := .node [(13, .node [(11, .node []), (29, .node [])]), (14, .node [(12, .node []), (27, .node []), (29, .node [])]), (28, .hole 0)]
theorem tree11969 : Closed state11969 := by
  apply closeTree state11969 [state11968] cert11969
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree11968
  · decide
def state11975 := stateFrom [3, 19, 18, 2, 0] 268689412 671881226
def cert11975 : SearchTree := .node [(5, .hole 0)]
theorem tree11975 : Closed state11975 := by
  apply closeTree state11975 [state11969] cert11975
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree11969
  · decide
end E34C.Sorted30

namespace E34C.Sorted30
set_option maxRecDepth 10000
def state11988 := stateFrom [19, 18, 2, 0] 268656644 537663490
def cert11988 : SearchTree := .node [(3, .hole 0), (5, .node [])]
theorem tree11988 : Closed state11988 := by
  apply closeTree state11988 [state11975] cert11988
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree11975
  · decide
def state12063 := stateFrom [24, 18, 2, 0] 272711940 17043520
def cert12063 : SearchTree := .node [(20, .node []), (26, .node [])]
theorem tree12063 : Closed state12063 := by
  apply closeTree state12063 [] cert12063
  · simp
  · decide
def state12085 := stateFrom [26, 18, 2, 0] 285294660 71569680
def cert12085 : SearchTree := .node [(12, .node []), (20, .node [])]
theorem tree12085 : Closed state12085 := by
  apply closeTree state12085 [] cert12085
  · simp
  · decide
def state12120 := stateFrom [20, 27, 18, 2, 0] 310460580 137631240
def cert12120 : SearchTree := .node []
theorem tree12120 : Closed state12120 := by
  apply closeTree state12120 [] cert12120
  · simp
  · decide
def state12125 := stateFrom [27, 18, 2, 0] 302071844 136581640
def cert12125 : SearchTree := .node [(11, .node [(13, .node [(14, .node [(21, .node [])])])]), (13, .node [(20, .node [(14, .node [(21, .node [])])])]), (20, .hole 0)]
theorem tree12125 : Closed state12125 := by
  apply closeTree state12125 [state12120] cert12125
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree12120
  · decide
def state12145 := stateFrom [29, 18, 2, 0] 402735116 537663490
def cert12145 : SearchTree := .node [(1, .node []), (15, .node [])]
theorem tree12145 : Closed state12145 := by
  apply closeTree state12145 [] cert12145
  · simp
  · decide
def state12146 := stateFrom [18, 2, 0] 268517380 266240
def cert12146 : SearchTree := .node [(19, .hole 0), (21, .node [(7, .node []), (23, .node [])]), (22, .node [(8, .node [])]), (23, .node [(7, .node [])]), (24, .hole 1), (26, .hole 2), (27, .hole 3), (29, .hole 4)]
theorem tree12146 : Closed state12146 := by
  apply closeTree state12146 [state11988, state12063, state12085, state12125, state12145] cert12146
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree11988
    · exact tree12063
    · exact tree12085
    · exact tree12125
    · exact tree12145
  · decide
def state12204 := stateFrom [23, 19, 2, 0] 270672388 76023952
def cert12204 : SearchTree := .node [(6, .node []), (10, .node [])]
theorem tree12204 : Closed state12204 := by
  apply closeTree state12204 [] cert12204
  · simp
  · decide
def state12234 := stateFrom [25, 19, 2, 0] 276963460 50858080
def cert12234 : SearchTree := .node [(21, .node [])]
theorem tree12234 : Closed state12234 := by
  apply closeTree state12234 [] cert12234
  · simp
  · decide
def state12246 := stateFrom [26, 19, 2, 0] 285352004 76023952
def cert12246 : SearchTree := .node []
theorem tree12246 : Closed state12246 := by
  apply closeTree state12246 [] cert12246
  · simp
  · decide
def state12260 := stateFrom [27, 19, 2, 0] 302129188 138938632
def cert12260 : SearchTree := .node []
theorem tree12260 : Closed state12260 := by
  apply closeTree state12260 [] cert12260
  · simp
  · decide
def state12277 := stateFrom [29, 19, 2, 0] 402792460 538446850
def cert12277 : SearchTree := .node [(16, .node [])]
theorem tree12277 : Closed state12277 := by
  apply closeTree state12277 [] cert12277
  · simp
  · decide
def state12278 := stateFrom [19, 2, 0] 268574724 526336
def cert12278 : SearchTree := .node [(20, .node [(3, .node [(5, .node [])]), (5, .node [])]), (22, .node [(9, .node [])]), (23, .hole 0), (24, .node [(11, .node [])]), (25, .hole 1), (26, .hole 2), (27, .hole 3), (29, .hole 4)]
theorem tree12278 : Closed state12278 := by
  apply closeTree state12278 [state12204, state12234, state12246, state12260, state12277] cert12278
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree12204
    · exact tree12234
    · exact tree12246
    · exact tree12260
    · exact tree12277
  · decide
def state12361 := stateFrom [25, 20, 2, 0] 277090436 34604064
def cert12361 : SearchTree := .node [(13, .node [(27, .node [])]), (27, .node [])]
theorem tree12361 : Closed state12361 := by
  apply closeTree state12361 [] cert12361
  · simp
  · decide
def state12377 := stateFrom [27, 20, 2, 0] 302256164 143656072
def cert12377 : SearchTree := .node [(15, .node []), (22, .node [])]
theorem tree12377 : Closed state12377 := by
  apply closeTree state12377 [] cert12377
  · simp
  · decide
def state12391 := stateFrom [29, 20, 2, 0] 402919436 540018178
def cert12391 : SearchTree := .node [(17, .node [])]
theorem tree12391 : Closed state12391 := by
  apply closeTree state12391 [] cert12391
  · simp
  · decide
def state12392 := stateFrom [20, 2, 0] 268701700 1049600
def cert12392 : SearchTree := .node [(21, .node [(9, .node [])]), (23, .node [(5, .node []), (8, .node [])]), (24, .node [(6, .node [])]), (25, .hole 0), (27, .hole 1), (29, .hole 2)]
theorem tree12392 : Closed state12392 := by
  apply closeTree state12392 [state12361, state12377, state12391] cert12392
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree12361
    · exact tree12377
    · exact tree12391
  · decide
def state12461 := stateFrom [25, 21, 2, 0] 277350532 102761008
def cert12461 : SearchTree := .node [(6, .node []), (8, .node []), (14, .node [])]
theorem tree12461 : Closed state12461 := by
  apply closeTree state12461 [] cert12461
  · simp
  · decide
def state12491 := stateFrom [27, 21, 2, 0] 302516260 153092680
def cert12491 : SearchTree := .node [(16, .node []), (29, .node [])]
theorem tree12491 : Closed state12491 := by
  apply closeTree state12491 [] cert12491
  · simp
  · decide
def state12515 := stateFrom [29, 21, 2, 0] 403179532 543163138
def cert12515 : SearchTree := .node [(10, .node []), (18, .node []), (24, .node []), (26, .node [])]
theorem tree12515 : Closed state12515 := by
  apply closeTree state12515 [] cert12515
  · simp
  · decide
def state12516 := stateFrom [21, 2, 0] 268961796 2097664
def cert12516 : SearchTree := .node [(22, .node [(3, .node [])]), (24, .node [(5, .node []), (16, .node []), (29, .node [])]), (25, .hole 0), (26, .node [(15, .node [])]), (27, .hole 1), (29, .hole 2)]
theorem tree12516 : Closed state12516 := by
  apply closeTree state12516 [state12461, state12491, state12515] cert12516
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree12461
    · exact tree12491
    · exact tree12515
  · decide
def state12582 := stateFrom [29, 22, 2, 0] 403702796 549454210
def cert12582 : SearchTree := .node [(19, .node []), (24, .node [])]
theorem tree12582 : Closed state12582 := by
  apply closeTree state12582 [] cert12582
  · simp
  · decide
def state12583 := stateFrom [22, 2, 0] 269485060 4194560
def cert12583 : SearchTree := .node [(23, .node [(3, .node []), (13, .node [])]), (25, .node [(15, .node [])]), (26, .node [(16, .node [])]), (29, .hole 0)]
theorem tree12583 : Closed state12583 := by
  apply closeTree state12583 [state12582] cert12583
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree12582
  · decide
def state12646 := stateFrom [29, 23, 2, 0] 404750860 562036930
def cert12646 : SearchTree := .node [(8, .node []), (14, .node []), (20, .node []), (26, .node [])]
theorem tree12646 : Closed state12646 := by
  apply closeTree state12646 [] cert12646
  · simp
  · decide
def state12647 := stateFrom [23, 2, 0] 270533124 8388736
def cert12647 : SearchTree := .node [(24, .node []), (26, .node [(5, .node []), (17, .node [])]), (27, .node [(18, .node [])]), (29, .hole 0)]
theorem tree12647 : Closed state12647 := by
  apply closeTree state12647 [state12646] cert12647
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree12646
  · decide
def state12693 := stateFrom [29, 24, 2, 0] 406847756 587202658
def cert12693 : SearchTree := .node [(21, .node []), (26, .node [])]
theorem tree12693 : Closed state12693 := by
  apply closeTree state12693 [] cert12693
  · simp
  · decide
def state12694 := stateFrom [24, 2, 0] 272630020 16777280
def cert12694 : SearchTree := .node [(25, .node [(17, .node [])]), (27, .node [(16, .node []), (19, .node []), (26, .node []), (29, .node [])]), (29, .hole 0)]
theorem tree12694 : Closed state12694 := by
  apply closeTree state12694 [state12693] cert12694
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree12693
  · decide
def state12756 := stateFrom [26, 2, 0] 285212740 67108880
def cert12756 : SearchTree := .node [(27, .node [(3, .node []), (21, .node [])])]
theorem tree12756 : Closed state12756 := by
  apply closeTree state12756 [] cert12756
  · simp
  · decide
end E34C.Sorted30
