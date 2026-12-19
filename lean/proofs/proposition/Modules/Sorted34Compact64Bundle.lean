import Sorted34Compact62Bundle

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state38311 := stateFrom [19, 14, 2, 0] 4299296772 538492960
def cert38311 : SearchTree := .node [(16, .node []), (21, .hole 0), (26, .node []), (30, .node []), (31, .node [])]
theorem tree38311 : Closed state38311 := by
  apply closeTree state38311 [state38304] cert38311
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree38304
  · decide
def state38331 := stateFrom [20, 14, 2, 0] 4299493380 269500480
def cert38331 : SearchTree := .node [(17, .node []), (30, .node []), (31, .node [])]
theorem tree38331 : Closed state38331 := by
  apply closeTree state38331 [] cert38331
  · simp
  · decide
def state38383 := stateFrom [26, 21, 14, 2, 0] 4836593700 221275520
def cert38383 : SearchTree := .node []
theorem tree38383 : Closed state38383 := by
  apply closeTree state38383 [] cert38383
  · simp
  · decide
def state38398 := stateFrom [31, 21, 14, 2, 0] 4316632068 2821742760
def cert38398 : SearchTree := .node [(33, .node [(22, .node [(5, .node []), (20, .node [])])])]
theorem tree38398 : Closed state38398 := by
  apply closeTree state38398 [] cert38398
  · simp
  · decide
def state38399 := stateFrom [33, 21, 14, 2, 0] 4299722756 10874806410
def cert38399 : SearchTree := .node []
theorem tree38399 : Closed state38399 := by
  apply closeTree state38399 [] cert38399
  · simp
  · decide
def state38400 := stateFrom [21, 14, 2, 0] 4299722756 137388160
def cert38400 : SearchTree := .node [(6, .node []), (9, .node [(26, .node [(5, .node []), (22, .node [])])]), (16, .node [(33, .node [])]), (23, .node []), (26, .hole 0), (31, .hole 1), (33, .hole 2)]
theorem tree38400 : Closed state38400 := by
  apply closeTree state38400 [state38383, state38398, state38399] cert38400
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree38383
    · exact tree38398
    · exact tree38399
  · decide
def state38447 := stateFrom [23, 14, 2, 0] 4301271044 43010560
def cert38447 : SearchTree := .node [(1, .node []), (6, .node []), (10, .node []), (16, .node []), (27, .node [])]
theorem tree38447 : Closed state38447 := by
  apply closeTree state38447 [] cert38447
  · simp
  · decide
def state38480 := stateFrom [3, 1, 24, 14, 2, 0] 4309661700 10755261450
def cert38480 : SearchTree := .node [(21, .node [(9, .node [(10, .node [])]), (10, .node [])]), (32, .node [(9, .node [(10, .node [])]), (10, .node [])])]
theorem tree38480 : Closed state38480 := by
  apply closeTree state38480 [] cert38480
  · simp
  · decide
def state38499 := stateFrom [1, 24, 14, 2, 0] 4309661700 8607777794
def cert38499 : SearchTree := .node [(3, .hole 0), (26, .node [])]
theorem tree38499 : Closed state38499 := by
  apply closeTree state38499 [state38480] cert38499
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree38480
  · decide
def state38544 := stateFrom [5, 24, 14, 2, 0] 4333277700 2702197800
def cert38544 : SearchTree := .node []
theorem tree38544 : Closed state38544 := by
  apply closeTree state38544 [] cert38544
  · simp
  · decide
def state38554 := stateFrom [6, 24, 14, 2, 0] 4366602500 1360020560
def cert38554 : SearchTree := .node []
theorem tree38554 : Closed state38554 := by
  apply closeTree state38554 [] cert38554
  · simp
  · decide
def state38564 := stateFrom [9, 24, 14, 2, 0] 4836593700 185616000
def cert38564 : SearchTree := .node [(26, .node [])]
theorem tree38564 : Closed state38564 := by
  apply closeTree state38564 [] cert38564
  · simp
  · decide
def state38571 := stateFrom [11, 24, 14, 2, 0] 6448754700 59788800
def cert38571 : SearchTree := .node []
theorem tree38571 : Closed state38571 := by
  apply closeTree state38571 [] cert38571
  · simp
  · decide
def state38584 := stateFrom [15, 24, 14, 2, 0] 12922655238 20505600
def cert38584 : SearchTree := .node [(26, .node [])]
theorem tree38584 : Closed state38584 := by
  apply closeTree state38584 [] cert38584
  · simp
  · decide
def state38618 := stateFrom [16, 24, 14, 2, 0] 4366274820 18170880
def cert38618 : SearchTree := .node [(18, .node []), (20, .node [])]
theorem tree38618 : Closed state38618 := by
  apply closeTree state38618 [] cert38618
  · simp
  · decide
def state38634 := stateFrom [17, 24, 14, 2, 0] 6580867212 18531328
def cert38634 : SearchTree := .node [(19, .node [])]
theorem tree38634 : Closed state38634 := by
  apply closeTree state38634 [] cert38634
  · simp
  · decide
def state38653 := stateFrom [18, 24, 14, 2, 0] 5641343060 18170880
def cert38653 : SearchTree := .node [(20, .node [])]
theorem tree38653 : Closed state38653 := by
  apply closeTree state38653 [] cert38653
  · simp
  · decide
def state38693 := stateFrom [32, 26, 19, 24, 14, 2, 0] 4970254500 1430250832
def cert38693 : SearchTree := .node [(3, .node []), (10, .node []), (25, .node [])]
theorem tree38693 : Closed state38693 := by
  apply closeTree state38693 [] cert38693
  · simp
  · decide
def state38694 := stateFrom [26, 19, 24, 14, 2, 0] 4970254500 85640448
def cert38694 : SearchTree := .node [(5, .node [(3, .node []), (10, .node [])]), (27, .node [(15, .node []), (20, .node []), (25, .node [])]), (32, .hole 0)]
theorem tree38694 : Closed state38694 := by
  apply closeTree state38694 [state38693] cert38694
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree38693
  · decide
def state38696 := stateFrom [19, 24, 14, 2, 0] 4836036644 18531328
def cert38696 : SearchTree := .node [(21, .node []), (26, .hole 0)]
theorem tree38696 : Closed state38696 := by
  apply closeTree state38696 [state38694] cert38696
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree38694
  · decide
def state38714 := stateFrom [20, 24, 14, 2, 0] 5641343060 18170880
def cert38714 : SearchTree := .node [(26, .node [])]
theorem tree38714 : Closed state38714 := by
  apply closeTree state38714 [] cert38714
  · simp
  · decide
def state38721 := stateFrom [21, 24, 14, 2, 0] 6580867212 20505600
def cert38721 : SearchTree := .node [(26, .node [])]
theorem tree38721 : Closed state38721 := by
  apply closeTree state38721 [] cert38721
  · simp
  · decide
def state38724 := stateFrom [23, 24, 14, 2, 0] 12922655238 28339200
def cert38724 : SearchTree := .node []
theorem tree38724 : Closed state38724 := by
  apply closeTree state38724 [] cert38724
  · simp
  · decide
def state38727 := stateFrom [26, 24, 14, 2, 0] 4299165700 84952320
def cert38727 : SearchTree := .node []
theorem tree38727 : Closed state38727 := by
  apply closeTree state38727 [] cert38727
  · simp
  · decide
def state38728 := stateFrom [27, 24, 14, 2, 0] 6448754700 185616000
def cert38728 : SearchTree := .node []
theorem tree38728 : Closed state38728 := by
  apply closeTree state38728 [] cert38728
  · simp
  · decide
def state38730 := stateFrom [31, 24, 14, 2, 0] 4433514628 2702197800
def cert38730 : SearchTree := .node []
theorem tree38730 : Closed state38730 := by
  apply closeTree state38730 [] cert38730
  · simp
  · decide
def state38731 := stateFrom [33, 24, 14, 2, 0] 4333277700 10755261450
def cert38731 : SearchTree := .node []
theorem tree38731 : Closed state38731 := by
  apply closeTree state38731 [] cert38731
  · simp
  · decide
def state38732 := stateFrom [24, 14, 2, 0] 4299165700 17843200
def cert38732 : SearchTree := .node [(1, .hole 0), (3, .node [(26, .node [(21, .node [(10, .node []), (33, .node [])]), (32, .node [(9, .node []), (10, .node [])])])]), (5, .hole 1), (6, .hole 2), (9, .hole 3), (11, .hole 4), (15, .hole 5), (16, .hole 6), (17, .hole 7), (18, .hole 8), (19, .hole 9), (20, .hole 10), (21, .hole 11), (23, .hole 12), (26, .hole 13), (27, .hole 14), (31, .hole 15), (33, .hole 16)]
theorem tree38732 : Closed state38732 := by
  apply closeTree state38732 [state38499, state38544, state38554, state38564, state38571, state38584, state38618, state38634, state38653, state38696, state38714, state38721, state38724, state38727, state38728, state38730, state38731] cert38732
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree38499
    · exact tree38544
    · exact tree38554
    · exact tree38564
    · exact tree38571
    · exact tree38584
    · exact tree38618
    · exact tree38634
    · exact tree38653
    · exact tree38696
    · exact tree38714
    · exact tree38721
    · exact tree38724
    · exact tree38727
    · exact tree38728
    · exact tree38730
    · exact tree38731
  · decide
def state38782 := stateFrom [15, 27, 14, 2, 0] 12922655238 137945216
def cert38782 : SearchTree := .node [(26, .node [])]
theorem tree38782 : Closed state38782 := by
  apply closeTree state38782 [] cert38782
  · simp
  · decide
def state38794 := stateFrom [18, 27, 14, 2, 0] 5406462484 137715840
def cert38794 : SearchTree := .node []
theorem tree38794 : Closed state38794 := by
  apply closeTree state38794 [] cert38794
  · simp
  · decide
def state38800 := stateFrom [23, 27, 14, 2, 0] 5406462484 145778816
def cert38800 : SearchTree := .node []
theorem tree38800 : Closed state38800 := by
  apply closeTree state38800 [] cert38800
  · simp
  · decide
def state38802 := stateFrom [26, 27, 14, 2, 0] 12922655238 221275520
def cert38802 : SearchTree := .node []
theorem tree38802 : Closed state38802 := by
  apply closeTree state38802 [] cert38802
  · simp
  · decide
def state38807 := stateFrom [27, 14, 2, 0] 4332720644 137388160
def cert38807 : SearchTree := .node [(3, .node []), (5, .node [(16, .node [(9, .node [(20, .node [])]), (32, .node [(21, .node [])])])]), (15, .hole 0), (16, .node []), (18, .hole 1), (23, .hole 2), (26, .hole 3)]
theorem tree38807 : Closed state38807 := by
  apply closeTree state38807 [state38782, state38794, state38800, state38802] cert38807
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree38782
    · exact tree38794
    · exact tree38800
    · exact tree38802
  · decide
def state38887 := stateFrom [28, 14, 2, 0] 4366274820 269500480
def cert38887 : SearchTree := .node [(6, .node [(16, .node []), (30, .node [])]), (16, .node [(18, .node [])]), (18, .node []), (21, .node []), (30, .node [])]
theorem tree38887 : Closed state38887 := by
  apply closeTree state38887 [] cert38887
  · simp
  · decide
def state38915 := stateFrom [29, 14, 2, 0] 4433383556 538492960
def cert38915 : SearchTree := .node [(16, .node []), (17, .node []), (21, .node []), (26, .node []), (31, .node [])]
theorem tree38915 : Closed state38915 := by
  apply closeTree state38915 [] cert38915
  · simp
  · decide
def state38967 := stateFrom [22, 19, 9, 31, 14, 2, 0] 4852814884 2386224008
def cert38967 : SearchTree := .node [(20, .node [(27, .node [])]), (27, .node [])]
theorem tree38967 : Closed state38967 := by
  apply closeTree state38967 [] cert38967
  · simp
  · decide
def state38981 := stateFrom [32, 19, 9, 31, 14, 2, 0] 4852814884 11991509658
def cert38981 : SearchTree := .node [(8, .node []), (20, .node [(27, .node [])]), (27, .node [])]
theorem tree38981 : Closed state38981 := by
  apply closeTree state38981 [] cert38981
  · simp
  · decide
end E34C.Sorted34

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state38982 := stateFrom [19, 9, 31, 14, 2, 0] 4852814884 2317009544
def cert38982 : SearchTree := .node [(5, .node [(3, .node []), (15, .node []), (27, .node [])]), (10, .node [(8, .node []), (15, .node []), (20, .node [])]), (22, .hole 0), (32, .hole 1)]
theorem tree38982 : Closed state38982 := by
  apply closeTree state38982 [state38967, state38981] cert38982
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree38967
    · exact tree38981
  · decide
def state38996 := stateFrom [9, 31, 14, 2, 0] 4836036644 2316452488
def cert38996 : SearchTree := .node [(19, .hole 0), (33, .node [])]
theorem tree38996 : Closed state38996 := by
  apply closeTree state38996 [state38982] cert38996
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree38982
  · decide
def state39057 := stateFrom [27, 26, 19, 31, 14, 2, 0] 4970254500 11932460826
def cert39057 : SearchTree := .node [(15, .node []), (20, .node []), (25, .node [])]
theorem tree39057 : Closed state39057 := by
  apply closeTree state39057 [] cert39057
  · simp
  · decide
def state39067 := stateFrom [32, 26, 19, 31, 14, 2, 0] 4970254500 12167669082
def cert39067 : SearchTree := .node [(3, .node []), (10, .node []), (25, .node []), (30, .node [])]
theorem tree39067 : Closed state39067 := by
  apply closeTree state39067 [] cert39067
  · simp
  · decide
def state39068 := stateFrom [26, 19, 31, 14, 2, 0] 4970254500 2233124104
def cert39068 : SearchTree := .node [(5, .node [(3, .node []), (10, .node [])]), (22, .node [(10, .node [(20, .node [])]), (15, .node []), (20, .node [])]), (27, .hole 0), (32, .hole 1)]
theorem tree39068 : Closed state39068 := by
  apply closeTree state39068 [state39057, state39067] cert39068
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree39057
    · exact tree39067
  · decide
def state39071 := stateFrom [19, 31, 14, 2, 0] 4836036644 2149236744
def cert39071 : SearchTree := .node [(21, .node [(5, .node []), (10, .node []), (22, .node []), (27, .node [])]), (26, .hole 0)]
theorem tree39071 : Closed state39071 := by
  apply closeTree state39071 [state39068] cert39071
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree39068
  · decide
def state39090 := stateFrom [31, 14, 2, 0] 4836036644 2148679688
def cert39090 : SearchTree := .node [(9, .hole 0), (16, .node []), (19, .hole 1), (21, .node []), (26, .node [(33, .node [])]), (33, .node [])]
theorem tree39090 : Closed state39090 := by
  apply closeTree state39090 [state38996, state39071] cert39090
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree38996
    · exact tree39071
  · decide
def state39125 := stateFrom [33, 14, 2, 0] 6446649356 8591556610
def cert39125 : SearchTree := .node [(1, .node []), (11, .node []), (16, .node []), (17, .node []), (30, .node [])]
theorem tree39125 : Closed state39125 := by
  apply closeTree state39125 [] cert39125
  · simp
  · decide
def state39126 := stateFrom [14, 2, 0] 4299165700 1064960
def cert39126 : SearchTree := .node [(15, .hole 0), (17, .node [(16, .node []), (26, .node []), (29, .node []), (33, .node [])]), (19, .hole 1), (20, .hole 2), (21, .hole 3), (23, .hole 4), (24, .hole 5), (27, .hole 6), (28, .hole 7), (29, .hole 8), (30, .node [(20, .node [])]), (31, .hole 9), (33, .hole 10)]
theorem tree39126 : Closed state39126 := by
  apply closeTree state39126 [state38241, state38311, state38331, state38400, state38447, state38732, state38807, state38887, state38915, state39090, state39125] cert39126
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree38241
    · exact tree38311
    · exact tree38331
    · exact tree38400
    · exact tree38447
    · exact tree38732
    · exact tree38807
    · exact tree38887
    · exact tree38915
    · exact tree39090
    · exact tree39125
  · decide
def state39232 := stateFrom [28, 19, 15, 2, 0] 4330758660 1409843536
def cert39232 : SearchTree := .node []
theorem tree39232 : Closed state39232 := by
  apply closeTree state39232 [] cert39232
  · simp
  · decide
def state39235 := stateFrom [33, 19, 15, 2, 0] 4298596356 11811717146
def cert39235 : SearchTree := .node []
theorem tree39235 : Closed state39235 := by
  apply closeTree state39235 [] cert39235
  · simp
  · decide
def state39236 := stateFrom [19, 15, 2, 0] 4297203716 1074298896
def cert39236 : SearchTree := .node [(1, .node [(33, .node [])]), (6, .node []), (8, .node []), (16, .node [(18, .node [])]), (18, .node []), (25, .node []), (28, .hole 0), (33, .hole 1)]
theorem tree39236 : Closed state39236 := by
  apply closeTree state39236 [state39232, state39235] cert39236
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree39232
    · exact tree39235
  · decide
def state39272 := stateFrom [17, 20, 15, 2, 0] 6444883980 538624032
def cert39272 : SearchTree := .node []
theorem tree39272 : Closed state39272 := by
  apply closeTree state39272 [] cert39272
  · simp
  · decide
def state39276 := stateFrom [19, 20, 15, 2, 0] 13961076758 538624032
def cert39276 : SearchTree := .node []
theorem tree39276 : Closed state39276 := by
  apply closeTree state39276 [] cert39276
  · simp
  · decide
def state39281 := stateFrom [22, 20, 15, 2, 0] 4431618180 542691360
def cert39281 : SearchTree := .node []
theorem tree39281 : Closed state39281 := by
  apply closeTree state39281 [] cert39281
  · simp
  · decide
def state39297 := stateFrom [31, 20, 15, 2, 0] 4305790980 2685976616
def cert39297 : SearchTree := .node [(33, .node [(11, .node [(24, .node []), (27, .node [])])])]
theorem tree39297 : Closed state39297 := by
  apply closeTree state39297 [] cert39297
  · simp
  · decide
def state39298 := stateFrom [33, 20, 15, 2, 0] 4297400324 11275911210
def cert39298 : SearchTree := .node []
theorem tree39298 : Closed state39298 := by
  apply closeTree state39298 [] cert39298
  · simp
  · decide
def state39299 := stateFrom [20, 15, 2, 0] 4297400324 538492960
def cert39299 : SearchTree := .node [(7, .node [(33, .node [(8, .node []), (21, .node [(3, .node []), (29, .node [])]), (26, .node [(24, .node [])])])]), (17, .hole 0), (19, .hole 1), (22, .hole 2), (31, .hole 3), (33, .hole 4)]
theorem tree39299 : Closed state39299 := by
  apply closeTree state39299 [state39272, state39276, state39281, state39297, state39298] cert39299
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree39272
    · exact tree39276
    · exact tree39281
    · exact tree39297
    · exact tree39298
  · decide
def state39412 := stateFrom [10, 23, 15, 2, 0] 4833943588 92835072
def cert39412 : SearchTree := .node [(28, .node [(16, .node []), (29, .node [(11, .node [])])])]
theorem tree39412 : Closed state39412 := by
  apply closeTree state39412 [] cert39412
  · simp
  · decide
def state39421 := stateFrom [11, 23, 15, 2, 0] 5375012884 109611776
def cert39421 : SearchTree := .node []
theorem tree39421 : Closed state39421 := by
  apply closeTree state39421 [] cert39421
  · simp
  · decide
def state39427 := stateFrom [14, 23, 15, 2, 0] 12920562182 81320192
def cert39427 : SearchTree := .node []
theorem tree39427 : Closed state39427 := by
  apply closeTree state39427 [] cert39427
  · simp
  · decide
def state39434 := stateFrom [16, 23, 15, 2, 0] 13021225094 77449472
def cert39434 : SearchTree := .node []
theorem tree39434 : Closed state39434 := by
  apply closeTree state39434 [] cert39434
  · simp
  · decide
def state39454 := stateFrom [17, 23, 15, 2, 0] 4565508164 76187904
def cert39454 : SearchTree := .node [(19, .node [])]
theorem tree39454 : Closed state39454 := by
  apply closeTree state39454 [] cert39454
  · simp
  · decide
def state39491 := stateFrom [28, 18, 23, 15, 2, 0] 6998205484 344820032
def cert39491 : SearchTree := .node [(29, .node [])]
theorem tree39491 : Closed state39491 := by
  apply closeTree state39491 [] cert39491
  · simp
  · decide
def state39492 := stateFrom [18, 23, 15, 2, 0] 6981427244 76384512
def cert39492 : SearchTree := .node [(20, .node [(3, .node [(1, .node []), (8, .node [])]), (29, .node [(8, .node []), (24, .node []), (27, .node [])])]), (28, .hole 0)]
theorem tree39492 : Closed state39492 := by
  apply closeTree state39492 [state39491] cert39492
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree39491
  · decide
def state39500 := stateFrom [19, 23, 15, 2, 0] 5370814484 76187904
def cert39500 : SearchTree := .node []
theorem tree39500 : Closed state39500 := by
  apply closeTree state39500 [] cert39500
  · simp
  · decide
def state39504 := stateFrom [20, 23, 15, 2, 0] 6981427244 77449472
def cert39504 : SearchTree := .node []
theorem tree39504 : Closed state39504 := by
  apply closeTree state39504 [] cert39504
  · simp
  · decide
def state39507 := stateFrom [22, 23, 15, 2, 0] 13021225094 81320192
def cert39507 : SearchTree := .node []
theorem tree39507 : Closed state39507 := by
  apply closeTree state39507 [] cert39507
  · simp
  · decide
def state39509 := stateFrom [24, 23, 15, 2, 0] 12920562182 97033472
def cert39509 : SearchTree := .node []
theorem tree39509 : Closed state39509 := by
  apply closeTree state39509 [] cert39509
  · simp
  · decide
def state39513 := stateFrom [25, 23, 15, 2, 0] 4313850884 109611776
def cert39513 : SearchTree := .node []
theorem tree39513 : Closed state39513 := by
  apply closeTree state39513 [] cert39513
  · simp
  · decide
def state39517 := stateFrom [27, 23, 15, 2, 0] 5375012884 243829632
def cert39517 : SearchTree := .node []
theorem tree39517 : Closed state39517 := by
  apply closeTree state39517 [] cert39517
  · simp
  · decide
def state39525 := stateFrom [28, 23, 15, 2, 0] 4833943588 344492352
def cert39525 : SearchTree := .node [(33, .node [])]
theorem tree39525 : Closed state39525 := by
  apply closeTree state39525 [] cert39525
  · simp
  · decide
def state39527 := stateFrom [29, 23, 15, 2, 0] 4566573124 747145632
def cert39527 : SearchTree := .node []
theorem tree39527 : Closed state39527 := by
  apply closeTree state39527 [] cert39527
  · simp
  · decide
def state39528 := stateFrom [33, 23, 15, 2, 0] 4314178564 10813475082
def cert39528 : SearchTree := .node []
theorem tree39528 : Closed state39528 := by
  apply closeTree state39528 [] cert39528
  · simp
  · decide
def state39529 := stateFrom [23, 15, 2, 0] 4297072644 76056832
def cert39529 : SearchTree := .node [(1, .node [(3, .node [(12, .node [(26, .node [])])])]), (3, .node []), (5, .node []), (6, .node []), (9, .node []), (10, .hole 0), (11, .hole 1), (14, .hole 2), (16, .hole 3), (17, .hole 4), (18, .hole 5), (19, .hole 6), (20, .hole 7), (22, .hole 8), (24, .hole 9), (25, .hole 10), (27, .hole 11), (28, .hole 12), (29, .hole 13), (33, .hole 14)]
theorem tree39529 : Closed state39529 := by
  apply closeTree state39529 [state39412, state39421, state39427, state39434, state39454, state39492, state39500, state39504, state39507, state39509, state39513, state39517, state39525, state39527, state39528] cert39529
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree39412
    · exact tree39421
    · exact tree39427
    · exact tree39434
    · exact tree39454
    · exact tree39492
    · exact tree39500
    · exact tree39504
    · exact tree39507
    · exact tree39509
    · exact tree39513
    · exact tree39517
    · exact tree39525
    · exact tree39527
    · exact tree39528
  · decide
end E34C.Sorted34
