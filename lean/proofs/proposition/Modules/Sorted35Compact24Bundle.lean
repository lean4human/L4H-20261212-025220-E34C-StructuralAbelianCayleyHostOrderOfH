import Sorted35Compact22Bundle

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state13423 := stateFrom [23, 9, 16, 8, 1, 0] 17451499650 214512384
def cert13423 : SearchTree := .node [(6, .node [(13, .node []), (27, .node [])]), (14, .node [(13, .node [])]), (20, .hole 0), (34, .hole 1)]
theorem tree13423 : Closed state13423 := by
  apply closeTree state13423 [state13408, state13422] cert13423
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree13408
    · exact tree13422
  · decide
def state13456 := stateFrom [34, 30, 9, 16, 8, 1, 0] 17455702146 12583896948
def cert13456 : SearchTree := .node [(6, .node []), (27, .node [])]
theorem tree13456 : Closed state13456 := by
  apply closeTree state13456 [] cert13456
  · simp
  · decide
def state13457 := stateFrom [30, 9, 16, 8, 1, 0] 17455702146 1812530016
def cert13457 : SearchTree := .node [(13, .node [(6, .node []), (27, .node [])]), (20, .node [(6, .node []), (27, .node [])]), (34, .hole 0)]
theorem tree13457 : Closed state13457 := by
  apply closeTree state13457 [state13456] cert13457
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree13456
  · decide
def state13460 := stateFrom [9, 16, 8, 1, 0] 17449386114 201917184
def cert13460 : SearchTree := .node [(23, .hole 0), (30, .hole 1)]
theorem tree13460 : Closed state13460 := by
  apply closeTree state13460 [state13423, state13457] cert13460
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree13423
    · exact tree13457
  · decide
def state13495 := stateFrom [16, 8, 1, 0] 17449386114 134807808
def cert13495 : SearchTree := .node [(9, .hole 0), (12, .node []), (14, .node []), (17, .node []), (23, .node []), (25, .node []), (30, .node []), (31, .node []), (33, .node [])]
theorem tree13495 : Closed state13495 := by
  apply closeTree state13495 [state13460] cert13495
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree13460
  · decide
def state13538 := stateFrom [17, 8, 1, 0] 17448894594 201720576
def cert13538 : SearchTree := .node [(10, .node []), (15, .node []), (18, .node []), (24, .node []), (27, .node []), (33, .node [])]
theorem tree13538 : Closed state13538 := by
  apply closeTree state13538 [] cert13538
  · simp
  · decide
def state13612 := stateFrom [25, 19, 8, 1, 0] 17985568962 185142528
def cert13612 : SearchTree := .node [(26, .node [(6, .node [(5, .node []), (23, .node [])]), (34, .node [])]), (31, .node [(6, .node [])])]
theorem tree13612 : Closed state13612 := by
  apply closeTree state13612 [] cert13612
  · simp
  · decide
def state13614 := stateFrom [31, 19, 8, 1, 0] 17457090690 3372812592
def cert13614 : SearchTree := .node []
theorem tree13614 : Closed state13614 := by
  apply closeTree state13614 [] cert13614
  · simp
  · decide
def state13615 := stateFrom [33, 19, 8, 1, 0] 17484366978 13036488972
def cert13615 : SearchTree := .node []
theorem tree13615 : Closed state13615 := by
  apply closeTree state13615 [] cert13615
  · simp
  · decide
def state13616 := stateFrom [19, 8, 1, 0] 17448697986 151587072
def cert13616 : SearchTree := .node [(9, .node []), (12, .node []), (13, .node [(14, .node [])]), (14, .node []), (15, .node []), (20, .node []), (25, .hole 0), (26, .node []), (31, .hole 1), (33, .hole 2)]
theorem tree13616 : Closed state13616 := by
  apply closeTree state13616 [state13612, state13614, state13615] cert13616
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree13612
    · exact tree13614
    · exact tree13615
  · decide
def state13653 := stateFrom [20, 8, 1, 0] 17448894594 143692032
def cert13653 : SearchTree := .node [(9, .node []), (14, .node []), (21, .node []), (24, .node []), (27, .node [])]
theorem tree13653 : Closed state13653 := by
  apply closeTree state13653 [] cert13653
  · simp
  · decide
def state13703 := stateFrom [21, 8, 1, 0] 17449386114 140534016
def cert13703 : SearchTree := .node [(6, .node []), (9, .node []), (14, .node []), (23, .node [])]
theorem tree13703 : Closed state13703 := by
  apply closeTree state13703 [] cert13703
  · simp
  · decide
def state13740 := stateFrom [28, 30, 9, 23, 8, 1, 0] 17454620802 10411938660
def cert13740 : SearchTree := .node [(6, .node []), (27, .node [])]
theorem tree13740 : Closed state13740 := by
  apply closeTree state13740 [] cert13740
  · simp
  · decide
def state13757 := stateFrom [34, 30, 9, 23, 8, 1, 0] 17454620802 12609167220
def cert13757 : SearchTree := .node [(6, .node []), (12, .node [(20, .node [])]), (20, .node []), (27, .node []), (33, .node [])]
theorem tree13757 : Closed state13757 := by
  apply closeTree state13757 [] cert13757
  · simp
  · decide
def state13758 := stateFrom [30, 9, 23, 8, 1, 0] 17454620802 1821414240
def cert13758 : SearchTree := .node [(13, .node [(6, .node []), (12, .node [(20, .node [])]), (20, .node [(26, .node [])]), (26, .node []), (27, .node [])]), (28, .hole 0), (34, .hole 1)]
theorem tree13758 : Closed state13758 := by
  apply closeTree state13758 [state13740, state13757] cert13758
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree13740
    · exact tree13757
  · decide
def state13760 := stateFrom [9, 23, 8, 1, 0] 17454620802 210801408
def cert13760 : SearchTree := .node [(30, .hole 0)]
theorem tree13760 : Closed state13760 := by
  apply closeTree state13760 [state13758] cert13760
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree13758
  · decide
def state13787 := stateFrom [23, 8, 1, 0] 17452507266 143692032
def cert13787 : SearchTree := .node [(9, .hole 0), (10, .node []), (17, .node []), (21, .node []), (30, .node []), (33, .node [])]
theorem tree13787 : Closed state13787 := by
  apply closeTree state13787 [state13760] cert13787
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree13760
  · decide
def state13830 := stateFrom [24, 8, 1, 0] 17456697474 151587072
def cert13830 : SearchTree := .node [(9, .node []), (10, .node []), (15, .node []), (17, .node []), (20, .node []), (25, .node [(31, .node [])]), (31, .node [])]
theorem tree13830 : Closed state13830 := by
  apply closeTree state13830 [] cert13830
  · simp
  · decide
def state13870 := stateFrom [19, 25, 8, 1, 0] 18001955010 168756480
def cert13870 : SearchTree := .node [(31, .node [(6, .node [(5, .node []), (17, .node [])]), (23, .node [])])]
theorem tree13870 : Closed state13870 := by
  apply closeTree state13870 [] cert13870
  · simp
  · decide
def state13878 := stateFrom [25, 8, 1, 0] 17465084034 168166656
def cert13878 : SearchTree := .node [(9, .node []), (14, .node [(19, .node [])]), (19, .hole 0), (31, .node []), (32, .node [])]
theorem tree13878 : Closed state13878 := by
  apply closeTree state13878 [state13870] cert13878
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree13870
  · decide
def state13907 := stateFrom [26, 8, 1, 0] 17481860226 201720576
def cert13907 : SearchTree := .node [(15, .node []), (19, .node []), (27, .node []), (33, .node [])]
theorem tree13907 : Closed state13907 := by
  apply closeTree state13907 [] cert13907
  · simp
  · decide
def state13965 := stateFrom [27, 8, 1, 0] 17515414146 134807808
def cert13965 : SearchTree := .node [(6, .node []), (15, .node []), (17, .node [(18, .node [])]), (18, .node []), (20, .node []), (21, .node []), (25, .node [])]
theorem tree13965 : Closed state13965 := by
  apply closeTree state13965 [] cert13965
  · simp
  · decide
def state14046 := stateFrom [18, 29, 8, 1, 0] 17498639490 673595712
def cert14046 : SearchTree := .node [(19, .node [(10, .node [(21, .node [])])])]
theorem tree14046 : Closed state14046 := by
  apply closeTree state14046 [] cert14046
  · simp
  · decide
end E34C.Sorted35

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state14050 := stateFrom [19, 29, 8, 1, 0] 17498639490 674185536
def cert14050 : SearchTree := .node []
theorem tree14050 : Closed state14050 := by
  apply closeTree state14050 [] cert14050
  · simp
  · decide
def state14056 := stateFrom [24, 29, 8, 1, 0] 18522636450 698374464
def cert14056 : SearchTree := .node []
theorem tree14056 : Closed state14056 := by
  apply closeTree state14056 [] cert14056
  · simp
  · decide
def state14059 := stateFrom [25, 29, 8, 1, 0] 19596181650 723537216
def cert14059 : SearchTree := .node []
theorem tree14059 : Closed state14059 := by
  apply closeTree state14059 [] cert14059
  · simp
  · decide
def state14062 := stateFrom [26, 29, 8, 1, 0] 21743665290 773867328
def cert14062 : SearchTree := .node []
theorem tree14062 : Closed state14062 := by
  apply closeTree state14062 [] cert14062
  · simp
  · decide
def state14064 := stateFrom [27, 29, 8, 1, 0] 26038829190 740311872
def cert14064 : SearchTree := .node []
theorem tree14064 : Closed state14064 := by
  apply closeTree state14064 [] cert14064
  · simp
  · decide
def state14066 := stateFrom [30, 29, 8, 1, 0] 17452507266 1746944352
def cert14066 : SearchTree := .node []
theorem tree14066 : Closed state14066 := by
  apply closeTree state14066 [] cert14066
  · simp
  · decide
def state14067 := stateFrom [31, 29, 8, 1, 0] 26046632070 3894428016
def cert14067 : SearchTree := .node []
theorem tree14067 : Closed state14067 := by
  apply closeTree state14067 [] cert14067
  · simp
  · decide
def state14068 := stateFrom [33, 29, 8, 1, 0] 19629343890 13558104396
def cert14068 : SearchTree := .node []
theorem tree14068 : Closed state14068 := by
  apply closeTree state14068 [] cert14068
  · simp
  · decide
def state14069 := stateFrom [29, 8, 1, 0] 17448304770 673202496
def cert14069 : SearchTree := .node [(3, .node []), (5, .node []), (6, .node []), (9, .node []), (10, .node []), (11, .node []), (12, .node []), (17, .node []), (18, .hole 0), (19, .hole 1), (24, .hole 2), (25, .hole 3), (26, .hole 4), (27, .hole 5), (30, .hole 6), (31, .hole 7), (33, .hole 8)]
theorem tree14069 : Closed state14069 := by
  apply closeTree state14069 [state14046, state14050, state14056, state14059, state14062, state14064, state14066, state14067, state14068] cert14069
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree14046
    · exact tree14050
    · exact tree14056
    · exact tree14059
    · exact tree14062
    · exact tree14064
    · exact tree14066
    · exact tree14067
    · exact tree14068
  · decide
def state14104 := stateFrom [34, 23, 9, 30, 8, 1, 0] 17988370626 12075417396
def cert14104 : SearchTree := .node [(13, .node []), (27, .node [])]
theorem tree14104 : Closed state14104 := by
  apply closeTree state14104 [] cert14104
  · simp
  · decide
def state14105 := stateFrom [23, 9, 30, 8, 1, 0] 17988370626 1287664416
def cert14105 : SearchTree := .node [(6, .node [(13, .node []), (27, .node [])]), (20, .node [(13, .node []), (27, .node [])]), (34, .hole 0)]
theorem tree14105 : Closed state14105 := by
  apply closeTree state14105 [state14104] cert14105
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree14104
  · decide
def state14110 := stateFrom [9, 30, 8, 1, 0] 17987289282 1279271712
def cert14110 : SearchTree := .node [(23, .hole 0)]
theorem tree14110 : Closed state14110 := by
  apply closeTree state14110 [state14105] cert14110
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree14105
  · decide
def state14145 := stateFrom [30, 8, 1, 0] 17985175746 1212162336
def cert14145 : SearchTree := .node [(9, .hole 0), (14, .node []), (19, .node [(31, .node [])]), (23, .node []), (24, .node []), (31, .node [])]
theorem tree14145 : Closed state14145 := by
  apply closeTree state14145 [state14110] cert14145
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree14110
  · decide
def state14196 := stateFrom [26, 31, 8, 1, 0] 18522439842 2390759184
def cert14196 : SearchTree := .node []
theorem tree14196 : Closed state14196 := by
  apply closeTree state14196 [] cert14196
  · simp
  · decide
def state14198 := stateFrom [31, 8, 1, 0] 18522046626 2290094352
def cert14198 : SearchTree := .node [(3, .node []), (9, .node []), (10, .node []), (13, .node [(14, .node [])]), (14, .node []), (24, .node []), (25, .node []), (26, .hole 0)]
theorem tree14198 : Closed state14198 := by
  apply closeTree state14198 [state14196] cert14198
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree14196
  · decide
def state14261 := stateFrom [25, 32, 8, 1, 0] 19596181650 4479520008
def cert14261 : SearchTree := .node []
theorem tree14261 : Closed state14261 := by
  apply closeTree state14261 [] cert14261
  · simp
  · decide
def state14265 := stateFrom [33, 32, 8, 1, 0] 19629343890 13035899148
def cert14265 : SearchTree := .node []
theorem tree14265 : Closed state14265 := by
  apply closeTree state14265 [] cert14265
  · simp
  · decide
def state14266 := stateFrom [32, 8, 1, 0] 19595788434 4445964552
def cert14266 : SearchTree := .node [(3, .node []), (6, .node []), (9, .node []), (12, .node []), (15, .node [(33, .node [])]), (18, .node []), (20, .node []), (25, .hole 0), (33, .hole 1)]
theorem tree14266 : Closed state14266 := by
  apply closeTree state14266 [state14261, state14265] cert14266
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree14261
    · exact tree14265
  · decide
def state14307 := stateFrom [33, 8, 1, 0] 21743272074 8757708036
def cert14307 : SearchTree := .node [(5, .node []), (9, .node []), (12, .node []), (15, .node []), (26, .node []), (27, .node []), (30, .node [])]
theorem tree14307 : Closed state14307 := by
  apply closeTree state14307 [] cert14307
  · simp
  · decide
def state14308 := stateFrom [8, 1, 0] 17448304770 134217984
def cert14308 : SearchTree := .node [(10, .node [(3, .node []), (11, .node []), (15, .node []), (17, .node []), (19, .node [])]), (11, .hole 0), (12, .hole 1), (13, .hole 2), (14, .hole 3), (16, .hole 4), (17, .hole 5), (19, .hole 6), (20, .hole 7), (21, .hole 8), (23, .hole 9), (24, .hole 10), (25, .hole 11), (26, .hole 12), (27, .hole 13), (29, .hole 14), (30, .hole 15), (31, .hole 16), (32, .hole 17), (33, .hole 18)]
theorem tree14308 : Closed state14308 := by
  apply closeTree state14308 [state13170, state13229, state13325, state13373, state13495, state13538, state13616, state13653, state13703, state13787, state13830, state13878, state13907, state13965, state14069, state14145, state14198, state14266, state14307] cert14308
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree13170
    · exact tree13229
    · exact tree13325
    · exact tree13373
    · exact tree13495
    · exact tree13538
    · exact tree13616
    · exact tree13653
    · exact tree13703
    · exact tree13787
    · exact tree13830
    · exact tree13878
    · exact tree13907
    · exact tree13965
    · exact tree14069
    · exact tree14145
    · exact tree14198
    · exact tree14266
    · exact tree14307
  · decide
def state14395 := stateFrom [12, 9, 1, 0] 17330866434 4370469384
def cert14395 : SearchTree := .node [(4, .node []), (10, .node []), (13, .node []), (16, .node []), (20, .node []), (23, .node [])]
theorem tree14395 : Closed state14395 := by
  apply closeTree state14395 [] cert14395
  · simp
  · decide
def state14429 := stateFrom [13, 9, 1, 0] 17322479874 2218795536
def cert14429 : SearchTree := .node [(11, .node []), (21, .node [(32, .node [])]), (25, .node []), (29, .node []), (32, .node [])]
theorem tree14429 : Closed state14429 := by
  apply closeTree state14429 [] cert14429
  · simp
  · decide
def state14472 := stateFrom [14, 9, 1, 0] 17318289666 1142964768
def cert14472 : SearchTree := .node [(6, .node []), (10, .node []), (15, .node []), (29, .node []), (31, .node []), (32, .node [])]
theorem tree14472 : Closed state14472 := by
  apply closeTree state14472 [] cert14472
  · simp
  · decide
def state14529 := stateFrom [27, 23, 16, 15, 9, 1, 0] 17584636290 2782902864
def cert14529 : SearchTree := .node [(6, .node [(19, .node []), (26, .node [])]), (13, .node []), (19, .node []), (20, .node []), (26, .node [])]
theorem tree14529 : Closed state14529 := by
  apply closeTree state14529 [] cert14529
  · simp
  · decide
def state14544 := stateFrom [34, 23, 16, 15, 9, 1, 0] 17584636290 9258909252
def cert14544 : SearchTree := .node [(6, .node [(26, .node [])]), (13, .node []), (20, .node []), (26, .node []), (33, .node [])]
theorem tree14544 : Closed state14544 := by
  apply closeTree state14544 [] cert14544
  · simp
  · decide
def state14545 := stateFrom [23, 16, 15, 9, 1, 0] 17584636290 618246720
def cert14545 : SearchTree := .node [(21, .node [(13, .node []), (20, .node [])]), (27, .hole 0), (34, .hole 1)]
theorem tree14545 : Closed state14545 := by
  apply closeTree state14545 [state14529, state14544] cert14545
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree14529
    · exact tree14544
  · decide
def state14547 := stateFrom [16, 15, 9, 1, 0] 17584636290 605651520
def cert14547 : SearchTree := .node [(23, .hole 0)]
theorem tree14547 : Closed state14547 := by
  apply closeTree state14547 [state14545] cert14547
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree14545
  · decide
def state14560 := stateFrom [15, 9, 1, 0] 17316200706 605061696
def cert14560 : SearchTree := .node [(7, .node []), (10, .node []), (16, .hole 0), (17, .node []), (23, .node [])]
theorem tree14560 : Closed state14560 := by
  apply closeTree state14560 [state14547] cert14560
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree14547
  · decide
def state14633 := stateFrom [29, 16, 9, 1, 0] 17319371010 873005760
def cert14633 : SearchTree := .node [(30, .node [(13, .node []), (20, .node [(6, .node [])]), (27, .node [(6, .node [])]), (34, .node [])])]
theorem tree14633 : Closed state14633 := by
  apply closeTree state14633 [] cert14633
  · simp
  · decide
def state14642 := stateFrom [31, 16, 9, 1, 0] 17319371010 3557360304
def cert14642 : SearchTree := .node []
theorem tree14642 : Closed state14642 := by
  apply closeTree state14642 [] cert14642
  · simp
  · decide
end E34C.Sorted35
