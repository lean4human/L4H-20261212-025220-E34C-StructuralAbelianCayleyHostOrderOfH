import Sorted33Compact14Bundle

namespace E34C.Sorted33
set_option maxRecDepth 10000
def state9739 := stateFrom [24, 11, 1, 0] 4303356930 22030848
def cert9739 : SearchTree := .node [(3, .node []), (5, .node []), (8, .node []), (14, .node []), (16, .node []), (17, .node []), (18, .node []), (19, .node []), (21, .hole 0), (25, .hole 1), (27, .hole 2), (28, .hole 3)]
theorem tree9739 : Closed state9739 := by
  apply closeTree state9739 [state9728, state9733, state9736, state9737] cert9739
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree9728
    · exact tree9733
    · exact tree9736
    · exact tree9737
  · decide
def state9788 := stateFrom [20, 25, 11, 1, 0] 4588570146 39348480
def cert9788 : SearchTree := .node []
theorem tree9788 : Closed state9788 := by
  apply closeTree state9788 [] cert9788
  · simp
  · decide
def state9791 := stateFrom [21, 25, 11, 1, 0] 4857005586 41449728
def cert9791 : SearchTree := .node []
theorem tree9791 : Closed state9791 := by
  apply closeTree state9791 [] cert9791
  · simp
  · decide
def state9795 := stateFrom [26, 25, 11, 1, 0] 4320429570 105400704
def cert9795 : SearchTree := .node []
theorem tree9795 : Closed state9795 := by
  apply closeTree state9795 [] cert9795
  · simp
  · decide
def state9799 := stateFrom [25, 11, 1, 0] 4320134658 38291712
def cert9799 : SearchTree := .node [(12, .node []), (15, .node [(20, .node [(28, .node [])])]), (16, .node [(20, .node [(28, .node [])])]), (18, .node []), (20, .hole 0), (21, .hole 1), (26, .hole 2)]
theorem tree9799 : Closed state9799 := by
  apply closeTree state9799 [state9788, state9791, state9795] cert9799
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree9788
    · exact tree9791
    · exact tree9795
  · decide
def state9830 := stateFrom [26, 11, 1, 0] 4336911618 71600256
def cert9830 : SearchTree := .node [(3, .node [(27, .node [(8, .node [])])]), (27, .node [])]
theorem tree9830 : Closed state9830 := by
  apply closeTree state9830 [] cert9830
  · simp
  · decide
def state9864 := stateFrom [27, 11, 1, 0] 4370465922 138610752
def cert9864 : SearchTree := .node [(3, .node []), (4, .node []), (18, .node [(19, .node [])]), (19, .node [])]
theorem tree9864 : Closed state9864 := by
  apply closeTree state9864 [] cert9864
  · simp
  · decide
def state9893 := stateFrom [28, 11, 1, 0] 4437574722 272828448
def cert9893 : SearchTree := .node [(5, .node []), (18, .node [])]
theorem tree9893 : Closed state9893 := by
  apply closeTree state9893 [] cert9893
  · simp
  · decide
def state9912 := stateFrom [29, 11, 1, 0] 4571792418 541362192
def cert9912 : SearchTree := .node [(12, .node []), (20, .node []), (30, .node [])]
theorem tree9912 : Closed state9912 := by
  apply closeTree state9912 [] cert9912
  · simp
  · decide
def state9934 := stateFrom [30, 11, 1, 0] 4840227858 1078478856
def cert9934 : SearchTree := .node [(7, .node []), (20, .node []), (21, .node []), (31, .node [])]
theorem tree9934 : Closed state9934 := by
  apply closeTree state9934 [] cert9934
  · simp
  · decide
def state9961 := stateFrom [31, 11, 1, 0] 5377098762 2152736772
def cert9961 : SearchTree := .node [(8, .node []), (14, .node []), (21, .node []), (28, .node [])]
theorem tree9961 : Closed state9961 := by
  apply closeTree state9961 [] cert9961
  · simp
  · decide
def state9962 := stateFrom [11, 1, 0] 4303356930 4196352
def cert9962 : SearchTree := .node [(13, .node [(3, .node []), (14, .node []), (25, .node [])]), (14, .hole 0), (15, .node [(13, .node []), (16, .node []), (25, .node [])]), (16, .hole 1), (18, .hole 2), (19, .hole 3), (20, .hole 4), (22, .hole 5), (24, .hole 6), (25, .hole 7), (26, .hole 8), (27, .hole 9), (28, .hole 10), (29, .hole 11), (30, .hole 12), (31, .hole 13)]
theorem tree9962 : Closed state9962 := by
  apply closeTree state9962 [state9480, state9519, state9567, state9591, state9632, state9679, state9739, state9799, state9830, state9864, state9893, state9912, state9934, state9961] cert9962
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree9480
    · exact tree9519
    · exact tree9567
    · exact tree9591
    · exact tree9632
    · exact tree9679
    · exact tree9739
    · exact tree9799
    · exact tree9830
    · exact tree9864
    · exact tree9893
    · exact tree9912
    · exact tree9934
    · exact tree9961
  · decide
def state10016 := stateFrom [15, 12, 1, 0] 4299704322 1076137992
def cert10016 : SearchTree := .node [(4, .node []), (13, .node []), (16, .node []), (26, .node []), (29, .node []), (31, .node [])]
theorem tree10016 : Closed state10016 := by
  apply closeTree state10016 [] cert10016
  · simp
  · decide
def state10063 := stateFrom [30, 16, 12, 1, 0] 4299999234 1612910616
def cert10063 : SearchTree := .node [(31, .node [(14, .node [(28, .node [])]), (18, .node [(4, .node [])])])]
theorem tree10063 : Closed state10063 := by
  apply closeTree state10063 [] cert10063
  · simp
  · decide
def state10065 := stateFrom [16, 12, 1, 0] 4299458562 539168784
def cert10065 : SearchTree := .node [(5, .node []), (13, .node []), (14, .node []), (17, .node []), (27, .node []), (30, .hole 0), (31, .node [])]
theorem tree10065 : Closed state10065 := by
  apply closeTree state10065 [state10063] cert10065
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree10063
  · decide
def state10112 := stateFrom [28, 18, 12, 1, 0] 4307749890 405049440
def cert10112 : SearchTree := .node [(29, .node [(10, .node [(9, .node []), (21, .node [])]), (16, .node [(15, .node [])])])]
theorem tree10112 : Closed state10112 := by
  apply closeTree state10112 [] cert10112
  · simp
  · decide
def state10115 := stateFrom [18, 12, 1, 0] 4299360258 136613952
def cert10115 : SearchTree := .node [(7, .node []), (13, .node []), (15, .node []), (19, .node []), (28, .hole 0), (29, .node [])]
theorem tree10115 : Closed state10115 := by
  apply closeTree state10115 [state10112] cert10115
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree10112
  · decide
def state10155 := stateFrom [19, 12, 1, 0] 4299458562 69750912
def cert10155 : SearchTree := .node [(4, .node []), (8, .node []), (13, .node []), (20, .node []), (27, .node []), (30, .node [])]
theorem tree10155 : Closed state10155 := by
  apply closeTree state10155 [] cert10155
  · simp
  · decide
def state10182 := stateFrom [20, 12, 1, 0] 4299704322 36712704
def cert10182 : SearchTree := .node [(9, .node []), (13, .node []), (21, .node []), (26, .node []), (31, .node [])]
theorem tree10182 : Closed state10182 := by
  apply closeTree state10182 [] cert10182
  · simp
  · decide
def state10246 := stateFrom [14, 13, 24, 12, 1, 0] 6455036934 20476416
def cert10246 : SearchTree := .node [(31, .node [(9, .node [(21, .node []), (30, .node [])]), (20, .node []), (21, .node [(30, .node [])]), (30, .node [])])]
theorem tree10246 : Closed state10246 := by
  apply closeTree state10246 [] cert10246
  · simp
  · decide
def state10263 := stateFrom [13, 24, 12, 1, 0] 4307553282 19935744
def cert10263 : SearchTree := .node [(14, .hole 0), (18, .node [])]
theorem tree10263 : Closed state10263 := by
  apply closeTree state10263 [state10246] cert10263
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree10246
  · decide
def state10291 := stateFrom [24, 12, 1, 0] 4307553282 18878976
def cert10291 : SearchTree := .node [(7, .node []), (13, .hole 0), (14, .node []), (18, .node []), (25, .node [])]
theorem tree10291 : Closed state10291 := by
  apply closeTree state10291 [state10263] cert10291
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree10263
  · decide
def state10322 := stateFrom [25, 12, 1, 0] 4315941378 36712704
def cert10322 : SearchTree := .node [(3, .node []), (14, .node []), (21, .node [])]
theorem tree10322 : Closed state10322 := by
  apply closeTree state10322 [] cert10322
  · simp
  · decide
end E34C.Sorted33

namespace E34C.Sorted33
set_option maxRecDepth 10000
def state10351 := stateFrom [26, 12, 1, 0] 4332718338 69750912
def cert10351 : SearchTree := .node [(4, .node []), (15, .node []), (20, .node []), (27, .node [])]
theorem tree10351 : Closed state10351 := by
  apply closeTree state10351 [] cert10351
  · simp
  · decide
def state10388 := stateFrom [27, 12, 1, 0] 4366272642 136613952
def cert10388 : SearchTree := .node [(5, .node []), (13, .node []), (16, .node []), (19, .node [(20, .node [])]), (20, .node []), (28, .node [])]
theorem tree10388 : Closed state10388 := by
  apply closeTree state10388 [] cert10388
  · simp
  · decide
def state10410 := stateFrom [28, 12, 1, 0] 4433381442 270733344
def cert10410 : SearchTree := .node [(13, .node []), (18, .node [])]
theorem tree10410 : Closed state10410 := by
  apply closeTree state10410 [] cert10410
  · simp
  · decide
def state10433 := stateFrom [29, 12, 1, 0] 4567599138 539168784
def cert10433 : SearchTree := .node [(7, .node []), (18, .node [])]
theorem tree10433 : Closed state10433 := by
  apply closeTree state10433 [] cert10433
  · simp
  · decide
def state10469 := stateFrom [30, 12, 1, 0] 4836034578 1076137992
def cert10469 : SearchTree := .node [(8, .node []), (13, .node []), (16, .node []), (19, .node []), (26, .node []), (31, .node [])]
theorem tree10469 : Closed state10469 := by
  apply closeTree state10469 [] cert10469
  · simp
  · decide
def state10495 := stateFrom [31, 12, 1, 0] 5372905482 2150125572
def cert10495 : SearchTree := .node [(9, .node []), (13, .node []), (15, .node []), (20, .node []), (28, .node [])]
theorem tree10495 : Closed state10495 := by
  apply closeTree state10495 [] cert10495
  · simp
  · decide
def state10496 := stateFrom [12, 1, 0] 4299163650 2101248
def cert10496 : SearchTree := .node [(14, .node [(3, .node []), (15, .node []), (25, .node [])]), (15, .hole 0), (16, .hole 1), (18, .hole 2), (19, .hole 3), (20, .hole 4), (21, .node [(10, .node []), (25, .node [])]), (24, .hole 5), (25, .hole 6), (26, .hole 7), (27, .hole 8), (28, .hole 9), (29, .hole 10), (30, .hole 11), (31, .hole 12)]
theorem tree10496 : Closed state10496 := by
  apply closeTree state10496 [state10016, state10065, state10115, state10155, state10182, state10291, state10322, state10351, state10388, state10410, state10433, state10469, state10495] cert10496
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree10016
    · exact tree10065
    · exact tree10115
    · exact tree10155
    · exact tree10182
    · exact tree10291
    · exact tree10322
    · exact tree10351
    · exact tree10388
    · exact tree10410
    · exact tree10433
    · exact tree10469
    · exact tree10495
  · decide
def state10539 := stateFrom [16, 13, 1, 0] 4297363458 1074995208
def cert10539 : SearchTree := .node [(4, .node []), (14, .node []), (17, .node []), (28, .node []), (31, .node [])]
theorem tree10539 : Closed state10539 := by
  apply closeTree state10539 [] cert10539
  · simp
  · decide
def state10579 := stateFrom [30, 18, 13, 1, 0] 4297265154 1880399928
def cert10579 : SearchTree := .node []
theorem tree10579 : Closed state10579 := by
  apply closeTree state10579 [] cert10579
  · simp
  · decide
def state10580 := stateFrom [18, 13, 1, 0] 4297265154 269787168
def cert10580 : SearchTree := .node [(6, .node []), (14, .node []), (19, .node []), (24, .node []), (29, .node [(30, .node [(11, .node [(10, .node [])])])]), (30, .hole 0)]
theorem tree10580 : Closed state10580 := by
  apply closeTree state10580 [state10579] cert10580
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree10579
  · decide
def state10607 := stateFrom [19, 13, 1, 0] 4297363458 135815232
def cert10607 : SearchTree := .node [(4, .node []), (20, .node []), (28, .node []), (31, .node [])]
theorem tree10607 : Closed state10607 := by
  apply closeTree state10607 [] cert10607
  · simp
  · decide
def state10633 := stateFrom [20, 13, 1, 0] 4297609218 68165760
def cert10633 : SearchTree := .node [(8, .node []), (25, .node [])]
theorem tree10633 : Closed state10633 := by
  apply closeTree state10633 [] cert10633
  · simp
  · decide
def state10683 := stateFrom [14, 22, 13, 1, 0] 4330623234 22571520
def cert10683 : SearchTree := .node [(30, .node [(8, .node [(24, .node [])])])]
theorem tree10683 : Closed state10683 := by
  apply closeTree state10683 [] cert10683
  · simp
  · decide
def state10694 := stateFrom [17, 22, 13, 1, 0] 5102374962 22227456
def cert10694 : SearchTree := .node []
theorem tree10694 : Closed state10694 := by
  apply closeTree state10694 [] cert10694
  · simp
  · decide
def state10698 := stateFrom [18, 22, 13, 1, 0] 5102374962 22522368
def cert10698 : SearchTree := .node []
theorem tree10698 : Closed state10698 := by
  apply closeTree state10698 [] cert10698
  · simp
  · decide
def state10702 := stateFrom [19, 22, 13, 1, 0] 5505028170 22866432
def cert10702 : SearchTree := .node []
theorem tree10702 : Closed state10702 := by
  apply closeTree state10702 [] cert10702
  · simp
  · decide
def state10705 := stateFrom [25, 22, 13, 1, 0] 5370810378 55585536
def cert10705 : SearchTree := .node []
theorem tree10705 : Closed state10705 := by
  apply closeTree state10705 [] cert10705
  · simp
  · decide
def state10706 := stateFrom [27, 22, 13, 1, 0] 4566044706 223357632
def cert10706 : SearchTree := .node []
theorem tree10706 : Closed state10706 := by
  apply closeTree state10706 [] cert10706
  · simp
  · decide
def state10708 := stateFrom [30, 22, 13, 1, 0] 4330819842 1632643608
def cert10708 : SearchTree := .node []
theorem tree10708 : Closed state10708 := by
  apply closeTree state10708 [] cert10708
  · simp
  · decide
def state10709 := stateFrom [22, 13, 1, 0] 4297068546 22030848
def cert10709 : SearchTree := .node [(3, .node []), (5, .node [(30, .node [(8, .node [(24, .node [])])])]), (6, .node []), (10, .node []), (14, .hole 0), (16, .node []), (17, .hole 1), (18, .hole 2), (19, .hole 3), (25, .hole 4), (27, .hole 5), (30, .hole 6)]
theorem tree10709 : Closed state10709 := by
  apply closeTree state10709 [state10683, state10694, state10698, state10702, state10705, state10706, state10708] cert10709
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree10683
    · exact tree10694
    · exact tree10698
    · exact tree10702
    · exact tree10705
    · exact tree10706
    · exact tree10708
  · decide
def state10770 := stateFrom [25, 24, 23, 13, 1, 0] 6448748550 59778816
def cert10770 : SearchTree := .node [(31, .node [(9, .node []), (10, .node [(20, .node []), (30, .node [])]), (20, .node [(30, .node [])]), (30, .node [])])]
theorem tree10770 : Closed state10770 := by
  apply closeTree state10770 [] cert10770
  · simp
  · decide
def state10774 := stateFrom [24, 23, 13, 1, 0] 4301264898 26224128
def cert10774 : SearchTree := .node [(25, .hole 0)]
theorem tree10774 : Closed state10774 := by
  apply closeTree state10774 [state10770] cert10774
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree10770
  · decide
def state10783 := stateFrom [23, 13, 1, 0] 4301264898 9446400
def cert10783 : SearchTree := .node [(14, .node []), (18, .node [(24, .node [])]), (24, .hole 0), (25, .node []), (29, .node [])]
theorem tree10783 : Closed state10783 := by
  apply closeTree state10783 [state10774] cert10783
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree10774
  · decide
def state10819 := stateFrom [24, 13, 1, 0] 4305458178 22030848
def cert10819 : SearchTree := .node [(3, .node []), (14, .node []), (25, .node [])]
theorem tree10819 : Closed state10819 := by
  apply closeTree state10819 [] cert10819
  · simp
  · decide
def state10869 := stateFrom [24, 26, 13, 1, 0] 6482303238 93333120
def cert10869 : SearchTree := .node []
theorem tree10869 : Closed state10869 := by
  apply closeTree state10869 [] cert10869
  · simp
  · decide
def state10873 := stateFrom [27, 26, 13, 1, 0] 4331163906 202383552
def cert10873 : SearchTree := .node []
theorem tree10873 : Closed state10873 := by
  apply closeTree state10873 [] cert10873
  · simp
  · decide
def state10877 := stateFrom [26, 13, 1, 0] 4330623234 68165760
def cert10877 : SearchTree := .node [(3, .node []), (5, .node [(14, .node [(24, .node [(3, .node [])])])]), (14, .node []), (17, .node []), (18, .node []), (24, .hole 0), (27, .hole 1)]
theorem tree10877 : Closed state10877 := by
  apply closeTree state10877 [state10869, state10873] cert10877
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree10869
    · exact tree10873
  · decide
def state10915 := stateFrom [27, 13, 1, 0] 4364177538 135815232
def cert10915 : SearchTree := .node [(6, .node []), (15, .node []), (20, .node []), (28, .node [])]
theorem tree10915 : Closed state10915 := by
  apply closeTree state10915 [] cert10915
  · simp
  · decide
def state10945 := stateFrom [28, 13, 1, 0] 4431286338 269787168
def cert10945 : SearchTree := .node [(4, .node []), (16, .node []), (19, .node []), (20, .node []), (25, .node []), (29, .node [])]
theorem tree10945 : Closed state10945 := by
  apply closeTree state10945 [] cert10945
  · simp
  · decide
end E34C.Sorted33
