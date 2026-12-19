import Sorted16x2Compact8Bundle

namespace E34C.Sorted16x2
set_option maxRecDepth 10000
def state6196 := stateFrom [16, 5, 2, 0] 3221504012 539041824
def cert6196 : SearchTree := .node [(17, .node []), (19, .node [])]
theorem tree6196 : Closed state6196 := by
  apply closeTree state6196 [] cert6196
  · simp
  · decide
def state6222 := stateFrom [17, 5, 2, 0] 3221782540 538054688
def cert6222 : SearchTree := .node [(16, .node []), (18, .node []), (22, .node [])]
theorem tree6222 : Closed state6222 := by
  apply closeTree state6222 [] cert6222
  · simp
  · decide
def state6266 := stateFrom [30, 21, 20, 18, 5, 2, 0] 3221422094 956103856
def cert6266 : SearchTree := .node [(14, .node [(28, .node []), (29, .node [])]), (15, .node [(28, .node []), (29, .node [])]), (28, .node []), (29, .node [])]
theorem tree6266 : Closed state6266 := by
  apply closeTree state6266 [] cert6266
  · simp
  · decide
def state6286 := stateFrom [31, 21, 20, 18, 5, 2, 0] 3221422094 620559456
def cert6286 : SearchTree := .node [(14, .node [(28, .node []), (29, .node [])]), (15, .node [(28, .node []), (29, .node [])]), (28, .node []), (29, .node [])]
theorem tree6286 : Closed state6286 := by
  apply closeTree state6286 [] cert6286
  · simp
  · decide
def state6287 := stateFrom [21, 20, 18, 5, 2, 0] 3221422094 540864544
def cert6287 : SearchTree := .node [(30, .hole 0), (31, .hole 1)]
theorem tree6287 : Closed state6287 := by
  apply closeTree state6287 [state6266, state6286] cert6287
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree6266
    · exact tree6286
  · decide
def state6291 := stateFrom [20, 18, 5, 2, 0] 3221422092 538759200
def cert6291 : SearchTree := .node [(21, .hole 0)]
theorem tree6291 : Closed state6291 := by
  apply closeTree state6291 [state6287] cert6291
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6287
  · decide
def state6300 := stateFrom [18, 5, 2, 0] 3221291020 537706528
def cert6300 : SearchTree := .node [(6, .node []), (7, .node []), (17, .node []), (20, .hole 0), (21, .node [])]
theorem tree6300 : Closed state6300 := by
  apply closeTree state6300 [state6291] cert6300
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6291
  · decide
def state6352 := stateFrom [30, 21, 20, 19, 5, 2, 0] 3221422094 956103856
def cert6352 : SearchTree := .node [(14, .node [(28, .node []), (29, .node [])]), (15, .node [(28, .node []), (29, .node [])]), (28, .node []), (29, .node [])]
theorem tree6352 : Closed state6352 := by
  apply closeTree state6352 [] cert6352
  · simp
  · decide
def state6371 := stateFrom [31, 21, 20, 19, 5, 2, 0] 3221422094 620559456
def cert6371 : SearchTree := .node [(14, .node [(28, .node []), (29, .node [])]), (15, .node [(28, .node []), (29, .node [])]), (28, .node []), (29, .node [])]
theorem tree6371 : Closed state6371 := by
  apply closeTree state6371 [] cert6371
  · simp
  · decide
def state6372 := stateFrom [21, 20, 19, 5, 2, 0] 3221422094 540864544
def cert6372 : SearchTree := .node [(30, .hole 0), (31, .hole 1)]
theorem tree6372 : Closed state6372 := by
  apply closeTree state6372 [state6352, state6371] cert6372
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree6352
    · exact tree6371
  · decide
def state6376 := stateFrom [20, 19, 5, 2, 0] 3221356556 538759200
def cert6376 : SearchTree := .node [(21, .hole 0)]
theorem tree6376 : Closed state6376 := by
  apply closeTree state6376 [state6372] cert6376
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6372
  · decide
def state6389 := stateFrom [19, 5, 2, 0] 3221356556 537706528
def cert6389 : SearchTree := .node [(6, .node []), (7, .node []), (16, .node []), (20, .hole 0), (21, .node [])]
theorem tree6389 : Closed state6389 := by
  apply closeTree state6389 [state6376] cert6389
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6376
  · decide
def state6444 := stateFrom [30, 21, 19, 20, 5, 2, 0] 3221569550 955956400
def cert6444 : SearchTree := .node [(12, .node []), (28, .node []), (29, .node [])]
theorem tree6444 : Closed state6444 := by
  apply closeTree state6444 [] cert6444
  · simp
  · decide
def state6453 := stateFrom [31, 21, 19, 20, 5, 2, 0] 3221569550 620412000
def cert6453 : SearchTree := .node [(13, .node []), (15, .node [(28, .node [])]), (28, .node []), (29, .node [])]
theorem tree6453 : Closed state6453 := by
  apply closeTree state6453 [] cert6453
  · simp
  · decide
def state6454 := stateFrom [21, 19, 20, 5, 2, 0] 3221569550 540717088
def cert6454 : SearchTree := .node [(14, .node [(12, .node []), (13, .node []), (15, .node [(28, .node [])]), (28, .node [])]), (30, .hole 0), (31, .hole 1)]
theorem tree6454 : Closed state6454 := by
  apply closeTree state6454 [state6444, state6453] cert6454
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree6444
    · exact tree6453
  · decide
def state6459 := stateFrom [19, 20, 5, 2, 0] 3221504012 538611744
def cert6459 : SearchTree := .node [(21, .hole 0)]
theorem tree6459 : Closed state6459 := by
  apply closeTree state6459 [state6454] cert6459
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6454
  · decide
def state6484 := stateFrom [23, 21, 20, 5, 2, 0] 3221569550 549107744
def cert6484 : SearchTree := .node [(14, .node [(15, .node []), (17, .node [])]), (30, .node [(28, .node [])]), (31, .node [(15, .node []), (17, .node [])])]
theorem tree6484 : Closed state6484 := by
  apply closeTree state6484 [] cert6484
  · simp
  · decide
def state6487 := stateFrom [21, 20, 5, 2, 0] 3221569550 540717088
def cert6487 : SearchTree := .node [(23, .hole 0)]
theorem tree6487 : Closed state6487 := by
  apply closeTree state6487 [state6484] cert6487
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6484
  · decide
def state6502 := stateFrom [20, 5, 2, 0] 3221504012 538054688
def cert6502 : SearchTree := .node [(6, .node [(7, .node []), (22, .node [])]), (7, .node [(23, .node [])]), (19, .hole 0), (21, .hole 1), (22, .node [(23, .node [])]), (23, .node [])]
theorem tree6502 : Closed state6502 := by
  apply closeTree state6502 [state6459, state6487] cert6502
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree6459
    · exact tree6487
  · decide
def state6568 := stateFrom [30, 20, 18, 21, 5, 2, 0] 3221913614 955612336
def cert6568 : SearchTree := .node [(13, .node []), (28, .node []), (29, .node [])]
theorem tree6568 : Closed state6568 := by
  apply closeTree state6568 [] cert6568
  · simp
  · decide
def state6579 := stateFrom [31, 20, 18, 21, 5, 2, 0] 3221913614 620067936
def cert6579 : SearchTree := .node [(12, .node []), (14, .node [(28, .node [])]), (28, .node []), (29, .node [])]
theorem tree6579 : Closed state6579 := by
  apply closeTree state6579 [] cert6579
  · simp
  · decide
def state6580 := stateFrom [20, 18, 21, 5, 2, 0] 3221913614 540373024
def cert6580 : SearchTree := .node [(15, .node [(12, .node []), (13, .node []), (14, .node [(28, .node [])]), (28, .node [])]), (30, .hole 0), (31, .hole 1)]
theorem tree6580 : Closed state6580 := by
  apply closeTree state6580 [state6568, state6579] cert6580
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree6568
    · exact tree6579
  · decide
def state6585 := stateFrom [18, 21, 5, 2, 0] 3221782540 539320352
def cert6585 : SearchTree := .node [(20, .hole 0)]
theorem tree6585 : Closed state6585 := by
  apply closeTree state6585 [state6580] cert6585
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6580
  · decide
def state6612 := stateFrom [22, 20, 21, 5, 2, 0] 3221913614 544568352
def cert6612 : SearchTree := .node [(15, .node [(14, .node []), (16, .node [])]), (30, .node [(28, .node [])]), (31, .node [(14, .node []), (16, .node [])])]
theorem tree6612 : Closed state6612 := by
  apply closeTree state6612 [] cert6612
  · simp
  · decide
def state6615 := stateFrom [20, 21, 5, 2, 0] 3221913614 540373024
def cert6615 : SearchTree := .node [(22, .hole 0)]
theorem tree6615 : Closed state6615 := by
  apply closeTree state6615 [state6612] cert6615
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6612
  · decide
def state6635 := stateFrom [28, 21, 5, 2, 0] 3255337484 874586224
def cert6635 : SearchTree := .node []
theorem tree6635 : Closed state6635 := by
  apply closeTree state6635 [] cert6635
  · simp
  · decide
end E34C.Sorted16x2

namespace E34C.Sorted16x2
set_option maxRecDepth 10000
def state6637 := stateFrom [21, 5, 2, 0] 3221782540 539041824
def cert6637 : SearchTree := .node [(6, .node [(7, .node []), (23, .node [])]), (7, .node [(22, .node [])]), (18, .hole 0), (20, .hole 1), (22, .node [(23, .node [])]), (23, .node []), (28, .hole 2)]
theorem tree6637 : Closed state6637 := by
  apply closeTree state6637 [state6585, state6615, state6635] cert6637
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree6585
    · exact tree6615
    · exact tree6635
  · decide
def state6668 := stateFrom [22, 5, 2, 0] 3222278156 541623328
def cert6668 : SearchTree := .node [(6, .node []), (7, .node []), (10, .node []), (21, .node []), (25, .node [])]
theorem tree6668 : Closed state6668 := by
  apply closeTree state6668 [] cert6668
  · simp
  · decide
def state6699 := stateFrom [23, 5, 2, 0] 3223330828 545540128
def cert6699 : SearchTree := .node [(6, .node []), (7, .node []), (20, .node []), (24, .node [])]
theorem tree6699 : Closed state6699 := by
  apply closeTree state6699 [] cert6699
  · simp
  · decide
def state6727 := stateFrom [24, 5, 2, 0] 3225420812 555753760
def cert6727 : SearchTree := .node [(14, .node [(15, .node [])]), (15, .node []), (25, .node []), (27, .node [])]
theorem tree6727 : Closed state6727 := by
  apply closeTree state6727 [] cert6727
  · simp
  · decide
def state6759 := stateFrom [25, 5, 2, 0] 3229616140 571478560
def cert6759 : SearchTree := .node [(14, .node [(15, .node [])]), (15, .node []), (24, .node []), (26, .node [])]
theorem tree6759 : Closed state6759 := by
  apply closeTree state6759 [] cert6759
  · simp
  · decide
def state6781 := stateFrom [26, 5, 2, 0] 3238002956 612370528
def cert6781 : SearchTree := .node [(7, .node []), (29, .node [])]
theorem tree6781 : Closed state6781 := by
  apply closeTree state6781 [] cert6781
  · simp
  · decide
def state6797 := stateFrom [27, 5, 2, 0] 3254780428 675284128
def cert6797 : SearchTree := .node [(28, .node [])]
theorem tree6797 : Closed state6797 := by
  apply closeTree state6797 [] cert6797
  · simp
  · decide
def state6819 := stateFrom [28, 5, 2, 0] 3288334412 838861360
def cert6819 : SearchTree := .node [(7, .node []), (29, .node [])]
theorem tree6819 : Closed state6819 := by
  apply closeTree state6819 [] cert6819
  · simp
  · decide
def state6848 := stateFrom [29, 5, 2, 0] 3355443340 553648416
def cert6848 : SearchTree := .node [(6, .node []), (17, .node []), (28, .node [])]
theorem tree6848 : Closed state6848 := by
  apply closeTree state6848 [] cert6848
  · simp
  · decide
def state6849 := stateFrom [5, 2, 0] 3221225484 536870944
def cert6849 : SearchTree := .node [(8, .hole 0), (9, .node [(6, .node []), (10, .node [(11, .node [])]), (11, .node [])]), (10, .hole 1), (11, .hole 2), (12, .hole 3), (13, .hole 4), (14, .node [(15, .node []), (17, .node [])]), (15, .hole 5), (16, .hole 6), (17, .hole 7), (18, .hole 8), (19, .hole 9), (20, .hole 10), (21, .hole 11), (22, .hole 12), (23, .hole 13), (24, .hole 14), (25, .hole 15), (26, .hole 16), (27, .hole 17), (28, .hole 18), (29, .hole 19)]
theorem tree6849 : Closed state6849 := by
  apply closeTree state6849 [state5970, state6039, state6070, state6095, state6134, state6174, state6196, state6222, state6300, state6389, state6502, state6637, state6668, state6699, state6727, state6759, state6781, state6797, state6819, state6848] cert6849
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree5970
    · exact tree6039
    · exact tree6070
    · exact tree6095
    · exact tree6134
    · exact tree6174
    · exact tree6196
    · exact tree6222
    · exact tree6300
    · exact tree6389
    · exact tree6502
    · exact tree6637
    · exact tree6668
    · exact tree6699
    · exact tree6727
    · exact tree6759
    · exact tree6781
    · exact tree6797
    · exact tree6819
    · exact tree6848
  · decide
def state6904 := stateFrom [3, 7, 6, 2, 0] 1879048244 2348810442
def cert6904 : SearchTree := .node [(10, .node [(28, .node [(21, .node [])]), (29, .node [])]), (11, .node [(28, .node []), (29, .node [(21, .node [])])])]
theorem tree6904 : Closed state6904 := by
  apply closeTree state6904 [] cert6904
  · simp
  · decide
def state6931 := stateFrom [10, 8, 7, 6, 2, 0] 4026531900 222299586
def cert6931 : SearchTree := .node [(28, .node [(26, .node [(27, .node [])]), (27, .node [])]), (29, .node [(26, .node [(27, .node [])]), (27, .node [])])]
theorem tree6931 : Closed state6931 := by
  apply closeTree state6931 [] cert6931
  · simp
  · decide
def state6955 := stateFrom [11, 8, 7, 6, 2, 0] 4026531900 260049858
def cert6955 : SearchTree := .node [(28, .node [(26, .node [(27, .node [])]), (27, .node [])]), (29, .node [(26, .node [(27, .node [])]), (27, .node [])])]
theorem tree6955 : Closed state6955 := by
  apply closeTree state6955 [] cert6955
  · simp
  · decide
def state6965 := stateFrom [8, 7, 6, 2, 0] 4026531900 218104258
def cert6965 : SearchTree := .node [(10, .hole 0), (11, .hole 1)]
theorem tree6965 : Closed state6965 := by
  apply closeTree state6965 [state6931, state6955] cert6965
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree6931
    · exact tree6955
  · decide
def state6991 := stateFrom [10, 9, 7, 6, 2, 0] 4026531900 255854530
def cert6991 : SearchTree := .node [(28, .node [(26, .node [(27, .node [])]), (27, .node [])]), (29, .node [(26, .node [(27, .node [])]), (27, .node [])])]
theorem tree6991 : Closed state6991 := by
  apply closeTree state6991 [] cert6991
  · simp
  · decide
def state7020 := stateFrom [11, 9, 7, 6, 2, 0] 4026531900 243272386
def cert7020 : SearchTree := .node [(28, .node [(26, .node [(27, .node [])]), (27, .node [])]), (29, .node [(26, .node [(27, .node [])]), (27, .node [])])]
theorem tree7020 : Closed state7020 := by
  apply closeTree state7020 [] cert7020
  · simp
  · decide
def state7030 := stateFrom [9, 7, 6, 2, 0] 4026531900 234881730
def cert7030 : SearchTree := .node [(10, .hole 0), (11, .hole 1)]
theorem tree7030 : Closed state7030 := by
  apply closeTree state7030 [state6991, state7020] cert7030
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree6991
    · exact tree7020
  · decide
def state7057 := stateFrom [7, 6, 2, 0] 1879048244 201326786
def cert7057 : SearchTree := .node [(3, .hole 0), (8, .hole 1), (9, .hole 2), (10, .node []), (11, .node [])]
theorem tree7057 : Closed state7057 := by
  apply closeTree state7057 [state6904, state6965, state7030] cert7057
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree6904
    · exact tree6965
    · exact tree7030
  · decide
def state7159 := stateFrom [13, 11, 6, 2, 0] 1509950100 614475872
def cert7159 : SearchTree := .node [(15, .node [(25, .node [(23, .node [])])])]
theorem tree7159 : Closed state7159 := by
  apply closeTree state7159 [] cert7159
  · simp
  · decide
def state7174 := stateFrom [11, 6, 2, 0] 1375732244 612370528
def cert7174 : SearchTree := .node [(7, .node [(8, .node [])]), (8, .node [(10, .node [])]), (10, .node []), (13, .hole 0), (15, .node []), (18, .node [])]
theorem tree7174 : Closed state7174 := by
  apply closeTree state7174 [state7159] cert7174
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree7159
  · decide
def state7202 := stateFrom [12, 6, 2, 0] 1346372628 68161600
def cert7202 : SearchTree := .node [(8, .node []), (14, .node [(16, .node [])]), (16, .node [])]
theorem tree7202 : Closed state7202 := by
  apply closeTree state7202 [] cert7202
  · simp
  · decide
def state7250 := stateFrom [22, 13, 6, 2, 0] 1350633492 208680128
def cert7250 : SearchTree := .node []
theorem tree7250 : Closed state7250 := by
  apply closeTree state7250 [] cert7250
  · simp
  · decide
def state7253 := stateFrom [29, 13, 6, 2, 0] 1350633492 740303072
def cert7253 : SearchTree := .node []
theorem tree7253 : Closed state7253 := by
  apply closeTree state7253 [] cert7253
  · simp
  · decide
end E34C.Sorted16x2
