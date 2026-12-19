import Sorted35Compact24Bundle

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state14644 := stateFrom [16, 9, 1, 0] 17315168514 336134784
def cert14644 : SearchTree := .node [(10, .node []), (12, .node []), (13, .node []), (17, .node [(30, .node [])]), (24, .node []), (29, .hole 0), (30, .node [(31, .node [])]), (31, .hole 1)]
theorem tree14644 : Closed state14644 := by
  apply closeTree state14644 [state14633, state14642] cert14644
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree14633
    · exact tree14642
  · decide
def state14686 := stateFrom [19, 9, 1, 0] 17314480386 101254656
def cert14686 : SearchTree := .node [(11, .node []), (14, .node []), (20, .node []), (26, .node [])]
theorem tree14686 : Closed state14686 := by
  apply closeTree state14686 [] cert14686
  · simp
  · decide
def state14721 := stateFrom [20, 9, 1, 0] 17314676994 84969984
def cert14721 : SearchTree := .node [(4, .node []), (12, .node []), (13, .node []), (21, .node []), (25, .node []), (26, .node []), (32, .node [])]
theorem tree14721 : Closed state14721 := by
  apply closeTree state14721 [] cert14721
  · simp
  · decide
def state14756 := stateFrom [21, 9, 1, 0] 17315168514 77615616
def cert14756 : SearchTree := .node [(10, .node []), (13, .node []), (14, .node []), (17, .node []), (24, .node []), (25, .node []), (29, .node [])]
theorem tree14756 : Closed state14756 := by
  apply closeTree state14756 [] cert14756
  · simp
  · decide
def state14813 := stateFrom [34, 23, 16, 22, 9, 1, 0] 18121507266 8722038276
def cert14813 : SearchTree := .node [(13, .node []), (20, .node [])]
theorem tree14813 : Closed state14813 := by
  apply closeTree state14813 [] cert14813
  · simp
  · decide
def state14814 := stateFrom [23, 16, 22, 9, 1, 0] 18121507266 81375744
def cert14814 : SearchTree := .node [(6, .node [(13, .node []), (20, .node [])]), (27, .node [(13, .node []), (20, .node [])]), (34, .hole 0)]
theorem tree14814 : Closed state14814 := by
  apply closeTree state14814 [state14813] cert14814
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree14813
  · decide
def state14816 := stateFrom [16, 22, 9, 1, 0] 18121507266 72983040
def cert14816 : SearchTree := .node [(23, .hole 0)]
theorem tree14816 : Closed state14816 := by
  apply closeTree state14816 [state14814] cert14816
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree14814
  · decide
def state14858 := stateFrom [27, 30, 23, 22, 9, 1, 0] 17584636290 8133161592
def cert14858 : SearchTree := .node [(6, .node []), (13, .node []), (20, .node [])]
theorem tree14858 : Closed state14858 := by
  apply closeTree state14858 [] cert14858
  · simp
  · decide
def state14876 := stateFrom [34, 30, 23, 22, 9, 1, 0] 17584636290 12478070388
def cert14876 : SearchTree := .node [(6, .node []), (13, .node []), (20, .node [])]
theorem tree14876 : Closed state14876 := by
  apply closeTree state14876 [] cert14876
  · simp
  · decide
def state14877 := stateFrom [30, 23, 22, 9, 1, 0] 17584636290 1690317408
def cert14877 : SearchTree := .node [(7, .node [(6, .node [])]), (20, .node [(6, .node []), (13, .node [])]), (27, .hole 0), (34, .hole 1)]
theorem tree14877 : Closed state14877 := by
  apply closeTree state14877 [state14858, state14876] cert14877
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree14858
    · exact tree14876
  · decide
def state14879 := stateFrom [23, 22, 9, 1, 0] 17316200706 79704576
def cert14879 : SearchTree := .node [(30, .hole 0)]
theorem tree14879 : Closed state14879 := by
  apply closeTree state14879 [state14877] cert14879
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree14877
  · decide
def state14889 := stateFrom [22, 9, 1, 0] 17316200706 71311872
def cert14889 : SearchTree := .node [(7, .node []), (10, .node []), (16, .hole 0), (17, .node []), (23, .hole 1), (26, .node []), (30, .node []), (33, .node [])]
theorem tree14889 : Closed state14889 := by
  apply closeTree state14889 [state14816, state14879] cert14889
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree14816
    · exact tree14879
  · decide
def state14941 := stateFrom [15, 23, 9, 1, 0] 17855160642 78696960
def cert14941 : SearchTree := .node [(16, .node [(6, .node []), (13, .node [(20, .node [])]), (27, .node [(20, .node [])]), (34, .node [])])]
theorem tree14941 : Closed state14941 := by
  apply closeTree state14941 [] cert14941
  · simp
  · decide
def state14968 := stateFrom [23, 9, 1, 0] 17318289666 77615616
def cert14968 : SearchTree := .node [(10, .node [(16, .node [])]), (15, .hole 0), (16, .node [(17, .node [])]), (17, .node []), (24, .node []), (31, .node []), (33, .node [])]
theorem tree14968 : Closed state14968 := by
  apply closeTree state14968 [state14941] cert14968
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree14941
  · decide
def state15007 := stateFrom [27, 17, 16, 24, 9, 1, 0] 17590915458 4414475784
def cert15007 : SearchTree := .node [(19, .node []), (20, .node [(26, .node [])]), (26, .node [])]
theorem tree15007 : Closed state15007 := by
  apply closeTree state15007 [] cert15007
  · simp
  · decide
def state15011 := stateFrom [17, 16, 24, 9, 1, 0] 17590915458 85953024
def cert15011 : SearchTree := .node [(7, .node [(6, .node []), (14, .node []), (30, .node [])]), (27, .hole 0)]
theorem tree15011 : Closed state15011 := by
  apply closeTree state15011 [state15007] cert15011
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree15007
  · decide
def state15014 := stateFrom [16, 24, 9, 1, 0] 17590915458 85559808
def cert15014 : SearchTree := .node [(17, .hole 0)]
theorem tree15014 : Closed state15014 := by
  apply closeTree state15014 [state15011] cert15014
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree15011
  · decide
def state15031 := stateFrom [24, 9, 1, 0] 17322479874 84969984
def cert15031 : SearchTree := .node [(10, .node []), (16, .hole 0), (17, .node []), (21, .node []), (25, .node []), (32, .node [])]
theorem tree15031 : Closed state15031 := by
  apply closeTree state15031 [state15014] cert15031
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree15014
  · decide
def state15067 := stateFrom [25, 9, 1, 0] 17330866434 101254656
def cert15067 : SearchTree := .node [(10, .node []), (17, .node []), (20, .node []), (21, .node []), (26, .node []), (33, .node [])]
theorem tree15067 : Closed state15067 := by
  apply closeTree state15067 [] cert15067
  · simp
  · decide
def state15101 := stateFrom [26, 9, 1, 0] 17347642626 67502592
def cert15101 : SearchTree := .node [(7, .node []), (16, .node []), (19, .node [])]
theorem tree15101 : Closed state15101 := by
  apply closeTree state15101 [] cert15101
  · simp
  · decide
def state15155 := stateFrom [10, 28, 9, 1, 0] 17314480386 369690240
def cert15155 : SearchTree := .node [(11, .node [(33, .node [(15, .node []), (16, .node []), (25, .node [])])])]
theorem tree15155 : Closed state15155 := by
  apply closeTree state15155 [] cert15155
  · simp
  · decide
def state15188 := stateFrom [23, 28, 9, 1, 0] 18389942562 348729984
def cert15188 : SearchTree := .node []
theorem tree15188 : Closed state15188 := by
  apply closeTree state15188 [] cert15188
  · simp
  · decide
def state15191 := stateFrom [24, 28, 9, 1, 0] 19462652178 361306752
def cert15191 : SearchTree := .node []
theorem tree15191 : Closed state15191 := by
  apply closeTree state15191 [] cert15191
  · simp
  · decide
def state15194 := stateFrom [26, 28, 9, 1, 0] 25904414982 369690240
def cert15194 : SearchTree := .node []
theorem tree15194 : Closed state15194 := by
  apply closeTree state15194 [] cert15194
  · simp
  · decide
def state15198 := stateFrom [29, 28, 9, 1, 0] 17315168514 873005760
def cert15198 : SearchTree := .node []
theorem tree15198 : Closed state15198 := by
  apply closeTree state15198 [] cert15198
  · simp
  · decide
def state15200 := stateFrom [30, 28, 9, 1, 0] 25906135302 1946747616
def cert15200 : SearchTree := .node []
theorem tree15200 : Closed state15200 := by
  apply closeTree state15200 [] cert15200
  · simp
  · decide
def state15201 := stateFrom [31, 28, 9, 1, 0] 21613256970 3557360304
def cert15201 : SearchTree := .node []
theorem tree15201 : Closed state15201 := by
  apply closeTree state15201 [] cert15201
  · simp
  · decide
def state15202 := stateFrom [33, 28, 9, 1, 0] 18404608290 13221036684
def cert15202 : SearchTree := .node []
theorem tree15202 : Closed state15202 := by
  apply closeTree state15202 [] cert15202
  · simp
  · decide
end E34C.Sorted35

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state15203 := stateFrom [28, 9, 1, 0] 17314087170 336134784
def cert15203 : SearchTree := .node [(3, .node []), (4, .node []), (7, .node []), (10, .hole 0), (11, .node []), (13, .node []), (15, .node []), (17, .node []), (20, .node []), (23, .hole 1), (24, .hole 2), (26, .hole 3), (29, .hole 4), (30, .hole 5), (31, .hole 6), (33, .hole 7)]
theorem tree15203 : Closed state15203 := by
  apply closeTree state15203 [state15155, state15188, state15191, state15194, state15198, state15200, state15201, state15202] cert15203
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree15155
    · exact tree15188
    · exact tree15191
    · exact tree15194
    · exact tree15198
    · exact tree15200
    · exact tree15201
    · exact tree15202
  · decide
def state15256 := stateFrom [34, 30, 16, 29, 9, 1, 0] 17588838786 12450760308
def cert15256 : SearchTree := .node [(6, .node []), (20, .node [])]
theorem tree15256 : Closed state15256 := by
  apply closeTree state15256 [] cert15256
  · simp
  · decide
def state15257 := stateFrom [30, 16, 29, 9, 1, 0] 17588838786 1679393376
def cert15257 : SearchTree := .node [(13, .node [(6, .node []), (20, .node [])]), (27, .node [(6, .node []), (20, .node [])]), (34, .hole 0)]
theorem tree15257 : Closed state15257 := by
  apply closeTree state15257 [state15256] cert15257
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree15256
  · decide
def state15259 := stateFrom [16, 29, 9, 1, 0] 17586725250 605651520
def cert15259 : SearchTree := .node [(30, .hole 0)]
theorem tree15259 : Closed state15259 := by
  apply closeTree state15259 [state15257] cert15259
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree15257
  · decide
def state15281 := stateFrom [29, 9, 1, 0] 17582522754 605061696
def cert15281 : SearchTree := .node [(10, .node []), (11, .node []), (16, .hole 0), (17, .node []), (19, .node []), (21, .node []), (30, .node [])]
theorem tree15281 : Closed state15281 := by
  apply closeTree state15281 [state15259] cert15281
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree15259
  · decide
def state15312 := stateFrom [30, 9, 1, 0] 17850958146 1142964768
def cert15312 : SearchTree := .node [(3, .node []), (10, .node []), (17, .node []), (24, .node []), (31, .node [])]
theorem tree15312 : Closed state15312 := by
  apply closeTree state15312 [] cert15312
  · simp
  · decide
def state15367 := stateFrom [31, 9, 1, 0] 18387829026 2218795536
def cert15367 : SearchTree := .node [(4, .node []), (10, .node []), (14, .node []), (17, .node []), (23, .node []), (26, .node []), (32, .node [])]
theorem tree15367 : Closed state15367 := by
  apply closeTree state15367 [] cert15367
  · simp
  · decide
def state15411 := stateFrom [17, 32, 9, 1, 0] 19462652178 4371452424
def cert15411 : SearchTree := .node [(24, .node [(27, .node [(19, .node [])])])]
theorem tree15411 : Closed state15411 := by
  apply closeTree state15411 [] cert15411
  · simp
  · decide
def state15421 := stateFrom [32, 9, 1, 0] 19461570834 4370469384
def cert15421 : SearchTree := .node [(3, .node []), (7, .node []), (10, .node []), (13, .node []), (14, .node []), (17, .hole 0), (24, .node []), (25, .node []), (33, .node [])]
theorem tree15421 : Closed state15421 := by
  apply closeTree state15421 [state15411] cert15421
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree15411
  · decide
def state15468 := stateFrom [25, 33, 9, 1, 0] 21609644298 8707378692
def cert15468 : SearchTree := .node []
theorem tree15468 : Closed state15468 := by
  apply closeTree state15468 [] cert15468
  · simp
  · decide
def state15470 := stateFrom [26, 33, 9, 1, 0] 21877883274 8707378692
def cert15470 : SearchTree := .node []
theorem tree15470 : Closed state15470 := by
  apply closeTree state15470 [] cert15470
  · simp
  · decide
def state15472 := stateFrom [30, 33, 9, 1, 0] 21611168010 10284436068
def cert15472 : SearchTree := .node []
theorem tree15472 : Closed state15472 := by
  apply closeTree state15472 [] cert15472
  · simp
  · decide
def state15473 := stateFrom [33, 9, 1, 0] 21609054474 8673823236
def cert15473 : SearchTree := .node [(6, .node [(25, .node [(16, .node [(13, .node [])]), (27, .node [(11, .node [])])])]), (10, .node []), (21, .node []), (25, .hole 0), (26, .hole 1), (30, .hole 2)]
theorem tree15473 : Closed state15473 := by
  apply closeTree state15473 [state15468, state15470, state15472] cert15473
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree15468
    · exact tree15470
    · exact tree15472
  · decide
def state15474 := stateFrom [9, 1, 0] 17314087170 67109376
def cert15474 : SearchTree := .node [(11, .node [(3, .node []), (12, .node []), (17, .node []), (19, .node []), (21, .node []), (29, .node [])]), (12, .hole 0), (13, .hole 1), (14, .hole 2), (15, .hole 3), (16, .hole 4), (19, .hole 5), (20, .hole 6), (21, .hole 7), (22, .hole 8), (23, .hole 9), (24, .hole 10), (25, .hole 11), (26, .hole 12), (28, .hole 13), (29, .hole 14), (30, .hole 15), (31, .hole 16), (32, .hole 17), (33, .hole 18)]
theorem tree15474 : Closed state15474 := by
  apply closeTree state15474 [state14395, state14429, state14472, state14560, state14644, state14686, state14721, state14756, state14889, state14968, state15031, state15067, state15101, state15203, state15281, state15312, state15367, state15421, state15473] cert15474
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree14395
    · exact tree14429
    · exact tree14472
    · exact tree14560
    · exact tree14644
    · exact tree14686
    · exact tree14721
    · exact tree14756
    · exact tree14889
    · exact tree14968
    · exact tree15031
    · exact tree15067
    · exact tree15101
    · exact tree15203
    · exact tree15281
    · exact tree15312
    · exact tree15367
    · exact tree15421
    · exact tree15473
  · decide
def state15567 := stateFrom [13, 10, 1, 0] 17255371266 4332725256
def cert15567 : SearchTree := .node [(4, .node []), (11, .node []), (14, .node []), (22, .node []), (25, .node [])]
theorem tree15567 : Closed state15567 := by
  apply closeTree state15567 [] cert15567
  · simp
  · decide
def state15610 := stateFrom [33, 14, 10, 1, 0] 17260163586 15068054556
def cert15610 : SearchTree := .node []
theorem tree15610 : Closed state15610 := by
  apply closeTree state15610 [] cert15610
  · simp
  · decide
def state15611 := stateFrom [14, 10, 1, 0] 17251181058 2183152656
def cert15611 : SearchTree := .node [(11, .node []), (12, .node []), (15, .node [(32, .node [(22, .node [(4, .node [])])])]), (19, .node []), (32, .node []), (33, .hole 0)]
theorem tree15611 : Closed state15611 := by
  apply closeTree state15611 [state15610] cert15611
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree15610
  · decide
def state15660 := stateFrom [32, 15, 10, 1, 0] 17253687810 7550829624
def cert15660 : SearchTree := .node []
theorem tree15660 : Closed state15660 := by
  apply closeTree state15660 [] cert15660
  · simp
  · decide
def state15662 := stateFrom [15, 10, 1, 0] 17249092098 1108378656
def cert15662 : SearchTree := .node [(6, .node []), (11, .node []), (16, .node []), (19, .node []), (24, .node []), (28, .node []), (29, .node []), (31, .node []), (32, .hole 0)]
theorem tree15662 : Closed state15662 := by
  apply closeTree state15662 [state15660] cert15662
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree15660
  · decide
def state15740 := stateFrom [26, 31, 30, 16, 10, 1, 0] 17250173442 3792241776
def cert15740 : SearchTree := .node [(6, .node [(12, .node [])]), (12, .node [])]
theorem tree15740 : Closed state15740 := by
  apply closeTree state15740 [] cert15740
  · simp
  · decide
def state15749 := stateFrom [34, 31, 30, 16, 10, 1, 0] 17250173442 16694316156
def cert15749 : SearchTree := .node [(8, .node []), (13, .node []), (33, .node [])]
theorem tree15749 : Closed state15749 := by
  apply closeTree state15749 [] cert15749
  · simp
  · decide
def state15750 := stateFrom [31, 30, 16, 10, 1, 0] 17250173442 3792241776
def cert15750 : SearchTree := .node [(14, .node [(13, .node []), (23, .node [(28, .node [(8, .node [])])]), (28, .node [])]), (20, .node [(6, .node [])]), (26, .hole 0), (34, .hole 1)]
theorem tree15750 : Closed state15750 := by
  apply closeTree state15750 [state15740, state15749] cert15750
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree15740
    · exact tree15749
  · decide
def state15751 := stateFrom [30, 16, 10, 1, 0] 17250173442 1644758112
def cert15751 : SearchTree := .node [(31, .hole 0)]
theorem tree15751 : Closed state15751 := by
  apply closeTree state15751 [state15750] cert15751
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree15750
  · decide
def state15754 := stateFrom [16, 10, 1, 0] 17248059906 571016256
def cert15754 : SearchTree := .node [(7, .node []), (11, .node []), (17, .node []), (19, .node []), (25, .node []), (30, .hole 0), (31, .node [])]
theorem tree15754 : Closed state15754 := by
  apply closeTree state15754 [state15751] cert15754
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree15751
  · decide
end E34C.Sorted35
