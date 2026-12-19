import Sorted34Compact74Bundle

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state45927 := stateFrom [31, 1, 17, 0] 1523712 11811160090
def cert45927 : SearchTree := .node [(11, .hole 0), (13, .node []), (15, .node []), (19, .node []), (21, .node []), (22, .node []), (29, .node [])]
theorem tree45927 : Closed state45927 := by
  apply closeTree state45927 [state45905] cert45927
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree45905
  · decide
def state45964 := stateFrom [32, 1, 17, 0] 1015808 15032385550
def cert45964 : SearchTree := .node [(10, .node []), (13, .node []), (14, .node []), (20, .node [])]
theorem tree45964 : Closed state45964 := by
  apply closeTree state45964 [] cert45964
  · simp
  · decide
def state46068 := stateFrom [22, 23, 11, 33, 1, 17, 0] 21435392 13700704358
def cert46068 : SearchTree := .node [(4, .node [(32, .node [])]), (32, .node [])]
theorem tree46068 : Closed state46068 := by
  apply closeTree state46068 [] cert46068
  · simp
  · decide
def state46082 := stateFrom [23, 11, 33, 1, 17, 0] 21435392 13161728070
def cert46082 : SearchTree := .node [(10, .node [(32, .node [])]), (12, .node [(2, .node [(30, .node [])]), (30, .node [])]), (22, .hole 0), (24, .node [(2, .node [])])]
theorem tree46082 : Closed state46082 := by
  apply closeTree state46082 [state46068] cert46082
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree46068
  · decide
def state46085 := stateFrom [11, 33, 1, 17, 0] 21435392 13161728070
def cert46085 : SearchTree := .node [(23, .hole 0)]
theorem tree46085 : Closed state46085 := by
  apply closeTree state46085 [state46082] cert46085
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree46082
  · decide
def state46106 := stateFrom [14, 33, 1, 17, 0] 3121152 15033450510
def cert46106 : SearchTree := .node []
theorem tree46106 : Closed state46106 := by
  apply closeTree state46106 [] cert46106
  · simp
  · decide
def state46134 := stateFrom [14, 19, 15, 33, 1, 17, 0] 1075265552 15571918894
def cert46134 : SearchTree := .node [(10, .node []), (28, .node [])]
theorem tree46134 : Closed state46134 := by
  apply closeTree state46134 [] cert46134
  · simp
  · decide
def state46146 := stateFrom [20, 19, 15, 33, 1, 17, 0] 1075265552 15571918894
def cert46146 : SearchTree := .node [(6, .node []), (24, .node [])]
theorem tree46146 : Closed state46146 := by
  apply closeTree state46146 [] cert46146
  · simp
  · decide
def state46165 := stateFrom [30, 19, 15, 33, 1, 17, 0] 1075265552 15580309550
def cert46165 : SearchTree := .node [(10, .node [(12, .node [(28, .node [])])]), (12, .node []), (26, .node [])]
theorem tree46165 : Closed state46165 := by
  apply closeTree state46165 [] cert46165
  · simp
  · decide
def state46166 := stateFrom [19, 15, 33, 1, 17, 0] 1075265552 12885458950
def cert46166 : SearchTree := .node [(4, .node [(8, .node []), (22, .node [(24, .node [(6, .node [])])]), (24, .node [])]), (14, .hole 0), (20, .hole 1), (30, .hole 2)]
theorem tree46166 : Closed state46166 := by
  apply closeTree state46166 [state46134, state46146, state46165] cert46166
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree46134
    · exact tree46146
    · exact tree46165
  · decide
def state46174 := stateFrom [15, 33, 1, 17, 0] 1523712 12885458950
def cert46174 : SearchTree := .node [(19, .hole 0)]
theorem tree46174 : Closed state46174 := by
  apply closeTree state46174 [state46166] cert46174
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree46166
  · decide
def state46182 := stateFrom [19, 33, 1, 17, 0] 1523712 12885458950
def cert46182 : SearchTree := .node []
theorem tree46182 : Closed state46182 := by
  apply closeTree state46182 [] cert46182
  · simp
  · decide
def state46186 := stateFrom [20, 33, 1, 17, 0] 3121152 15033450510
def cert46186 : SearchTree := .node []
theorem tree46186 : Closed state46186 := by
  apply closeTree state46186 [] cert46186
  · simp
  · decide
def state46191 := stateFrom [21, 33, 1, 17, 0] 5722112 13960749078
def cert46191 : SearchTree := .node []
theorem tree46191 : Closed state46191 := by
  apply closeTree state46191 [] cert46191
  · simp
  · decide
def state46193 := stateFrom [22, 33, 1, 17, 0] 10954752 13425971238
def cert46193 : SearchTree := .node []
theorem tree46193 : Closed state46193 := by
  apply closeTree state46193 [] cert46193
  · simp
  · decide
def state46196 := stateFrom [23, 33, 1, 17, 0] 21435392 13161728070
def cert46196 : SearchTree := .node []
theorem tree46196 : Closed state46196 := by
  apply closeTree state46196 [] cert46196
  · simp
  · decide
def state46199 := stateFrom [24, 33, 1, 17, 0] 42404352 13035897990
def cert46199 : SearchTree := .node []
theorem tree46199 : Closed state46199 := by
  apply closeTree state46199 [] cert46199
  · simp
  · decide
def state46201 := stateFrom [27, 33, 1, 17, 0] 336003392 13035897990
def cert46201 : SearchTree := .node []
theorem tree46201 : Closed state46201 := by
  apply closeTree state46201 [] cert46201
  · simp
  · decide
def state46202 := stateFrom [28, 33, 1, 17, 0] 671547552 13161728070
def cert46202 : SearchTree := .node []
theorem tree46202 : Closed state46202 := by
  apply closeTree state46202 [] cert46202
  · simp
  · decide
def state46203 := stateFrom [29, 33, 1, 17, 0] 1342636112 13425971238
def cert46203 : SearchTree := .node []
theorem tree46203 : Closed state46203 := by
  apply closeTree state46203 [] cert46203
  · simp
  · decide
def state46204 := stateFrom [30, 33, 1, 17, 0] 2684813352 13960749078
def cert46204 : SearchTree := .node []
theorem tree46204 : Closed state46204 := by
  apply closeTree state46204 [] cert46204
  · simp
  · decide
def state46205 := stateFrom [33, 1, 17, 0] 458752 12884901894
def cert46205 : SearchTree := .node [(4, .node []), (5, .node []), (6, .node [(28, .node [])]), (7, .node []), (10, .node []), (11, .hole 0), (12, .node []), (13, .node []), (14, .hole 1), (15, .hole 2), (19, .hole 3), (20, .hole 4), (21, .hole 5), (22, .hole 6), (23, .hole 7), (24, .hole 8), (27, .hole 9), (28, .hole 10), (29, .hole 11), (30, .hole 12)]
theorem tree46205 : Closed state46205 := by
  apply closeTree state46205 [state46085, state46106, state46174, state46182, state46186, state46191, state46193, state46196, state46199, state46201, state46202, state46203, state46204] cert46205
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree46085
    · exact tree46106
    · exact tree46174
    · exact tree46182
    · exact tree46186
    · exact tree46191
    · exact tree46193
    · exact tree46196
    · exact tree46199
    · exact tree46201
    · exact tree46202
    · exact tree46203
    · exact tree46204
  · decide
def state46206 := stateFrom [1, 17, 0] 458752 8589934594
def cert46206 : SearchTree := .node [(2, .hole 0), (3, .hole 1), (4, .node [(11, .node []), (14, .node []), (20, .node [(22, .node [])]), (22, .node []), (25, .node []), (28, .node [])]), (5, .hole 2), (6, .hole 3), (7, .hole 4), (8, .hole 5), (10, .hole 6), (11, .hole 7), (12, .hole 8), (13, .hole 9), (14, .hole 10), (15, .hole 11), (20, .hole 12), (21, .hole 13), (22, .hole 14), (23, .hole 15), (24, .hole 16), (25, .hole 17), (27, .hole 18), (28, .hole 19), (29, .hole 20), (30, .hole 21), (31, .hole 22), (32, .hole 23), (33, .hole 24)]
theorem tree46206 : Closed state46206 := by
  apply closeTree state46206 [state44817, state44862, state44948, state44975, state45025, state45067, state45097, state45171, state45204, state45287, state45330, state45369, state45397, state45490, state45534, state45577, state45618, state45661, state45694, state45763, state45793, state45857, state45927, state45964, state46205] cert46206
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree44817
    · exact tree44862
    · exact tree44948
    · exact tree44975
    · exact tree45025
    · exact tree45067
    · exact tree45097
    · exact tree45171
    · exact tree45204
    · exact tree45287
    · exact tree45330
    · exact tree45369
    · exact tree45397
    · exact tree45490
    · exact tree45534
    · exact tree45577
    · exact tree45618
    · exact tree45661
    · exact tree45694
    · exact tree45763
    · exact tree45793
    · exact tree45857
    · exact tree45927
    · exact tree45964
    · exact tree46205
  · decide
def state46304 := stateFrom [27, 4, 2, 17, 0] 44739072 5519705236
def cert46304 : SearchTree := .node []
theorem tree46304 : Closed state46304 := by
  apply closeTree state46304 [] cert46304
  · simp
  · decide
def state46307 := stateFrom [28, 4, 2, 17, 0] 86680832 5645535316
def cert46307 : SearchTree := .node []
theorem tree46307 : Closed state46307 := by
  apply closeTree state46307 [] cert46307
  · simp
  · decide
def state46311 := stateFrom [4, 2, 17, 0] 2793472 5368709140
def cert46311 : SearchTree := .node [(3, .node [(20, .node [])]), (10, .node []), (11, .node []), (20, .node []), (23, .node []), (25, .node []), (26, .node []), (27, .hole 0), (28, .hole 1)]
theorem tree46311 : Closed state46311 := by
  apply closeTree state46311 [state46304, state46307] cert46311
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree46304
    · exact tree46307
  · decide
def state46346 := stateFrom [25, 5, 2, 17, 0] 14342144 7079985964
def cert46346 : SearchTree := .node []
theorem tree46346 : Closed state46346 := by
  apply closeTree state46346 [] cert46346
  · simp
  · decide
def state46348 := stateFrom [27, 5, 2, 17, 0] 38441472 7130317996
def cert46348 : SearchTree := .node []
theorem tree46348 : Closed state46348 := by
  apply closeTree state46348 [] cert46348
  · simp
  · decide
def state46350 := stateFrom [5, 2, 17, 0] 4886528 6979321900
def cert46350 : SearchTree := .node [(14, .node []), (20, .node [(21, .node [(15, .node [(30, .node []), (31, .node [])])])]), (21, .node []), (24, .node []), (25, .hole 0), (27, .hole 1)]
theorem tree46350 : Closed state46350 := by
  apply closeTree state46350 [state46346, state46348] cert46350
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree46346
    · exact tree46348
  · decide
def state46381 := stateFrom [6, 2, 17, 0] 9078784 5637144660
def cert46381 : SearchTree := .node [(13, .node []), (21, .node []), (25, .node []), (29, .node [])]
theorem tree46381 : Closed state46381 := by
  apply closeTree state46381 [] cert46381
  · simp
  · decide
def state46411 := stateFrom [7, 2, 17, 0] 17466368 4966056100
def cert46411 : SearchTree := .node [(13, .node []), (21, .node []), (22, .node []), (26, .node [])]
theorem tree46411 : Closed state46411 := by
  apply closeTree state46411 [] cert46411
  · simp
  · decide
def state46449 := stateFrom [8, 2, 17, 0] 34243072 4630511940
def cert46449 : SearchTree := .node [(5, .node []), (11, .node []), (22, .node []), (23, .node [(27, .node [])]), (27, .node []), (33, .node [])]
theorem tree46449 : Closed state46449 := by
  apply closeTree state46449 [] cert46449
  · simp
  · decide
def state46480 := stateFrom [9, 2, 17, 0] 67797248 4462740100
def cert46480 : SearchTree := .node [(10, .node [(28, .node [])]), (14, .node []), (21, .node []), (24, .node []), (28, .node []), (31, .node [])]
theorem tree46480 : Closed state46480 := by
  apply closeTree state46480 [] cert46480
  · simp
  · decide
end E34C.Sorted34

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state46519 := stateFrom [10, 2, 17, 0] 134905984 4378854660
def cert46519 : SearchTree := .node [(3, .node []), (6, .node [(23, .node [])]), (9, .node []), (21, .node []), (23, .node []), (25, .node []), (29, .node [])]
theorem tree46519 : Closed state46519 := by
  apply closeTree state46519 [] cert46519
  · simp
  · decide
def state46546 := stateFrom [15, 8, 5, 11, 2, 17, 0] 2416607304 6171934644
def cert46546 : SearchTree := .node [(9, .node [(18, .node [])]), (12, .node []), (18, .node [])]
theorem tree46546 : Closed state46546 := by
  apply closeTree state46546 [] cert46546
  · simp
  · decide
def state46554 := stateFrom [31, 8, 5, 11, 2, 17, 0] 2416607304 4946156324
def cert46554 : SearchTree := .node [(12, .node []), (16, .node [])]
theorem tree46554 : Closed state46554 := by
  apply closeTree state46554 [] cert46554
  · simp
  · decide
def state46555 := stateFrom [8, 5, 11, 2, 17, 0] 2416607304 4945091364
def cert46555 : SearchTree := .node [(3, .node [(9, .node [(18, .node [(12, .node [])])]), (18, .node [])]), (6, .node [(9, .node []), (12, .node [])]), (15, .hole 0), (31, .hole 1)]
theorem tree46555 : Closed state46555 := by
  apply closeTree state46555 [state46546, state46554] cert46555
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree46546
    · exact tree46554
  · decide
def state46560 := stateFrom [5, 11, 2, 17, 0] 2416607304 4877982244
def cert46560 : SearchTree := .node [(8, .hole 0)]
theorem tree46560 : Closed state46560 := by
  apply closeTree state46560 [state46555] cert46560
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree46555
  · decide
def state46587 := stateFrom [11, 2, 17, 0] 269123648 4336912900
def cert46587 : SearchTree := .node [(5, .hole 0), (7, .node []), (8, .node []), (21, .node []), (26, .node []), (30, .node [])]
theorem tree46587 : Closed state46587 := by
  apply closeTree state46587 [state46560] cert46587
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree46560
  · decide
def state46621 := stateFrom [12, 2, 17, 0] 537559072 4315943940
def cert46621 : SearchTree := .node [(7, .node []), (21, .node []), (27, .node []), (31, .node [])]
theorem tree46621 : Closed state46621 := by
  apply closeTree state46621 [] cert46621
  · simp
  · decide
def state46659 := stateFrom [13, 2, 17, 0] 1074429968 4305463300
def cert46659 : SearchTree := .node [(6, .node []), (9, .node []), (16, .node []), (20, .node []), (28, .node []), (33, .node [])]
theorem tree46659 : Closed state46659 := by
  apply closeTree state46659 [] cert46659
  · simp
  · decide
def state46696 := stateFrom [14, 2, 17, 0] 2148171784 4300230660
def cert46696 : SearchTree := .node [(5, .node []), (8, .node [(25, .node [])]), (11, .node []), (21, .node []), (25, .node []), (29, .node []), (33, .node [])]
theorem tree46696 : Closed state46696 := by
  apply closeTree state46696 [] cert46696
  · simp
  · decide
def state46742 := stateFrom [16, 2, 17, 0] 8590622722 4296359940
def cert46742 : SearchTree := .node [(3, .node []), (7, .node []), (9, .node []), (21, .node []), (23, .node []), (26, .node []), (31, .node [])]
theorem tree46742 : Closed state46742 := by
  apply closeTree state46742 [] cert46742
  · simp
  · decide
def state46808 := stateFrom [30, 18, 2, 17, 0] 8863256642 5371142164
def cert46808 : SearchTree := .node []
theorem tree46808 : Closed state46808 := by
  apply closeTree state46808 [] cert46808
  · simp
  · decide
def state46809 := stateFrom [31, 18, 2, 17, 0] 9129599010 6443843596
def cert46809 : SearchTree := .node []
theorem tree46809 : Closed state46809 := by
  apply closeTree state46809 [] cert46809
  · simp
  · decide
def state46810 := stateFrom [18, 2, 17, 0] 8590622722 4295294980
def cert46810 : SearchTree := .node [(3, .node []), (5, .node []), (10, .node [(27, .node [])]), (14, .node []), (21, .node []), (22, .node []), (27, .node []), (30, .hole 0), (31, .hole 1)]
theorem tree46810 : Closed state46810 := by
  apply closeTree state46810 [state46808, state46809] cert46810
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree46808
    · exact tree46809
  · decide
def state46849 := stateFrom [20, 2, 17, 0] 2148171784 4296359940
def cert46849 : SearchTree := .node [(5, .node []), (11, .node []), (21, .node []), (23, .node []), (28, .node []), (33, .node [])]
theorem tree46849 : Closed state46849 := by
  apply closeTree state46849 [] cert46849
  · simp
  · decide
def state46893 := stateFrom [22, 2, 17, 0] 537559072 4300230660
def cert46893 : SearchTree := .node [(3, .node [(21, .node [(15, .node [])])]), (7, .node []), (21, .node []), (26, .node []), (27, .node []), (31, .node [])]
theorem tree46893 : Closed state46893 := by
  apply closeTree state46893 [] cert46893
  · simp
  · decide
def state46918 := stateFrom [23, 2, 17, 0] 269123648 4305463300
def cert46918 : SearchTree := .node [(8, .node []), (27, .node []), (29, .node []), (30, .node [])]
theorem tree46918 : Closed state46918 := by
  apply closeTree state46918 [] cert46918
  · simp
  · decide
def state46956 := stateFrom [24, 2, 17, 0] 134905984 4315943940
def cert46956 : SearchTree := .node [(5, .node []), (9, .node []), (13, .node []), (21, .node []), (30, .node []), (31, .node [])]
theorem tree46956 : Closed state46956 := by
  apply closeTree state46956 [] cert46956
  · simp
  · decide
def state46985 := stateFrom [26, 10, 6, 25, 2, 17, 0] 1141539088 13347671750
def cert46985 : SearchTree := .node [(7, .node []), (11, .node [(22, .node [(3, .node [])])]), (22, .node [])]
theorem tree46985 : Closed state46985 := by
  apply closeTree state46985 [] cert46985
  · simp
  · decide
def state46996 := stateFrom [30, 10, 6, 25, 2, 17, 0] 1141539088 5296385764
def cert46996 : SearchTree := .node [(11, .node [(22, .node [(3, .node []), (7, .node [])])]), (22, .node [])]
theorem tree46996 : Closed state46996 := by
  apply closeTree state46996 [] cert46996
  · simp
  · decide
def state46998 := stateFrom [10, 6, 25, 2, 17, 0] 1141539088 4756344516
def cert46998 : SearchTree := .node [(4, .node [(12, .node [])]), (15, .node [(7, .node []), (11, .node [])]), (26, .hole 0), (30, .hole 1)]
theorem tree46998 : Closed state46998 := by
  apply closeTree state46998 [state46985, state46996] cert46998
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree46985
    · exact tree46996
  · decide
def state47003 := stateFrom [6, 25, 2, 17, 0] 1141539088 4605348420
def cert47003 : SearchTree := .node [(10, .hole 0)]
theorem tree47003 : Closed state47003 := by
  apply closeTree state47003 [state46998] cert47003
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree46998
  · decide
def state47022 := stateFrom [25, 2, 17, 0] 67797248 4336912900
def cert47022 : SearchTree := .node [(5, .node []), (6, .hole 0), (10, .node []), (22, .node []), (28, .node []), (33, .node [])]
theorem tree47022 : Closed state47022 := by
  apply closeTree state47022 [state47003] cert47022
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree47003
  · decide
end E34C.Sorted34
