import Sorted32Compact10Bundle

namespace E34C.Sorted32
set_option maxRecDepth 10000
def state7484 := stateFrom [10, 1, 0] 2155872770 4195328
def cert7484 : SearchTree := .node [(12, .node [(3, .node []), (13, .node [])]), (13, .node [(11, .node []), (22, .node [])]), (14, .hole 0), (15, .hole 1), (16, .node [(25, .node [])]), (17, .hole 2), (18, .hole 3), (20, .hole 4), (21, .hole 5), (22, .hole 6), (24, .hole 7), (25, .hole 8), (26, .hole 9), (27, .hole 10), (28, .hole 11), (29, .hole 12), (30, .hole 13)]
theorem tree7484 : Closed state7484 := by
  apply closeTree state7484 [state6924, state6962, state7062, state7100, state7142, state7173, state7197, state7255, state7279, state7392, state7413, state7439, state7463, state7483] cert7484
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree6924
    · exact tree6962
    · exact tree7062
    · exact tree7100
    · exact tree7142
    · exact tree7173
    · exact tree7197
    · exact tree7255
    · exact tree7279
    · exact tree7392
    · exact tree7413
    · exact tree7439
    · exact tree7463
    · exact tree7483
  · decide
def state7545 := stateFrom [15, 11, 1, 0] 2151957506 270698512
def cert7545 : SearchTree := .node [(13, .node []), (25, .node []), (29, .node [])]
theorem tree7545 : Closed state7545 := by
  apply closeTree state7545 [] cert7545
  · simp
  · decide
def state7563 := stateFrom [16, 11, 1, 0] 2151842818 136382496
def cert7563 : SearchTree := .node [(26, .node []), (28, .node [])]
theorem tree7563 : Closed state7563 := by
  apply closeTree state7563 [] cert7563
  · simp
  · decide
def state7609 := stateFrom [17, 11, 1, 0] 2151744514 69371968
def cert7609 : SearchTree := .node [(7, .node [(12, .node [])]), (12, .node []), (18, .node []), (21, .node []), (27, .node []), (30, .node [])]
theorem tree7609 : Closed state7609 := by
  apply closeTree state7609 [] cert7609
  · simp
  · decide
def state7627 := stateFrom [18, 11, 1, 0] 2151842818 35932288
def cert7627 : SearchTree := .node [(26, .node []), (28, .node [])]
theorem tree7627 : Closed state7627 := by
  apply closeTree state7627 [] cert7627
  · simp
  · decide
def state7655 := stateFrom [19, 11, 1, 0] 2151957506 19409152
def cert7655 : SearchTree := .node [(20, .node [(29, .node [(14, .node [])])]), (21, .node []), (29, .node [])]
theorem tree7655 : Closed state7655 := by
  apply closeTree state7655 [] cert7655
  · simp
  · decide
def state7684 := stateFrom [20, 11, 1, 0] 2152211458 11540992
def cert7684 : SearchTree := .node [(12, .node []), (21, .node []), (24, .node []), (30, .node [])]
theorem tree7684 : Closed state7684 := by
  apply closeTree state7684 [] cert7684
  · simp
  · decide
def state7741 := stateFrom [23, 11, 1, 0] 2151678978 11540992
def cert7741 : SearchTree := .node [(13, .node [(21, .node [(30, .node [])])]), (17, .node []), (21, .node []), (24, .node []), (27, .node [])]
theorem tree7741 : Closed state7741 := by
  apply closeTree state7741 [] cert7741
  · simp
  · decide
def state7767 := stateFrom [24, 11, 1, 0] 2160068098 19409152
def cert7767 : SearchTree := .node [(15, .node []), (20, .node []), (21, .node []), (25, .node [])]
theorem tree7767 : Closed state7767 := by
  apply closeTree state7767 [] cert7767
  · simp
  · decide
def state7791 := stateFrom [25, 11, 1, 0] 2168456450 35932288
def cert7791 : SearchTree := .node [(3, .node []), (26, .node [])]
theorem tree7791 : Closed state7791 := by
  apply closeTree state7791 [] cert7791
  · simp
  · decide
def state7815 := stateFrom [26, 11, 1, 0] 2185233538 69371968
def cert7815 : SearchTree := .node [(4, .node []), (18, .node []), (19, .node []), (21, .node []), (27, .node [])]
theorem tree7815 : Closed state7815 := by
  apply closeTree state7815 [] cert7815
  · simp
  · decide
def state7860 := stateFrom [27, 11, 1, 0] 2218787906 136382496
def cert7860 : SearchTree := .node [(5, .node []), (12, .node []), (17, .node []), (21, .node []), (28, .node [])]
theorem tree7860 : Closed state7860 := by
  apply closeTree state7860 [] cert7860
  · simp
  · decide
def state7882 := stateFrom [28, 11, 1, 0] 2285896738 270698512
def cert7882 : SearchTree := .node [(12, .node []), (16, .node []), (29, .node [])]
theorem tree7882 : Closed state7882 := by
  apply closeTree state7882 [] cert7882
  · simp
  · decide
def state7905 := stateFrom [29, 11, 1, 0] 2420114450 539248648
def cert7905 : SearchTree := .node [(7, .node []), (20, .node [])]
theorem tree7905 : Closed state7905 := by
  apply closeTree state7905 [] cert7905
  · simp
  · decide
def state7942 := stateFrom [30, 11, 1, 0] 2688549898 1076373508
def cert7942 : SearchTree := .node [(8, .node []), (14, .node []), (20, .node [(21, .node [(9, .node [])])]), (21, .node []), (27, .node [])]
theorem tree7942 : Closed state7942 := by
  apply closeTree state7942 [] cert7942
  · simp
  · decide
def state7943 := stateFrom [11, 1, 0] 2151678978 2099200
def cert7943 : SearchTree := .node [(13, .node [(3, .node []), (14, .node []), (25, .node [])]), (14, .node [(12, .node []), (24, .node []), (30, .node [])]), (15, .hole 0), (16, .hole 1), (17, .hole 2), (18, .hole 3), (19, .hole 4), (20, .hole 5), (23, .hole 6), (24, .hole 7), (25, .hole 8), (26, .hole 9), (27, .hole 10), (28, .hole 11), (29, .hole 12), (30, .hole 13)]
theorem tree7943 : Closed state7943 := by
  apply closeTree state7943 [state7545, state7563, state7609, state7627, state7655, state7684, state7741, state7767, state7791, state7815, state7860, state7882, state7905, state7942] cert7943
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree7545
    · exact tree7563
    · exact tree7609
    · exact tree7627
    · exact tree7655
    · exact tree7684
    · exact tree7741
    · exact tree7767
    · exact tree7791
    · exact tree7815
    · exact tree7860
    · exact tree7882
    · exact tree7905
    · exact tree7942
  · decide
def state7993 := stateFrom [16, 12, 1, 0] 2149746690 269553680
def cert7993 : SearchTree := .node [(14, .node []), (27, .node []), (30, .node [])]
theorem tree7993 : Closed state7993 := by
  apply closeTree state7993 [] cert7993
  · simp
  · decide
def state8025 := stateFrom [17, 12, 1, 0] 2149648386 135434272
def cert8025 : SearchTree := .node [(13, .node []), (18, .node [(28, .node [(21, .node [(5, .node [])])])]), (23, .node []), (28, .node [])]
theorem tree8025 : Closed state8025 := by
  apply closeTree state8025 [] cert8025
  · simp
  · decide
def state8050 := stateFrom [18, 12, 1, 0] 2149746690 68440128
def cert8050 : SearchTree := .node [(7, .node [(23, .node [])]), (23, .node []), (28, .node []), (29, .node [])]
theorem tree8050 : Closed state8050 := by
  apply closeTree state8050 [] cert8050
  · simp
  · decide
def state8078 := stateFrom [20, 12, 1, 0] 2150115330 17830144
def cert8078 : SearchTree := .node []
theorem tree8078 : Closed state8078 := by
  apply closeTree state8078 [] cert8078
  · simp
  · decide
def state8156 := stateFrom [17, 22, 12, 1, 0] 2283800610 5477376
def cert8156 : SearchTree := .node [(23, .node [(5, .node [(10, .node [])]), (26, .node [(20, .node [])])])]
theorem tree8156 : Closed state8156 := by
  apply closeTree state8156 [] cert8156
  · simp
  · decide
def state8170 := stateFrom [26, 22, 12, 1, 0] 2418296850 105911488
def cert8170 : SearchTree := .node []
theorem tree8170 : Closed state8170 := by
  apply closeTree state8170 [] cert8170
  · simp
  · decide
def state8172 := stateFrom [28, 22, 12, 1, 0] 2216757314 407901232
def cert8172 : SearchTree := .node []
theorem tree8172 : Closed state8172 := by
  apply closeTree state8172 [] cert8172
  · simp
  · decide
def state8175 := stateFrom [22, 12, 1, 0] 2149582850 5248000
def cert8175 : SearchTree := .node [(3, .node []), (7, .node [(23, .node [])]), (8, .node []), (13, .node []), (14, .node []), (17, .hole 0), (20, .node []), (23, .node []), (26, .hole 1), (28, .hole 2)]
theorem tree8175 : Closed state8175 := by
  apply closeTree state8175 [state8156, state8170, state8172] cert8175
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree8156
    · exact tree8170
    · exact tree8172
  · decide
end E34C.Sorted32

namespace E34C.Sorted32
set_option maxRecDepth 10000
def state8200 := stateFrom [31, 13, 3, 24, 12, 1, 0] 2162167298 1931243932
def cert8200 : SearchTree := .node [(8, .node [(20, .node [])]), (20, .node []), (30, .node [])]
theorem tree8200 : Closed state8200 := by
  apply closeTree state8200 [] cert8200
  · simp
  · decide
def state8201 := stateFrom [13, 3, 24, 12, 1, 0] 2162167298 1628975372
def cert8201 : SearchTree := .node [(9, .node [(8, .node [(20, .node [])]), (19, .node []), (20, .node []), (30, .node [])]), (31, .hole 0)]
theorem tree8201 : Closed state8201 := by
  apply closeTree state8201 [state8200] cert8201
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree8200
  · decide
def state8212 := stateFrom [3, 24, 12, 1, 0] 2157971970 1628442892
def cert8212 : SearchTree := .node [(13, .hole 0), (25, .node [])]
theorem tree8212 : Closed state8212 := by
  apply closeTree state8212 [state8201] cert8212
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree8201
  · decide
def state8248 := stateFrom [24, 12, 1, 0] 2157971970 17830144
def cert8248 : SearchTree := .node [(3, .hole 0), (13, .node [(14, .node [])]), (14, .node []), (25, .node [])]
theorem tree8248 : Closed state8248 := by
  apply closeTree state8248 [state8212] cert8248
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree8212
  · decide
def state8277 := stateFrom [25, 12, 1, 0] 2166360322 35139712
def cert8277 : SearchTree := .node [(3, .node []), (4, .node []), (23, .node [])]
theorem tree8277 : Closed state8277 := by
  apply closeTree state8277 [] cert8277
  · simp
  · decide
def state8296 := stateFrom [26, 12, 1, 0] 2183137410 68440128
def cert8296 : SearchTree := .node [(5, .node []), (19, .node [])]
theorem tree8296 : Closed state8296 := by
  apply closeTree state8296 [] cert8296
  · simp
  · decide
def state8310 := stateFrom [27, 12, 1, 0] 2216691778 135434272
def cert8310 : SearchTree := .node [(28, .node [])]
theorem tree8310 : Closed state8310 := by
  apply closeTree state8310 [] cert8310
  · simp
  · decide
def state8332 := stateFrom [21, 17, 7, 28, 12, 1, 0] 2287995938 379048656
def cert8332 : SearchTree := .node [(20, .node []), (26, .node [])]
theorem tree8332 : Closed state8332 := by
  apply closeTree state8332 [] cert8332
  · simp
  · decide
def state8341 := stateFrom [17, 7, 28, 12, 1, 0] 2287995938 370381008
def cert8341 : SearchTree := .node [(5, .node [(4, .node []), (15, .node []), (26, .node [])]), (10, .node [(20, .node [])]), (21, .hole 0), (31, .node [(9, .node [])])]
theorem tree8341 : Closed state8341 := by
  apply closeTree state8341 [state8332] cert8341
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree8332
  · decide
def state8345 := stateFrom [7, 28, 12, 1, 0] 2283800610 370217168
def cert8345 : SearchTree := .node [(17, .hole 0)]
theorem tree8345 : Closed state8345 := by
  apply closeTree state8345 [state8341] cert8345
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree8341
  · decide
def state8382 := stateFrom [26, 23, 17, 28, 12, 1, 0] 2350909538 1926747804
def cert8382 : SearchTree := .node [(20, .node [])]
theorem tree8382 : Closed state8382 := by
  apply closeTree state8382 [] cert8382
  · simp
  · decide
def state8388 := stateFrom [31, 23, 17, 28, 12, 1, 0] 2350909538 1910503196
def cert8388 : SearchTree := .node [(25, .node [])]
theorem tree8388 : Closed state8388 := by
  apply closeTree state8388 [] cert8388
  · simp
  · decide
def state8389 := stateFrom [23, 17, 28, 12, 1, 0] 2350909538 282301968
def cert8389 : SearchTree := .node [(5, .node [(4, .node []), (10, .node [])]), (21, .node [(10, .node []), (15, .node []), (20, .node [])]), (26, .hole 0), (31, .hole 1)]
theorem tree8389 : Closed state8389 := by
  apply closeTree state8389 [state8382, state8388] cert8389
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree8382
    · exact tree8388
  · decide
def state8391 := stateFrom [17, 28, 12, 1, 0] 2283800610 269717520
def cert8391 : SearchTree := .node [(18, .node [(5, .node []), (21, .node [])]), (23, .hole 0)]
theorem tree8391 : Closed state8391 := by
  apply closeTree state8391 [state8389] cert8391
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree8389
  · decide
def state8404 := stateFrom [28, 12, 1, 0] 2283800610 269553680
def cert8404 : SearchTree := .node [(7, .hole 0), (13, .node []), (17, .hole 1), (18, .node []), (23, .node []), (29, .node [])]
theorem tree8404 : Closed state8404 := by
  apply closeTree state8404 [state8345, state8391] cert8404
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree8345
    · exact tree8391
  · decide
def state8424 := stateFrom [29, 12, 1, 0] 2418018322 538087432
def cert8424 : SearchTree := .node [(8, .node []), (13, .node []), (30, .node [])]
theorem tree8424 : Closed state8424 := by
  apply closeTree state8424 [] cert8424
  · simp
  · decide
def state8439 := stateFrom [30, 12, 1, 0] 2686453770 1075073028
def cert8439 : SearchTree := .node [(9, .node [])]
theorem tree8439 : Closed state8439 := by
  apply closeTree state8439 [] cert8439
  · simp
  · decide
def state8440 := stateFrom [12, 1, 0] 2149582850 1052672
def cert8440 : SearchTree := .node [(14, .node [(3, .node []), (25, .node [])]), (15, .node [(13, .node []), (26, .node [])]), (16, .hole 0), (17, .hole 1), (18, .hole 2), (19, .node [(30, .node [])]), (20, .hole 3), (22, .hole 4), (24, .hole 5), (25, .hole 6), (26, .hole 7), (27, .hole 8), (28, .hole 9), (29, .hole 10), (30, .hole 11)]
theorem tree8440 : Closed state8440 := by
  apply closeTree state8440 [state7993, state8025, state8050, state8078, state8175, state8248, state8277, state8296, state8310, state8404, state8424, state8439] cert8440
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree7993
    · exact tree8025
    · exact tree8050
    · exact tree8078
    · exact tree8175
    · exact tree8248
    · exact tree8277
    · exact tree8296
    · exact tree8310
    · exact tree8404
    · exact tree8424
    · exact tree8439
  · decide
def state8474 := stateFrom [16, 13, 1, 0] 2148700162 537468936
def cert8474 : SearchTree := .node [(14, .node []), (28, .node []), (30, .node [])]
theorem tree8474 : Closed state8474 := by
  apply closeTree state8474 [] cert8474
  · simp
  · decide
def state8514 := stateFrom [14, 17, 13, 1, 0] 2685472778 269410320
def cert8514 : SearchTree := .node []
theorem tree8514 : Closed state8514 := by
  apply closeTree state8514 [] cert8514
  · simp
  · decide
def state8517 := stateFrom [15, 17, 13, 1, 0] 3222343686 269410320
def cert8517 : SearchTree := .node []
theorem tree8517 : Closed state8517 := by
  apply closeTree state8517 [] cert8517
  · simp
  · decide
def state8521 := stateFrom [18, 17, 13, 1, 0] 2282819618 269410320
def cert8521 : SearchTree := .node []
theorem tree8521 : Closed state8521 := by
  apply closeTree state8521 [] cert8521
  · simp
  · decide
def state8526 := stateFrom [29, 17, 13, 1, 0] 2148601858 806002712
def cert8526 : SearchTree := .node []
theorem tree8526 : Closed state8526 := by
  apply closeTree state8526 [] cert8526
  · simp
  · decide
def state8527 := stateFrom [17, 13, 1, 0] 2148601858 269131792
def cert8527 : SearchTree := .node [(5, .node [(29, .node [(8, .node [(7, .node [])]), (20, .node [(19, .node [])]), (24, .node [(23, .node [])])])]), (14, .hole 0), (15, .hole 1), (18, .hole 2), (29, .hole 3)]
theorem tree8527 : Closed state8527 := by
  apply closeTree state8527 [state8514, state8517, state8521, state8526] cert8527
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree8514
    · exact tree8517
    · exact tree8521
    · exact tree8526
  · decide
def state8560 := stateFrom [19, 13, 1, 0] 2148814850 67641408
def cert8560 : SearchTree := .node [(27, .node [])]
theorem tree8560 : Closed state8560 := by
  apply closeTree state8560 [] cert8560
  · simp
  · decide
def state8595 := stateFrom [9, 21, 13, 1, 0] 2416971794 27798272
def cert8595 : SearchTree := .node [(25, .node [(4, .node [(3, .node [])]), (16, .node [(15, .node [])]), (28, .node [(27, .node [])])])]
theorem tree8595 : Closed state8595 := by
  apply closeTree state8595 [] cert8595
  · simp
  · decide
def state8627 := stateFrom [21, 13, 1, 0] 2148536322 19409152
def cert8627 : SearchTree := .node [(3, .node []), (9, .hole 0), (14, .node []), (15, .node []), (17, .node []), (19, .node []), (22, .node []), (25, .node [])]
theorem tree8627 : Closed state8627 := by
  apply closeTree state8627 [state8595] cert8627
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree8595
  · decide
def state8661 := stateFrom [22, 13, 1, 0] 2150635522 13116928
def cert8661 : SearchTree := .node [(10, .node []), (14, .node []), (24, .node []), (25, .node [])]
theorem tree8661 : Closed state8661 := by
  apply closeTree state8661 [] cert8661
  · simp
  · decide
def state8700 := stateFrom [24, 13, 1, 0] 2156925442 19409152
def cert8700 : SearchTree := .node [(4, .node [(14, .node [(31, .node [])])]), (14, .node []), (22, .node []), (25, .node [])]
theorem tree8700 : Closed state8700 := by
  apply closeTree state8700 [] cert8700
  · simp
  · decide
end E34C.Sorted32
