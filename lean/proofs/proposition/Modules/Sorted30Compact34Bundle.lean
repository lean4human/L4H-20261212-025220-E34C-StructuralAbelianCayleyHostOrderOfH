import Sorted30Compact32Bundle

namespace E34C.Sorted30
set_option maxRecDepth 10000
def state24703 := stateFrom [13, 6, 10, 0] 202376216 25305280
def cert24703 : SearchTree := .node [(9, .node []), (16, .node [])]
theorem tree24703 : Closed state24703 := by
  apply closeTree state24703 [] cert24703
  · simp
  · decide
def state24734 := stateFrom [14, 6, 10, 0] 68158480 21053760
def cert24734 : SearchTree := .node [(2, .node []), (16, .node []), (24, .node []), (25, .node [])]
theorem tree24734 : Closed state24734 := by
  apply closeTree state24734 [] cert24734
  · simp
  · decide
def state24758 := stateFrom [15, 6, 10, 0] 101712944 18907712
def cert24758 : SearchTree := .node [(1, .node []), (11, .node []), (16, .node [])]
theorem tree24758 : Closed state24758 := by
  apply closeTree state24758 [] cert24758
  · simp
  · decide
def state24776 := stateFrom [17, 6, 10, 0] 76547216 17442880
def cert24776 : SearchTree := .node [(13, .node [])]
theorem tree24776 : Closed state24776 := by
  apply closeTree state24776 [] cert24776
  · simp
  · decide
def state24795 := stateFrom [18, 6, 10, 0] 72353040 17043520
def cert24795 : SearchTree := .node [(16, .node []), (28, .node [])]
theorem tree24795 : Closed state24795 := by
  apply closeTree state24795 [] cert24795
  · simp
  · decide
def state24810 := stateFrom [19, 6, 10, 0] 70256144 17442880
def cert24810 : SearchTree := .node [(15, .node [])]
theorem tree24810 : Closed state24810 := by
  apply closeTree state24810 [] cert24810
  · simp
  · decide
def state24838 := stateFrom [21, 6, 10, 0] 68684816 18907712
def cert24838 : SearchTree := .node [(1, .node []), (2, .node []), (16, .node []), (17, .node []), (25, .node [])]
theorem tree24838 : Closed state24838 := by
  apply closeTree state24838 [] cert24838
  · simp
  · decide
def state24864 := stateFrom [22, 6, 10, 0] 68424720 21053760
def cert24864 : SearchTree := .node [(2, .node []), (24, .node [])]
theorem tree24864 : Closed state24864 := by
  apply closeTree state24864 [] cert24864
  · simp
  · decide
def state24880 := stateFrom [24, 6, 10, 0] 68240400 17043520
def cert24880 : SearchTree := .node [(22, .node []), (28, .node [])]
theorem tree24880 : Closed state24880 := by
  apply closeTree state24880 [] cert24880
  · simp
  · decide
def state24905 := stateFrom [25, 6, 10, 0] 68191248 50858080
def cert24905 : SearchTree := .node [(5, .node []), (16, .node []), (21, .node [])]
theorem tree24905 : Closed state24905 := by
  apply closeTree state24905 [] cert24905
  · simp
  · decide
def state24917 := stateFrom [27, 6, 10, 0] 68297744 153092680
def cert24917 : SearchTree := .node []
theorem tree24917 : Closed state24917 := by
  apply closeTree state24917 [] cert24917
  · simp
  · decide
def state24946 := stateFrom [28, 6, 10, 0] 68424720 289407300
def cert24946 : SearchTree := .node [(2, .node []), (16, .node []), (24, .node [])]
theorem tree24946 : Closed state24946 := by
  apply closeTree state24946 [] cert24946
  · simp
  · decide
def state24957 := stateFrom [29, 6, 10, 0] 68684816 562036930
def cert24957 : SearchTree := .node [(25, .node [])]
theorem tree24957 : Closed state24957 := by
  apply closeTree state24957 [] cert24957
  · simp
  · decide
def state24958 := stateFrom [6, 10, 0] 68158480 16777280
def cert24958 : SearchTree := .node [(7, .node []), (9, .node [(5, .node []), (13, .node [])]), (11, .node [(7, .node []), (15, .node []), (21, .node [])]), (12, .hole 0), (13, .hole 1), (14, .hole 2), (15, .hole 3), (17, .hole 4), (18, .hole 5), (19, .hole 6), (21, .hole 7), (22, .hole 8), (24, .hole 9), (25, .hole 10), (27, .hole 11), (28, .hole 12), (29, .hole 13)]
theorem tree24958 : Closed state24958 := by
  apply closeTree state24958 [state24679, state24703, state24734, state24758, state24776, state24795, state24810, state24838, state24864, state24880, state24905, state24917, state24946, state24957] cert24958
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree24679
    · exact tree24703
    · exact tree24734
    · exact tree24758
    · exact tree24776
    · exact tree24795
    · exact tree24810
    · exact tree24838
    · exact tree24864
    · exact tree24880
    · exact tree24905
    · exact tree24917
    · exact tree24946
    · exact tree24957
  · decide
def state25020 := stateFrom [15, 11, 10, 0] 571474978 67667984
def cert25020 : SearchTree := .node [(6, .node []), (16, .node []), (21, .node [])]
theorem tree25020 : Closed state25020 := by
  apply closeTree state25020 [] cert25020
  · simp
  · decide
def state25035 := stateFrom [16, 11, 10, 0] 554697794 34162720
def cert25035 : SearchTree := .node [(15, .node []), (17, .node []), (26, .node [])]
theorem tree25035 : Closed state25035 := by
  apply closeTree state25035 [] cert25035
  · simp
  · decide
def state25068 := stateFrom [18, 11, 10, 0] 542115074 9181312
def cert25068 : SearchTree := .node [(19, .node [])]
theorem tree25068 : Closed state25068 := by
  apply closeTree state25068 [] cert25068
  · simp
  · decide
def state25102 := stateFrom [19, 11, 10, 0] 540018178 4720896
def cert25102 : SearchTree := .node [(2, .node []), (12, .node []), (18, .node []), (28, .node [])]
theorem tree25102 : Closed state25102 := by
  apply closeTree state25102 [] cert25102
  · simp
  · decide
def state25136 := stateFrom [22, 11, 10, 0] 538186754 4720896
def cert25136 : SearchTree := .node [(2, .node [(23, .node [])]), (21, .node []), (23, .node [])]
theorem tree25136 : Closed state25136 := by
  apply closeTree state25136 [] cert25136
  · simp
  · decide
def state25156 := stateFrom [23, 11, 10, 0] 538059778 9181312
def cert25156 : SearchTree := .node [(2, .node []), (24, .node [])]
theorem tree25156 : Closed state25156 := by
  apply closeTree state25156 [] cert25156
  · simp
  · decide
def state25166 := stateFrom [24, 11, 10, 0] 538002434 17442880
def cert25166 : SearchTree := .node [(25, .node [])]
theorem tree25166 : Closed state25166 := by
  apply closeTree state25166 [] cert25166
  · simp
  · decide
def state25195 := stateFrom [25, 11, 10, 0] 537953282 34162720
def cert25195 : SearchTree := .node [(5, .node []), (21, .node []), (26, .node [])]
theorem tree25195 : Closed state25195 := by
  apply closeTree state25195 [] cert25195
  · simp
  · decide
def state25216 := stateFrom [26, 11, 10, 0] 538002434 67667984
def cert25216 : SearchTree := .node [(6, .node []), (12, .node []), (21, .node []), (25, .node []), (27, .node [])]
theorem tree25216 : Closed state25216 := by
  apply closeTree state25216 [] cert25216
  · simp
  · decide
def state25234 := stateFrom [27, 11, 10, 0] 538059778 134825992
def cert25234 : SearchTree := .node [(4, .node []), (26, .node []), (28, .node [])]
theorem tree25234 : Closed state25234 := by
  apply closeTree state25234 [] cert25234
  · simp
  · decide
def state25246 := stateFrom [28, 11, 10, 0] 538186754 269101060
def cert25246 : SearchTree := .node []
theorem tree25246 : Closed state25246 := by
  apply closeTree state25246 [] cert25246
  · simp
  · decide
def state25247 := stateFrom [11, 10, 0] 537920514 526336
def cert25247 : SearchTree := .node [(13, .node [(12, .node []), (14, .node [])]), (14, .node [(15, .node [])]), (15, .hole 0), (16, .hole 1), (17, .node [(14, .node []), (18, .node [])]), (18, .hole 2), (19, .hole 3), (22, .hole 4), (23, .hole 5), (24, .hole 6), (25, .hole 7), (26, .hole 8), (27, .hole 9), (28, .hole 10)]
theorem tree25247 : Closed state25247 := by
  apply closeTree state25247 [state25020, state25035, state25068, state25102, state25136, state25156, state25166, state25195, state25216, state25234, state25246] cert25247
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree25020
    · exact tree25035
    · exact tree25068
    · exact tree25102
    · exact tree25136
    · exact tree25156
    · exact tree25166
    · exact tree25195
    · exact tree25216
    · exact tree25234
    · exact tree25246
  · decide
def state25250 := stateFrom [10, 0] 1049600 0
def cert25250 : SearchTree := .node [(1, .hole 0), (2, .hole 1), (3, .hole 2), (4, .hole 3), (6, .hole 4), (11, .hole 5), (15, .node []), (25, .node [])]
theorem tree25250 : Closed state25250 := by
  apply closeTree state25250 [state23454, state23823, state24261, state24596, state24958, state25247] cert25250
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree23454
    · exact tree23823
    · exact tree24261
    · exact tree24596
    · exact tree24958
    · exact tree25247
  · decide
def state25301 := stateFrom [3, 1, 15, 0] 380928 939524110
def cert25301 : SearchTree := .node [(13, .node []), (17, .node []), (19, .node [])]
theorem tree25301 : Closed state25301 := by
  apply closeTree state25301 [] cert25301
  · simp
  · decide
def state25319 := stateFrom [4, 1, 15, 0] 641024 738197530
def cert25319 : SearchTree := .node [(12, .node []), (18, .node []), (20, .node [])]
theorem tree25319 : Closed state25319 := by
  apply closeTree state25319 [] cert25319
  · simp
  · decide
def state25343 := stateFrom [5, 1, 15, 0] 1164288 637534258
def cert25343 : SearchTree := .node [(3, .node []), (11, .node []), (17, .node []), (18, .node []), (21, .node [])]
theorem tree25343 : Closed state25343 := by
  apply closeTree state25343 [] cert25343
  · simp
  · decide
def state25361 := stateFrom [6, 1, 15, 0] 2212352 587202658
def cert25361 : SearchTree := .node [(10, .node []), (20, .node []), (22, .node [])]
theorem tree25361 : Closed state25361 := by
  apply closeTree state25361 [] cert25361
  · simp
  · decide
def state25381 := stateFrom [7, 1, 15, 0] 4309248 562036930
def cert25381 : SearchTree := .node [(9, .node []), (17, .node []), (21, .node [])]
theorem tree25381 : Closed state25381 := by
  apply closeTree state25381 [] cert25381
  · simp
  · decide
end E34C.Sorted30

namespace E34C.Sorted30
set_option maxRecDepth 10000
def state25418 := stateFrom [10, 1, 15, 0] 33669152 540018178
def cert25418 : SearchTree := .node [(6, .node []), (17, .node []), (24, .node []), (26, .node [])]
theorem tree25418 : Closed state25418 := by
  apply closeTree state25418 [] cert25418
  · simp
  · decide
def state25436 := stateFrom [11, 1, 15, 0] 67223568 538446850
def cert25436 : SearchTree := .node [(5, .node []), (6, .node []), (25, .node []), (27, .node [])]
theorem tree25436 : Closed state25436 := by
  apply closeTree state25436 [] cert25436
  · simp
  · decide
def state25452 := stateFrom [12, 1, 15, 0] 134332424 537663490
def cert25452 : SearchTree := .node [(4, .node []), (28, .node [])]
theorem tree25452 : Closed state25452 := by
  apply closeTree state25452 [] cert25452
  · simp
  · decide
def state25471 := stateFrom [13, 1, 15, 0] 268550148 537276418
def cert25471 : SearchTree := .node [(3, .node []), (11, .node []), (27, .node [])]
theorem tree25471 : Closed state25471 := by
  apply closeTree state25471 [] cert25471
  · simp
  · decide
def state25487 := stateFrom [18, 1, 15, 0] 134332424 537276418
def cert25487 : SearchTree := .node [(4, .node []), (28, .node [])]
theorem tree25487 : Closed state25487 := by
  apply closeTree state25487 [] cert25487
  · simp
  · decide
def state25506 := stateFrom [19, 1, 15, 0] 67223568 537663490
def cert25506 : SearchTree := .node [(3, .node []), (5, .node []), (27, .node [])]
theorem tree25506 : Closed state25506 := by
  apply closeTree state25506 [] cert25506
  · simp
  · decide
def state25522 := stateFrom [20, 1, 15, 0] 33669152 538446850
def cert25522 : SearchTree := .node [(6, .node []), (26, .node [])]
theorem tree25522 : Closed state25522 := by
  apply closeTree state25522 [] cert25522
  · simp
  · decide
def state25542 := stateFrom [21, 1, 15, 0] 16891968 540018178
def cert25542 : SearchTree := .node [(5, .node []), (7, .node []), (25, .node []), (26, .node [])]
theorem tree25542 : Closed state25542 := by
  apply closeTree state25542 [] cert25542
  · simp
  · decide
def state25561 := stateFrom [22, 1, 15, 0] 8503424 543163138
def cert25561 : SearchTree := .node [(6, .node []), (17, .node []), (24, .node [])]
theorem tree25561 : Closed state25561 := by
  apply closeTree state25561 [] cert25561
  · simp
  · decide
def state25576 := stateFrom [24, 1, 15, 0] 2212352 562036930
def cert25576 : SearchTree := .node [(10, .node []), (22, .node [])]
theorem tree25576 : Closed state25576 := by
  apply closeTree state25576 [] cert25576
  · simp
  · decide
def state25598 := stateFrom [25, 1, 15, 0] 1164288 587202658
def cert25598 : SearchTree := .node [(9, .node []), (11, .node []), (17, .node []), (21, .node [])]
theorem tree25598 : Closed state25598 := by
  apply closeTree state25598 [] cert25598
  · simp
  · decide
def state25613 := stateFrom [26, 1, 15, 0] 641024 637534258
def cert25613 : SearchTree := .node [(10, .node []), (12, .node []), (20, .node [])]
theorem tree25613 : Closed state25613 := by
  apply closeTree state25613 [] cert25613
  · simp
  · decide
def state25629 := stateFrom [27, 1, 15, 0] 380928 738197530
def cert25629 : SearchTree := .node [(13, .node []), (17, .node []), (19, .node [])]
theorem tree25629 : Closed state25629 := by
  apply closeTree state25629 [] cert25629
  · simp
  · decide
def state25650 := stateFrom [28, 1, 15, 0] 253952 939524110
def cert25650 : SearchTree := .node [(11, .node []), (12, .node []), (18, .node [])]
theorem tree25650 : Closed state25650 := by
  apply closeTree state25650 [] cert25650
  · simp
  · decide
def state25712 := stateFrom [17, 29, 1, 15, 0] 380928 805445638
def cert25712 : SearchTree := .node []
theorem tree25712 : Closed state25712 := by
  apply closeTree state25712 [] cert25712
  · simp
  · decide
def state25714 := stateFrom [18, 29, 1, 15, 0] 780288 939790350
def cert25714 : SearchTree := .node []
theorem tree25714 : Closed state25714 := by
  apply closeTree state25714 [] cert25714
  · simp
  · decide
def state25717 := stateFrom [19, 29, 1, 15, 0] 1430528 872941590
def cert25717 : SearchTree := .node []
theorem tree25717 : Closed state25717 := by
  apply closeTree state25717 [] cert25717
  · simp
  · decide
def state25721 := stateFrom [21, 29, 1, 15, 0] 5358848 824181318
def cert25721 : SearchTree := .node []
theorem tree25721 : Closed state25721 := by
  apply closeTree state25721 [] cert25721
  · simp
  · decide
def state25722 := stateFrom [24, 29, 1, 15, 0] 42057888 824181318
def cert25722 : SearchTree := .node []
theorem tree25722 : Closed state25722 := by
  apply closeTree state25722 [] cert25722
  · simp
  · decide
def state25725 := stateFrom [29, 1, 15, 0] 114688 805306374
def cert25725 : SearchTree := .node [(6, .node []), (9, .node []), (11, .node []), (12, .node []), (13, .node [(17, .node [(12, .node []), (18, .node [])])]), (17, .hole 0), (18, .hole 1), (19, .hole 2), (21, .hole 3), (24, .hole 4)]
theorem tree25725 : Closed state25725 := by
  apply closeTree state25725 [state25712, state25714, state25717, state25721, state25722] cert25725
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree25712
    · exact tree25714
    · exact tree25717
    · exact tree25721
    · exact tree25722
  · decide
def state25726 := stateFrom [1, 15, 0] 114688 536870914
def cert25726 : SearchTree := .node [(2, .node [(9, .node []), (18, .node []), (19, .node []), (24, .node [])]), (3, .hole 0), (4, .hole 1), (5, .hole 2), (6, .hole 3), (7, .hole 4), (9, .node [(7, .node []), (25, .node [])]), (10, .hole 5), (11, .hole 6), (12, .hole 7), (13, .hole 8), (18, .hole 9), (19, .hole 10), (20, .hole 11), (21, .hole 12), (22, .hole 13), (24, .hole 14), (25, .hole 15), (26, .hole 16), (27, .hole 17), (28, .hole 18), (29, .hole 19)]
theorem tree25726 : Closed state25726 := by
  apply closeTree state25726 [state25301, state25319, state25343, state25361, state25381, state25418, state25436, state25452, state25471, state25487, state25506, state25522, state25542, state25561, state25576, state25598, state25613, state25629, state25650, state25725] cert25726
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree25301
    · exact tree25319
    · exact tree25343
    · exact tree25361
    · exact tree25381
    · exact tree25418
    · exact tree25436
    · exact tree25452
    · exact tree25471
    · exact tree25487
    · exact tree25506
    · exact tree25522
    · exact tree25542
    · exact tree25561
    · exact tree25576
    · exact tree25598
    · exact tree25613
    · exact tree25629
    · exact tree25650
    · exact tree25725
  · decide
def state25776 := stateFrom [4, 2, 15, 0] 698368 335544340
def cert25776 : SearchTree := .node [(3, .node []), (18, .node []), (21, .node []), (23, .node [])]
theorem tree25776 : Closed state25776 := by
  apply closeTree state25776 [] cert25776
  · simp
  · decide
def state25817 := stateFrom [6, 2, 15, 0] 2269696 352321620
def cert25817 : SearchTree := .node [(11, .node []), (19, .node []), (23, .node [])]
theorem tree25817 : Closed state25817 := by
  apply closeTree state25817 [] cert25817
  · simp
  · decide
def state25834 := stateFrom [7, 2, 15, 0] 4366592 310378660
def cert25834 : SearchTree := .node [(10, .node []), (20, .node []), (24, .node [])]
theorem tree25834 : Closed state25834 := by
  apply closeTree state25834 [] cert25834
  · simp
  · decide
def state25851 := stateFrom [8, 2, 15, 0] 8560768 289407300
def cert25851 : SearchTree := .node [(9, .node []), (21, .node []), (25, .node [])]
theorem tree25851 : Closed state25851 := by
  apply closeTree state25851 [] cert25851
  · simp
  · decide
def state25865 := stateFrom [9, 2, 15, 0] 16949312 278921860
def cert25865 : SearchTree := .node [(19, .node []), (26, .node [])]
theorem tree25865 : Closed state25865 := by
  apply closeTree state25865 [] cert25865
  · simp
  · decide
def state25886 := stateFrom [10, 2, 15, 0] 33726496 273679620
def cert25886 : SearchTree := .node [(6, .node []), (7, .node []), (19, .node []), (27, .node [])]
theorem tree25886 : Closed state25886 := by
  apply closeTree state25886 [] cert25886
  · simp
  · decide
def state25909 := stateFrom [11, 2, 15, 0] 67280912 271059460
def cert25909 : SearchTree := .node [(6, .node []), (7, .node []), (24, .node [])]
theorem tree25909 : Closed state25909 := by
  apply closeTree state25909 [] cert25909
  · simp
  · decide
def state25929 := stateFrom [12, 2, 15, 0] 134389768 269751300
def cert25929 : SearchTree := .node [(5, .node []), (7, .node []), (25, .node []), (29, .node [])]
theorem tree25929 : Closed state25929 := by
  apply closeTree state25929 [] cert25929
  · simp
  · decide
def state25948 := stateFrom [14, 2, 15, 0] 537042946 268783620
def cert25948 : SearchTree := .node [(3, .node []), (27, .node [])]
theorem tree25948 : Closed state25948 := by
  apply closeTree state25948 [] cert25948
  · simp
  · decide
def state25981 := stateFrom [16, 2, 15, 0] 537042946 268517380
def cert25981 : SearchTree := .node [(3, .node []), (9, .node []), (19, .node []), (24, .node [])]
theorem tree25981 : Closed state25981 := by
  apply closeTree state25981 [] cert25981
  · simp
  · decide
def state25999 := stateFrom [18, 2, 15, 0] 134389768 268783620
def cert25999 : SearchTree := .node [(5, .node []), (19, .node []), (29, .node [])]
theorem tree25999 : Closed state25999 := by
  apply closeTree state25999 [] cert25999
  · simp
  · decide
end E34C.Sorted30
