import Sorted28Compact6Bundle

namespace E34C.Sorted28
set_option maxRecDepth 10000
def state5960 := stateFrom [15, 1, 4, 0] 50464792 134275074
def cert5960 : SearchTree := .node [(12, .node []), (18, .node [(22, .node [])]), (22, .node [])]
theorem tree5960 : Closed state5960 := by
  apply closeTree state5960 [] cert5960
  · simp
  · decide
def state5971 := stateFrom [17, 1, 4, 0] 50372632 134420482
def cert5971 : SearchTree := .node []
theorem tree5971 : Closed state5971 := by
  apply closeTree state5971 [] cert5971
  · simp
  · decide
def state5991 := stateFrom [18, 1, 4, 0] 50348056 134614018
def cert5991 : SearchTree := .node [(15, .node [(22, .node [])]), (22, .node [])]
theorem tree5991 : Closed state5991 := by
  apply closeTree state5991 [] cert5991
  · simp
  · decide
def state6002 := stateFrom [19, 1, 4, 0] 50372632 135005698
def cert6002 : SearchTree := .node []
theorem tree6002 : Closed state6002 := by
  apply closeTree state6002 [] cert6002
  · simp
  · decide
def state6016 := stateFrom [20, 1, 4, 0] 50401304 135791362
def cert6016 : SearchTree := .node [(17, .node [])]
theorem tree6016 : Closed state6016 := by
  apply closeTree state6016 [] cert6016
  · simp
  · decide
def state6028 := stateFrom [21, 1, 4, 0] 50464792 137363842
def cert6028 : SearchTree := .node [(18, .node [])]
theorem tree6028 : Closed state6028 := by
  apply closeTree state6028 [] cert6028
  · simp
  · decide
def state6037 := stateFrom [22, 1, 4, 0] 50594840 140509378
def cert6037 : SearchTree := .node [(26, .node [])]
theorem tree6037 : Closed state6037 := by
  apply closeTree state6037 [] cert6037
  · simp
  · decide
def state6049 := stateFrom [23, 1, 4, 0] 50856472 146800738
def cert6049 : SearchTree := .node []
theorem tree6049 : Closed state6049 := by
  apply closeTree state6049 [] cert6049
  · simp
  · decide
def state6064 := stateFrom [27, 1, 4, 0] 58720312 201326598
def cert6064 : SearchTree := .node []
theorem tree6064 : Closed state6064 := by
  apply closeTree state6064 [] cert6064
  · simp
  · decide
def state6065 := stateFrom [1, 4, 0] 50331672 134217730
def cert6065 : SearchTree := .node [(6, .node []), (7, .node [(5, .node []), (10, .node []), (11, .node []), (18, .node [])]), (8, .hole 0), (9, .node []), (10, .node []), (11, .hole 1), (12, .hole 2), (13, .hole 3), (14, .hole 4), (15, .hole 5), (17, .hole 6), (18, .hole 7), (19, .hole 8), (20, .hole 9), (21, .hole 10), (22, .hole 11), (23, .hole 12), (27, .hole 13)]
theorem tree6065 : Closed state6065 := by
  apply closeTree state6065 [state5861, state5897, state5912, state5923, state5935, state5960, state5971, state5991, state6002, state6016, state6028, state6037, state6049, state6064] cert6065
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree5861
    · exact tree5897
    · exact tree5912
    · exact tree5923
    · exact tree5935
    · exact tree5960
    · exact tree5971
    · exact tree5991
    · exact tree6002
    · exact tree6016
    · exact tree6028
    · exact tree6037
    · exact tree6049
    · exact tree6064
  · decide
def state6142 := stateFrom [8, 3, 4, 0] 150994962 42991912
def cert6142 : SearchTree := .node [(2, .node []), (7, .node []), (9, .node []), (12, .node [])]
theorem tree6142 : Closed state6142 := by
  apply closeTree state6142 [] cert6142
  · simp
  · decide
def state6198 := stateFrom [12, 3, 4, 0] 152043794 34148872
def cert6198 : SearchTree := .node [(11, .node [])]
theorem tree6198 : Closed state6198 := by
  apply closeTree state6198 [] cert6198
  · simp
  · decide
def state6209 := stateFrom [13, 3, 4, 0] 151519762 33858568
def cert6209 : SearchTree := .node []
theorem tree6209 : Closed state6209 := by
  apply closeTree state6209 [] cert6209
  · simp
  · decide
def state6217 := stateFrom [14, 3, 4, 0] 151258130 33703944
def cert6217 : SearchTree := .node []
theorem tree6217 : Closed state6217 := by
  apply closeTree state6217 [] cert6217
  · simp
  · decide
def state6228 := stateFrom [15, 3, 4, 0] 151128082 33665032
def cert6228 : SearchTree := .node []
theorem tree6228 : Closed state6228 := by
  apply closeTree state6228 [] cert6228
  · simp
  · decide
def state6260 := stateFrom [17, 3, 4, 0] 151035922 33703944
def cert6260 : SearchTree := .node [(2, .node []), (16, .node []), (18, .node [])]
theorem tree6260 : Closed state6260 := by
  apply closeTree state6260 [] cert6260
  · simp
  · decide
def state6273 := stateFrom [18, 3, 4, 0] 151011346 33858568
def cert6273 : SearchTree := .node [(17, .node [])]
theorem tree6273 : Closed state6273 := by
  apply closeTree state6273 [] cert6273
  · simp
  · decide
def state6284 := stateFrom [19, 3, 4, 0] 151035922 34148872
def cert6284 : SearchTree := .node []
theorem tree6284 : Closed state6284 := by
  apply closeTree state6284 [] cert6284
  · simp
  · decide
def state6296 := stateFrom [20, 3, 4, 0] 151064594 34736392
def cert6296 : SearchTree := .node [(19, .node [])]
theorem tree6296 : Closed state6296 := by
  apply closeTree state6296 [] cert6296
  · simp
  · decide
def state6308 := stateFrom [21, 3, 4, 0] 151128082 35914888
def cert6308 : SearchTree := .node []
theorem tree6308 : Closed state6308 := by
  apply closeTree state6308 [] cert6308
  · simp
  · decide
def state6317 := stateFrom [22, 3, 4, 0] 151258130 38273608
def cert6317 : SearchTree := .node []
theorem tree6317 : Closed state6317 := by
  apply closeTree state6317 [] cert6317
  · simp
  · decide
def state6328 := stateFrom [23, 3, 4, 0] 151519762 42991912
def cert6328 : SearchTree := .node [(22, .node [])]
theorem tree6328 : Closed state6328 := by
  apply closeTree state6328 [] cert6328
  · simp
  · decide
def state6341 := stateFrom [25, 3, 4, 0] 153092242 37748808
def cert6341 : SearchTree := .node []
theorem tree6341 : Closed state6341 := by
  apply closeTree state6341 [] cert6341
  · simp
  · decide
def state6362 := stateFrom [26, 3, 4, 0] 155189330 109051948
def cert6362 : SearchTree := .node [(2, .node []), (25, .node [])]
theorem tree6362 : Closed state6362 := by
  apply closeTree state6362 [] cert6362
  · simp
  · decide
def state6363 := stateFrom [3, 4, 0] 150994962 33554440
def cert6363 : SearchTree := .node [(5, .node [(9, .node [])]), (6, .node [(7, .node [])]), (8, .hole 0), (9, .node [(7, .node [])]), (10, .node []), (11, .node []), (12, .hole 1), (13, .hole 2), (14, .hole 3), (15, .hole 4), (17, .hole 5), (18, .hole 6), (19, .hole 7), (20, .hole 8), (21, .hole 9), (22, .hole 10), (23, .hole 11), (25, .hole 12), (26, .hole 13)]
theorem tree6363 : Closed state6363 := by
  apply closeTree state6363 [state6142, state6198, state6209, state6217, state6228, state6260, state6273, state6284, state6296, state6308, state6317, state6328, state6341, state6362] cert6363
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree6142
    · exact tree6198
    · exact tree6209
    · exact tree6217
    · exact tree6228
    · exact tree6260
    · exact tree6273
    · exact tree6284
    · exact tree6296
    · exact tree6308
    · exact tree6317
    · exact tree6328
    · exact tree6341
    · exact tree6362
  · decide
def state6402 := stateFrom [26, 9, 7, 8, 5, 4, 0] 218103830 50204648
def cert6402 : SearchTree := .node [(22, .node [(25, .node [])]), (25, .node [])]
theorem tree6402 : Closed state6402 := by
  apply closeTree state6402 [] cert6402
  · simp
  · decide
def state6408 := stateFrom [9, 7, 8, 5, 4, 0] 218103830 45613992
def cert6408 : SearchTree := .node [(24, .node [(22, .node [(25, .node [])]), (23, .node []), (25, .node [])]), (26, .hole 0), (27, .node [(23, .node []), (25, .node [])])]
theorem tree6408 : Closed state6408 := by
  apply closeTree state6408 [state6402] cert6408
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6402
  · decide
def state6414 := stateFrom [7, 8, 5, 4, 0] 218103830 45089192
def cert6414 : SearchTree := .node [(9, .hole 0)]
theorem tree6414 : Closed state6414 := by
  apply closeTree state6414 [state6408] cert6414
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6408
  · decide
def state6435 := stateFrom [8, 5, 4, 0] 150994962 42991912
def cert6435 : SearchTree := .node [(7, .hole 0), (9, .node []), (12, .node [])]
theorem tree6435 : Closed state6435 := by
  apply closeTree state6435 [state6414] cert6435
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6414
  · decide
def state6494 := stateFrom [13, 5, 4, 0] 151519762 9478432
def cert6494 : SearchTree := .node [(14, .node [])]
theorem tree6494 : Closed state6494 := by
  apply closeTree state6494 [] cert6494
  · simp
  · decide
def state6506 := stateFrom [14, 5, 4, 0] 151258130 8929824
def cert6506 : SearchTree := .node []
theorem tree6506 : Closed state6506 := by
  apply closeTree state6506 [] cert6506
  · simp
  · decide
def state6517 := stateFrom [15, 5, 4, 0] 151128082 8692768
def cert6517 : SearchTree := .node []
theorem tree6517 : Closed state6517 := by
  apply closeTree state6517 [] cert6517
  · simp
  · decide
def state6528 := stateFrom [17, 5, 4, 0] 151035922 8591392
def cert6528 : SearchTree := .node []
theorem tree6528 : Closed state6528 := by
  apply closeTree state6528 [] cert6528
  · simp
  · decide
def state6542 := stateFrom [18, 5, 4, 0] 151011346 8692768
def cert6542 : SearchTree := .node [(19, .node [])]
theorem tree6542 : Closed state6542 := by
  apply closeTree state6542 [] cert6542
  · simp
  · decide
def state6563 := stateFrom [19, 5, 4, 0] 151035922 8929824
def cert6563 : SearchTree := .node [(18, .node []), (20, .node [])]
theorem tree6563 : Closed state6563 := by
  apply closeTree state6563 [] cert6563
  · simp
  · decide
def state6575 := stateFrom [20, 5, 4, 0] 151064594 9478432
def cert6575 : SearchTree := .node [(21, .node [])]
theorem tree6575 : Closed state6575 := by
  apply closeTree state6575 [] cert6575
  · simp
  · decide
def state6586 := stateFrom [21, 5, 4, 0] 151128082 10555552
def cert6586 : SearchTree := .node []
theorem tree6586 : Closed state6586 := by
  apply closeTree state6586 [] cert6586
  · simp
  · decide
def state6598 := stateFrom [22, 5, 4, 0] 151258130 12716128
def cert6598 : SearchTree := .node []
theorem tree6598 : Closed state6598 := by
  apply closeTree state6598 [] cert6598
  · simp
  · decide
def state6618 := stateFrom [23, 5, 4, 0] 151519762 8651808
def cert6618 : SearchTree := .node [(14, .node [])]
theorem tree6618 : Closed state6618 := by
  apply closeTree state6618 [] cert6618
  · simp
  · decide
def state6629 := stateFrom [25, 5, 4, 0] 153092242 42991912
def cert6629 : SearchTree := .node []
theorem tree6629 : Closed state6629 := by
  apply closeTree state6629 [] cert6629
  · simp
  · decide
def state6640 := stateFrom [26, 5, 4, 0] 155189330 77594788
def cert6640 : SearchTree := .node []
theorem tree6640 : Closed state6640 := by
  apply closeTree state6640 [] cert6640
  · simp
  · decide
def state6641 := stateFrom [5, 4, 0] 150994962 8388640
def cert6641 : SearchTree := .node [(7, .node [(6, .node [])]), (8, .hole 0), (10, .node [(9, .node []), (11, .node [])]), (11, .node []), (12, .node [(13, .node [])]), (13, .hole 1), (14, .hole 2), (15, .hole 3), (17, .hole 4), (18, .hole 5), (19, .hole 6), (20, .hole 7), (21, .hole 8), (22, .hole 9), (23, .hole 10), (25, .hole 11), (26, .hole 12)]
theorem tree6641 : Closed state6641 := by
  apply closeTree state6641 [state6435, state6494, state6506, state6517, state6528, state6542, state6563, state6575, state6586, state6598, state6618, state6629, state6640] cert6641
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree6435
    · exact tree6494
    · exact tree6506
    · exact tree6517
    · exact tree6528
    · exact tree6542
    · exact tree6563
    · exact tree6575
    · exact tree6586
    · exact tree6598
    · exact tree6618
    · exact tree6629
    · exact tree6640
  · decide
def state6688 := stateFrom [11, 6, 4, 0] 85983380 12716128
def cert6688 : SearchTree := .node [(13, .node [])]
theorem tree6688 : Closed state6688 := by
  apply closeTree state6688 [] cert6688
  · simp
  · decide
def state6708 := stateFrom [12, 6, 4, 0] 84934932 4264000
def cert6708 : SearchTree := .node [(10, .node [(14, .node [])]), (14, .node []), (16, .node [])]
theorem tree6708 : Closed state6708 := by
  apply closeTree state6708 [] cert6708
  · simp
  · decide
def state6721 := stateFrom [13, 6, 4, 0] 84410900 6332608
def cert6721 : SearchTree := .node [(15, .node [])]
theorem tree6721 : Closed state6721 := by
  apply closeTree state6721 [] cert6721
  · simp
  · decide
def state6726 := stateFrom [14, 6, 4, 0] 84149268 5259584
def cert6726 : SearchTree := .node [(16, .node [])]
theorem tree6726 : Closed state6726 := by
  apply closeTree state6726 [] cert6726
  · simp
  · decide
def state6732 := stateFrom [18, 6, 4, 0] 83902484 4527168
def cert6732 : SearchTree := .node [(10, .node []), (20, .node [])]
theorem tree6732 : Closed state6732 := by
  apply closeTree state6732 [] cert6732
  · simp
  · decide
def state6758 := stateFrom [20, 6, 4, 0] 83955732 5259584
def cert6758 : SearchTree := .node [(18, .node [(22, .node [(12, .node [])])]), (22, .node [])]
theorem tree6758 : Closed state6758 := by
  apply closeTree state6758 [] cert6758
  · simp
  · decide
end E34C.Sorted28

namespace E34C.Sorted28
set_option maxRecDepth 10000
def state6763 := stateFrom [22, 6, 4, 0] 84149268 4264000
def cert6763 : SearchTree := .node [(20, .node [])]
theorem tree6763 : Closed state6763 := by
  apply closeTree state6763 [] cert6763
  · simp
  · decide
def state6764 := stateFrom [6, 4, 0] 83886100 4194368
def cert6764 : SearchTree := .node [(7, .node [(9, .node []), (10, .node [])]), (9, .node [(7, .node []), (10, .node []), (11, .node [])]), (11, .hole 0), (12, .hole 1), (13, .hole 2), (14, .hole 3), (18, .hole 4), (20, .hole 5), (22, .hole 6)]
theorem tree6764 : Closed state6764 := by
  apply closeTree state6764 [state6688, state6708, state6721, state6726, state6732, state6758, state6763] cert6764
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree6688
    · exact tree6708
    · exact tree6721
    · exact tree6726
    · exact tree6732
    · exact tree6758
    · exact tree6763
  · decide
def state6812 := stateFrom [9, 7, 4, 0] 58720312 69730948
def cert6812 : SearchTree := .node [(6, .node [(10, .node [])]), (10, .node [])]
theorem tree6812 : Closed state6812 := by
  apply closeTree state6812 [] cert6812
  · simp
  · decide
def state6842 := stateFrom [13, 7, 4, 0] 50856472 6332608
def cert6842 : SearchTree := .node [(10, .node [])]
theorem tree6842 : Closed state6842 := by
  apply closeTree state6842 [] cert6842
  · simp
  · decide
def state6867 := stateFrom [14, 7, 4, 0] 50594840 2113664
def cert6867 : SearchTree := .node [(11, .node []), (17, .node [])]
theorem tree6867 : Closed state6867 := by
  apply closeTree state6867 [] cert6867
  · simp
  · decide
def state6879 := stateFrom [15, 7, 4, 0] 50464792 3187072
def cert6879 : SearchTree := .node [(18, .node [])]
theorem tree6879 : Closed state6879 := by
  apply closeTree state6879 [] cert6879
  · simp
  · decide
def state6909 := stateFrom [18, 7, 4, 0] 50348056 2493568
def cert6909 : SearchTree := .node [(21, .node [])]
theorem tree6909 : Closed state6909 := by
  apply closeTree state6909 [] cert6909
  · simp
  · decide
def state6920 := stateFrom [19, 7, 4, 0] 50372632 2691712
def cert6920 : SearchTree := .node []
theorem tree6920 : Closed state6920 := by
  apply closeTree state6920 [] cert6920
  · simp
  · decide
def state6930 := stateFrom [20, 7, 4, 0] 50401304 3187072
def cert6930 : SearchTree := .node [(23, .node [])]
theorem tree6930 : Closed state6930 := by
  apply closeTree state6930 [] cert6930
  · simp
  · decide
def state6956 := stateFrom [21, 7, 4, 0] 50464792 2113664
def cert6956 : SearchTree := .node [(10, .node []), (18, .node [])]
theorem tree6956 : Closed state6956 := by
  apply closeTree state6956 [] cert6956
  · simp
  · decide
def state6966 := stateFrom [22, 7, 4, 0] 50594840 6332608
def cert6966 : SearchTree := .node []
theorem tree6966 : Closed state6966 := by
  apply closeTree state6966 [] cert6966
  · simp
  · decide
def state6977 := stateFrom [23, 7, 4, 0] 50856472 10555552
def cert6977 : SearchTree := .node []
theorem tree6977 : Closed state6977 := by
  apply closeTree state6977 [] cert6977
  · simp
  · decide
def state6985 := stateFrom [26, 7, 4, 0] 54526040 69730948
def cert6985 : SearchTree := .node []
theorem tree6985 : Closed state6985 := by
  apply closeTree state6985 [] cert6985
  · simp
  · decide
def state6996 := stateFrom [27, 7, 4, 0] 58720312 137363842
def cert6996 : SearchTree := .node []
theorem tree6996 : Closed state6996 := by
  apply closeTree state6996 [] cert6996
  · simp
  · decide
def state6997 := stateFrom [7, 4, 0] 50331672 2097280
def cert6997 : SearchTree := .node [(8, .node [(5, .node []), (10, .node []), (11, .node []), (12, .node [])]), (9, .hole 0), (12, .node [(15, .node [])]), (13, .hole 1), (14, .hole 2), (15, .hole 3), (17, .node []), (18, .hole 4), (19, .hole 5), (20, .hole 6), (21, .hole 7), (22, .hole 8), (23, .hole 9), (26, .hole 10), (27, .hole 11)]
theorem tree6997 : Closed state6997 := by
  apply closeTree state6997 [state6812, state6842, state6867, state6879, state6909, state6920, state6930, state6956, state6966, state6977, state6985, state6996] cert6997
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree6812
    · exact tree6842
    · exact tree6867
    · exact tree6879
    · exact tree6909
    · exact tree6920
    · exact tree6930
    · exact tree6956
    · exact tree6966
    · exact tree6977
    · exact tree6985
    · exact tree6996
  · decide
def state7057 := stateFrom [11, 8, 4, 0] 18874512 34736392
def cert7057 : SearchTree := .node [(1, .node [(15, .node [])]), (12, .node []), (15, .node [])]
theorem tree7057 : Closed state7057 := by
  apply closeTree state7057 [] cert7057
  · simp
  · decide
def state7081 := stateFrom [13, 8, 4, 0] 17302032 9478432
def cert7081 : SearchTree := .node [(12, .node []), (17, .node [(27, .node [(19, .node [(5, .node [])])])]), (22, .node []), (27, .node [])]
theorem tree7081 : Closed state7081 := by
  apply closeTree state7081 [] cert7081
  · simp
  · decide
def state7094 := stateFrom [14, 8, 4, 0] 17040400 5259584
def cert7094 : SearchTree := .node [(11, .node []), (12, .node []), (26, .node [])]
theorem tree7094 : Closed state7094 := by
  apply closeTree state7094 [] cert7094
  · simp
  · decide
def state7115 := stateFrom [18, 8, 4, 0] 16793616 1312000
def cert7115 : SearchTree := .node [(1, .node [(22, .node [])]), (2, .node []), (12, .node []), (13, .node []), (22, .node [])]
theorem tree7115 : Closed state7115 := by
  apply closeTree state7115 [] cert7115
  · simp
  · decide
def state7129 := stateFrom [22, 8, 4, 0] 17040400 5259584
def cert7129 : SearchTree := .node [(1, .node []), (3, .node []), (12, .node []), (26, .node [])]
theorem tree7129 : Closed state7129 := by
  apply closeTree state7129 [] cert7129
  · simp
  · decide
def state7151 := stateFrom [26, 8, 4, 0] 20971600 68420868
def cert7151 : SearchTree := .node [(2, .node [(14, .node [])]), (12, .node []), (14, .node [])]
theorem tree7151 : Closed state7151 := by
  apply closeTree state7151 [] cert7151
  · simp
  · decide
def state7152 := stateFrom [8, 4, 0] 16777232 1048832
def cert7152 : SearchTree := .node [(9, .node [(3, .node []), (12, .node []), (13, .node [])]), (10, .node [(14, .node [])]), (11, .hole 0), (13, .hole 1), (14, .hole 2), (18, .hole 3), (22, .hole 4), (26, .hole 5)]
theorem tree7152 : Closed state7152 := by
  apply closeTree state7152 [state7057, state7081, state7094, state7115, state7129, state7151] cert7152
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree7057
    · exact tree7081
    · exact tree7094
    · exact tree7115
    · exact tree7129
    · exact tree7151
  · decide
def state7234 := stateFrom [18, 9, 4, 0] 25182256 787968
def cert7234 : SearchTree := .node [(13, .node []), (22, .node [])]
theorem tree7234 : Closed state7234 := by
  apply closeTree state7234 [] cert7234
  · simp
  · decide
def state7253 := stateFrom [19, 9, 4, 0] 25206832 787968
def cert7253 : SearchTree := .node [(14, .node [])]
theorem tree7253 : Closed state7253 := by
  apply closeTree state7253 [] cert7253
  · simp
  · decide
def state7264 := stateFrom [20, 9, 4, 0] 25235504 1706752
def cert7264 : SearchTree := .node [(25, .node [])]
theorem tree7264 : Closed state7264 := by
  apply closeTree state7264 [] cert7264
  · simp
  · decide
def state7275 := stateFrom [21, 9, 4, 0] 25298992 2691712
def cert7275 : SearchTree := .node []
theorem tree7275 : Closed state7275 := by
  apply closeTree state7275 [] cert7275
  · simp
  · decide
def state7285 := stateFrom [22, 9, 4, 0] 25429040 4760128
def cert7285 : SearchTree := .node []
theorem tree7285 : Closed state7285 := by
  apply closeTree state7285 [] cert7285
  · simp
  · decide
def state7296 := stateFrom [25, 9, 4, 0] 27263152 34148872
def cert7296 : SearchTree := .node []
theorem tree7296 : Closed state7296 := by
  apply closeTree state7296 [] cert7296
  · simp
  · decide
def state7305 := stateFrom [26, 9, 4, 0] 29360240 67766788
def cert7305 : SearchTree := .node []
theorem tree7305 : Closed state7305 := by
  apply closeTree state7305 [] cert7305
  · simp
  · decide
def state7337 := stateFrom [27, 9, 4, 0] 25165872 135005698
def cert7337 : SearchTree := .node [(3, .node []), (13, .node []), (14, .node []), (22, .node [])]
theorem tree7337 : Closed state7337 := by
  apply closeTree state7337 [] cert7337
  · simp
  · decide
def state7338 := stateFrom [9, 4, 0] 25165872 524800
def cert7338 : SearchTree := .node [(10, .node [(14, .node [])]), (11, .node []), (12, .node [(17, .node [])]), (15, .node []), (17, .node [(22, .node [])]), (18, .hole 0), (19, .hole 1), (20, .hole 2), (21, .hole 3), (22, .hole 4), (25, .hole 5), (26, .hole 6), (27, .hole 7)]
theorem tree7338 : Closed state7338 := by
  apply closeTree state7338 [state7234, state7253, state7264, state7275, state7285, state7296, state7305, state7337] cert7338
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree7234
    · exact tree7253
    · exact tree7264
    · exact tree7275
    · exact tree7285
    · exact tree7296
    · exact tree7305
    · exact tree7337
  · decide
def state7383 := stateFrom [18, 10, 4, 0] 20987984 1312000
def cert7383 : SearchTree := .node [(12, .node [(16, .node [])]), (16, .node [])]
theorem tree7383 : Closed state7383 := by
  apply closeTree state7383 [] cert7383
  · simp
  · decide
def state7398 := stateFrom [26, 10, 4, 0] 20971600 67441668
def cert7398 : SearchTree := .node [(2, .node []), (18, .node [])]
theorem tree7398 : Closed state7398 := by
  apply closeTree state7398 [] cert7398
  · simp
  · decide
def state7399 := stateFrom [10, 4, 0] 20971600 263168
def cert7399 : SearchTree := .node [(11, .node []), (12, .node [(16, .node []), (18, .node [])]), (13, .node []), (18, .hole 0), (20, .node [(14, .node [])]), (26, .hole 1)]
theorem tree7399 : Closed state7399 := by
  apply closeTree state7399 [state7383, state7398] cert7399
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree7383
    · exact tree7398
  · decide
def state7496 := stateFrom [22, 11, 4, 0] 19137680 4327488
def cert7496 : SearchTree := .node [(1, .node [(15, .node [])]), (15, .node [])]
theorem tree7496 : Closed state7496 := by
  apply closeTree state7496 [] cert7496
  · simp
  · decide
def state7507 := stateFrom [23, 11, 4, 0] 19399312 8591392
def cert7507 : SearchTree := .node []
theorem tree7507 : Closed state7507 := by
  apply closeTree state7507 [] cert7507
  · simp
  · decide
end E34C.Sorted28
