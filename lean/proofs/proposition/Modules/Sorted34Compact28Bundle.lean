import Sorted34Compact26Bundle

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state16663 := stateFrom [23, 14, 1, 0] 8596238338 43010560
def cert16663 : SearchTree := .node [(10, .node []), (11, .node []), (15, .node []), (26, .node []), (27, .node []), (31, .node [])]
theorem tree16663 : Closed state16663 := by
  apply closeTree state16663 [] cert16663
  · simp
  · decide
def state16692 := stateFrom [32, 21, 25, 3, 24, 14, 1, 0] 8604628994 8306116540
def cert16692 : SearchTree := .node []
theorem tree16692 : Closed state16692 := by
  apply closeTree state16692 [] cert16692
  · simp
  · decide
def state16693 := stateFrom [21, 25, 3, 24, 14, 1, 0] 8604628994 7702136476
def cert16693 : SearchTree := .node [(8, .node [(10, .node []), (32, .node [])]), (9, .node []), (10, .node [(20, .node [(31, .node [])])]), (20, .node []), (32, .hole 0)]
theorem tree16693 : Closed state16693 := by
  apply closeTree state16693 [state16692] cert16693
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree16692
  · decide
def state16708 := stateFrom [25, 3, 24, 14, 1, 0] 8604628994 6493849100
def cert16708 : SearchTree := .node [(21, .hole 0), (33, .node [(10, .node [(20, .node [(9, .node [(31, .node [])]), (31, .node [])])]), (20, .node []), (32, .node [])])]
theorem tree16708 : Closed state16708 := by
  apply closeTree state16708 [state16693] cert16708
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree16693
  · decide
def state16712 := stateFrom [3, 24, 14, 1, 0] 8600430594 6460294156
def cert16712 : SearchTree := .node [(15, .node []), (25, .hole 0)]
theorem tree16712 : Closed state16712 := by
  apply closeTree state16712 [state16708] cert16712
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree16708
  · decide
def state16762 := stateFrom [24, 14, 1, 0] 8600430594 17843200
def cert16762 : SearchTree := .node [(3, .hole 0), (15, .node []), (19, .node []), (25, .node [(26, .node [(21, .node [(10, .node [])])])]), (26, .node []), (27, .node [])]
theorem tree16762 : Closed state16762 := by
  apply closeTree state16762 [state16712] cert16762
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree16712
  · decide
def state16803 := stateFrom [12, 25, 14, 1, 0] 12903785478 47208960
def cert16803 : SearchTree := .node []
theorem tree16803 : Closed state16803 := by
  apply closeTree state16803 [] cert16803
  · simp
  · decide
def state16817 := stateFrom [15, 25, 14, 1, 0] 8608818178 43567616
def cert16817 : SearchTree := .node [(27, .node [])]
theorem tree16817 : Closed state16817 := by
  apply closeTree state16817 [] cert16817
  · simp
  · decide
def state16832 := stateFrom [26, 25, 14, 1, 0] 8613016578 110119680
def cert16832 : SearchTree := .node [(27, .node [])]
theorem tree16832 : Closed state16832 := by
  apply closeTree state16832 [] cert16832
  · simp
  · decide
def state16834 := stateFrom [27, 25, 14, 1, 0] 12903785478 244337536
def cert16834 : SearchTree := .node []
theorem tree16834 : Closed state16834 := by
  apply closeTree state16834 [] cert16834
  · simp
  · decide
def state16838 := stateFrom [25, 14, 1, 0] 8608818178 43010560
def cert16838 : SearchTree := .node [(4, .node [(26, .node [(10, .node [(32, .node [])]), (21, .node [(9, .node [])]), (33, .node [(32, .node [])])])]), (12, .hole 0), (15, .hole 1), (26, .hole 2), (27, .hole 3)]
theorem tree16838 : Closed state16838 := by
  apply closeTree state16838 [state16803, state16817, state16832, state16834] cert16838
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree16803
    · exact tree16817
    · exact tree16832
    · exact tree16834
  · decide
def state16882 := stateFrom [26, 14, 1, 0] 8625594882 72372480
def cert16882 : SearchTree := .node [(3, .node [(27, .node [])]), (5, .node []), (15, .node []), (20, .node []), (23, .node []), (27, .node []), (31, .node [])]
theorem tree16882 : Closed state16882 := by
  apply closeTree state16882 [] cert16882
  · simp
  · decide
def state16945 := stateFrom [28, 14, 1, 0] 8726257794 269500480
def cert16945 : SearchTree := .node [(4, .node []), (6, .node []), (9, .node []), (11, .node []), (15, .node []), (18, .node []), (29, .node [])]
theorem tree16945 : Closed state16945 := by
  apply closeTree state16945 [] cert16945
  · simp
  · decide
def state16978 := stateFrom [29, 14, 1, 0] 8860475458 538492960
def cert16978 : SearchTree := .node [(8, .node []), (16, .node []), (27, .node [])]
theorem tree16978 : Closed state16978 := by
  apply closeTree state16978 [] cert16978
  · simp
  · decide
def state16995 := stateFrom [30, 14, 1, 0] 9128910882 1075134480
def cert16995 : SearchTree := .node [(9, .node []), (27, .node []), (31, .node [])]
theorem tree16995 : Closed state16995 := by
  apply closeTree state16995 [] cert16995
  · simp
  · decide
def state17041 := stateFrom [12, 31, 14, 1, 0] 13961306134 2161268744
def cert17041 : SearchTree := .node []
theorem tree17041 : Closed state17041 := by
  apply closeTree state17041 [] cert17041
  · simp
  · decide
def state17046 := stateFrom [15, 31, 14, 1, 0] 9666109458 2149236744
def cert17046 : SearchTree := .node []
theorem tree17046 : Closed state17046 := by
  apply closeTree state17046 [] cert17046
  · simp
  · decide
def state17068 := stateFrom [18, 31, 14, 1, 0] 9665781778 2149007368
def cert17068 : SearchTree := .node [(27, .node [(4, .node [(29, .node [])]), (21, .node [])])]
theorem tree17068 : Closed state17068 := by
  apply closeTree state17068 [] cert17068
  · simp
  · decide
def state17072 := stateFrom [23, 31, 14, 1, 0] 9766445842 2161268744
def cert17072 : SearchTree := .node []
theorem tree17072 : Closed state17072 := by
  apply closeTree state17072 [] cert17072
  · simp
  · decide
def state17081 := stateFrom [26, 31, 14, 1, 0] 10206851122 2249343752
def cert17081 : SearchTree := .node [(27, .node [])]
theorem tree17081 : Closed state17081 := by
  apply closeTree state17081 [] cert17081
  · simp
  · decide
def state17084 := stateFrom [27, 31, 14, 1, 0] 9665781778 2350006664
def cert17084 : SearchTree := .node []
theorem tree17084 : Closed state17084 := by
  apply closeTree state17084 [] cert17084
  · simp
  · decide
def state17085 := stateFrom [29, 31, 14, 1, 0] 13961306134 2953986152
def cert17085 : SearchTree := .node []
theorem tree17085 : Closed state17085 := by
  apply closeTree state17085 [] cert17085
  · simp
  · decide
def state17086 := stateFrom [32, 31, 14, 1, 0] 9666109458 6443646988
def cert17086 : SearchTree := .node []
theorem tree17086 : Closed state17086 := by
  apply closeTree state17086 [] cert17086
  · simp
  · decide
def state17087 := stateFrom [31, 14, 1, 0] 9665781778 2148679688
def cert17087 : SearchTree := .node [(6, .node []), (9, .node [(10, .node [])]), (10, .node [(18, .node [(4, .node [(12, .node [])]), (21, .node [])])]), (12, .hole 0), (15, .hole 1), (18, .hole 2), (23, .hole 3), (26, .hole 4), (27, .hole 5), (29, .hole 6), (32, .hole 7)]
theorem tree17087 : Closed state17087 := by
  apply closeTree state17087 [state17041, state17046, state17068, state17072, state17081, state17084, state17085, state17086] cert17087
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree17041
    · exact tree17046
    · exact tree17068
    · exact tree17072
    · exact tree17081
    · exact tree17084
    · exact tree17085
    · exact tree17086
  · decide
def state17127 := stateFrom [32, 14, 1, 0] 10739523594 4296359940
def cert17127 : SearchTree := .node [(6, .node []), (11, .node []), (15, .node []), (17, .node []), (19, .node []), (27, .node []), (29, .node [])]
theorem tree17127 : Closed state17127 := by
  apply closeTree state17127 [] cert17127
  · simp
  · decide
def state17128 := stateFrom [14, 1, 0] 8592039938 1064960
def cert17128 : SearchTree := .node [(16, .node [(3, .node []), (17, .node []), (29, .node []), (31, .node [])]), (17, .hole 0), (18, .hole 1), (19, .hole 2), (20, .hole 3), (22, .hole 4), (23, .hole 5), (24, .hole 6), (25, .hole 7), (26, .hole 8), (28, .hole 9), (29, .hole 10), (30, .hole 11), (31, .hole 12), (32, .hole 13)]
theorem tree17128 : Closed state17128 := by
  apply closeTree state17128 [state16402, state16476, state16511, state16534, state16625, state16663, state16762, state16838, state16882, state16945, state16978, state16995, state17087, state17127] cert17128
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree16402
    · exact tree16476
    · exact tree16511
    · exact tree16534
    · exact tree16625
    · exact tree16663
    · exact tree16762
    · exact tree16838
    · exact tree16882
    · exact tree16945
    · exact tree16978
    · exact tree16995
    · exact tree17087
    · exact tree17127
  · decide
def state17198 := stateFrom [18, 15, 1, 0] 8591130626 2148368392
def cert17198 : SearchTree := .node [(4, .node []), (16, .node []), (19, .node [(32, .node [])]), (29, .node []), (32, .node [])]
theorem tree17198 : Closed state17198 := by
  apply closeTree state17198 [] cert17198
  · simp
  · decide
def state17233 := stateFrom [19, 15, 1, 0] 8591327234 1074298896
def cert17233 : SearchTree := .node [(3, .node []), (5, .node []), (13, .node []), (29, .node []), (31, .node []), (32, .node [])]
theorem tree17233 : Closed state17233 := by
  apply closeTree state17233 [] cert17233
  · simp
  · decide
end E34C.Sorted34

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state17342 := stateFrom [17, 21, 15, 1, 0] 13959708694 271556672
def cert17342 : SearchTree := .node [(19, .node [(4, .node [(6, .node [])]), (30, .node []), (32, .node [(12, .node [])])])]
theorem tree17342 : Closed state17342 := by
  apply closeTree state17342 [] cert17342
  · simp
  · decide
def state17347 := stateFrom [18, 21, 15, 1, 0] 10738483210 271556672
def cert17347 : SearchTree := .node []
theorem tree17347 : Closed state17347 := by
  apply closeTree state17347 [] cert17347
  · simp
  · decide
def state17353 := stateFrom [19, 21, 15, 1, 0] 13959708694 271425600
def cert17353 : SearchTree := .node []
theorem tree17353 : Closed state17353 := by
  apply closeTree state17353 [] cert17353
  · simp
  · decide
def state17388 := stateFrom [29, 22, 21, 15, 1, 0] 8792326530 812167264
def cert17388 : SearchTree := .node [(26, .node [(6, .node [(19, .node [])]), (19, .node [])]), (33, .node [(6, .node [(19, .node [])]), (19, .node [])])]
theorem tree17388 : Closed state17388 := by
  apply closeTree state17388 [] cert17388
  · simp
  · decide
def state17391 := stateFrom [22, 21, 15, 1, 0] 8725217410 275296320
def cert17391 : SearchTree := .node [(29, .hole 0)]
theorem tree17391 : Closed state17391 := by
  apply closeTree state17391 [state17388] cert17391
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree17388
  · decide
def state17394 := stateFrom [23, 21, 15, 1, 0] 12953075974 283686976
def cert17394 : SearchTree := .node []
theorem tree17394 : Closed state17394 := by
  apply closeTree state17394 [] cert17394
  · simp
  · decide
def state17398 := stateFrom [29, 21, 15, 1, 0] 8658108674 807968864
def cert17398 : SearchTree := .node []
theorem tree17398 : Closed state17398 := by
  apply closeTree state17398 [] cert17398
  · simp
  · decide
def state17400 := stateFrom [31, 21, 15, 1, 0] 8608105474 3492323416
def cert17400 : SearchTree := .node []
theorem tree17400 : Closed state17400 := by
  apply closeTree state17400 [] cert17400
  · simp
  · decide
def state17401 := stateFrom [32, 21, 15, 1, 0] 8599521282 6713548876
def cert17401 : SearchTree := .node []
theorem tree17401 : Closed state17401 := by
  apply closeTree state17401 [] cert17401
  · simp
  · decide
def state17402 := stateFrom [21, 15, 1, 0] 8590999554 271097920
def cert17402 : SearchTree := .node [(3, .node []), (4, .node []), (5, .node []), (7, .node [(29, .node [])]), (10, .node []), (13, .node []), (16, .node []), (17, .hole 0), (18, .hole 1), (19, .hole 2), (22, .hole 3), (23, .hole 4), (29, .hole 5), (31, .hole 6), (32, .hole 7)]
theorem tree17402 : Closed state17402 := by
  apply closeTree state17402 [state17342, state17347, state17353, state17391, state17394, state17398, state17400, state17401] cert17402
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree17342
    · exact tree17347
    · exact tree17353
    · exact tree17391
    · exact tree17394
    · exact tree17398
    · exact tree17400
    · exact tree17401
  · decide
def state17464 := stateFrom [23, 15, 1, 0] 8595197954 76056832
def cert17464 : SearchTree := .node [(3, .node []), (9, .node []), (16, .node []), (19, .node []), (24, .node [])]
theorem tree17464 : Closed state17464 := by
  apply closeTree state17464 [] cert17464
  · simp
  · decide
def state17515 := stateFrom [24, 15, 1, 0] 8599390210 50890240
def cert17515 : SearchTree := .node [(3, .node [(4, .node [])]), (4, .node []), (10, .node []), (13, .node []), (26, .node [])]
theorem tree17515 : Closed state17515 := by
  apply closeTree state17515 [] cert17515
  · simp
  · decide
def state17548 := stateFrom [26, 15, 1, 0] 8624554498 76056832
def cert17548 : SearchTree := .node [(6, .node [(16, .node [])]), (16, .node []), (24, .node [])]
theorem tree17548 : Closed state17548 := by
  apply closeTree state17548 [] cert17548
  · simp
  · decide
def state17601 := stateFrom [27, 15, 1, 0] 8658108674 138973312
def cert17601 : SearchTree := .node [(7, .node [(28, .node [])]), (13, .node []), (16, .node []), (19, .node []), (28, .node []), (29, .node [])]
theorem tree17601 : Closed state17601 := by
  apply closeTree state17601 [] cert17601
  · simp
  · decide
def state17625 := stateFrom [28, 15, 1, 0] 8725217410 271097920
def cert17625 : SearchTree := .node [(16, .node []), (23, .node []), (29, .node [])]
theorem tree17625 : Closed state17625 := by
  apply closeTree state17625 [] cert17625
  · simp
  · decide
def state17674 := stateFrom [30, 15, 1, 0] 9127870498 1074298896
def cert17674 : SearchTree := .node [(10, .node [(16, .node [(28, .node [(8, .node []), (23, .node [])])])]), (16, .node []), (24, .node []), (31, .node [])]
theorem tree17674 : Closed state17674 := by
  apply closeTree state17674 [] cert17674
  · simp
  · decide
def state17700 := stateFrom [31, 15, 1, 0] 9664741394 2148368392
def cert17700 : SearchTree := .node [(11, .node []), (17, .node []), (29, .node []), (32, .node [])]
theorem tree17700 : Closed state17700 := by
  apply closeTree state17700 [] cert17700
  · simp
  · decide
def state17759 := stateFrom [18, 32, 15, 1, 0] 10738483210 4295983108
def cert17759 : SearchTree := .node [(19, .node [(3, .node [])])]
theorem tree17759 : Closed state17759 := by
  apply closeTree state17759 [] cert17759
  · simp
  · decide
def state17765 := stateFrom [19, 32, 15, 1, 0] 11814330394 4295983108
def cert17765 : SearchTree := .node []
theorem tree17765 : Closed state17765 := by
  apply closeTree state17765 [] cert17765
  · simp
  · decide
def state17769 := stateFrom [24, 32, 15, 1, 0] 10839147274 4320824324
def cert17769 : SearchTree := .node []
theorem tree17769 : Closed state17769 := by
  apply closeTree state17769 [] cert17769
  · simp
  · decide
def state17771 := stateFrom [26, 32, 15, 1, 0] 11015309386 4396319492
def cert17771 : SearchTree := .node []
theorem tree17771 : Closed state17771 := by
  apply closeTree state17771 [] cert17771
  · simp
  · decide
def state17774 := stateFrom [29, 32, 15, 1, 0] 10738483210 5100961892
def cert17774 : SearchTree := .node []
theorem tree17774 : Closed state17774 := by
  apply closeTree state17774 [] cert17774
  · simp
  · decide
def state17775 := stateFrom [32, 15, 1, 0] 10738483210 4295655428
def cert17775 : SearchTree := .node [(7, .node []), (9, .node []), (12, .node [(18, .node [(3, .node [(23, .node [])]), (20, .node [(23, .node [])])])]), (18, .hole 0), (19, .hole 1), (24, .hole 2), (26, .hole 3), (29, .hole 4)]
theorem tree17775 : Closed state17775 := by
  apply closeTree state17775 [state17759, state17765, state17769, state17771, state17774] cert17775
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree17759
    · exact tree17765
    · exact tree17769
    · exact tree17771
    · exact tree17774
  · decide
def state17776 := stateFrom [15, 1, 0] 8590999554 557056
def cert17776 : SearchTree := .node [(17, .node [(3, .node []), (29, .node []), (31, .node [])]), (18, .hole 0), (19, .hole 1), (21, .hole 2), (22, .node [(9, .node []), (16, .node []), (23, .node [])]), (23, .hole 3), (24, .hole 4), (26, .hole 5), (27, .hole 6), (28, .hole 7), (30, .hole 8), (31, .hole 9), (32, .hole 10)]
theorem tree17776 : Closed state17776 := by
  apply closeTree state17776 [state17198, state17233, state17402, state17464, state17515, state17548, state17601, state17625, state17674, state17700, state17775] cert17776
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree17198
    · exact tree17233
    · exact tree17402
    · exact tree17464
    · exact tree17515
    · exact tree17548
    · exact tree17601
    · exact tree17625
    · exact tree17674
    · exact tree17700
    · exact tree17775
  · decide
def state17880 := stateFrom [17, 20, 16, 1, 0] 10737975306 1075265552
def cert17880 : SearchTree := .node [(18, .node [])]
theorem tree17880 : Closed state17880 := by
  apply closeTree state17880 [] cert17880
  · simp
  · decide
def state17897 := stateFrom [21, 20, 16, 1, 0] 9127362594 1077239824
def cert17897 : SearchTree := .node [(26, .node [])]
theorem tree17897 : Closed state17897 := by
  apply closeTree state17897 [] cert17897
  · simp
  · decide
def state17900 := stateFrom [22, 20, 16, 1, 0] 13153894470 1081438224
def cert17900 : SearchTree := .node []
theorem tree17900 : Closed state17900 := by
  apply closeTree state17900 [] cert17900
  · simp
  · decide
def state17902 := stateFrom [23, 20, 16, 1, 0] 10872193162 1087723536
def cert17902 : SearchTree := .node []
theorem tree17902 : Closed state17902 := by
  apply closeTree state17902 [] cert17902
  · simp
  · decide
def state17904 := stateFrom [26, 20, 16, 1, 0] 8875705410 1175798544
def cert17904 : SearchTree := .node []
theorem tree17904 : Closed state17904 := by
  apply closeTree state17904 [] cert17904
  · simp
  · decide
def state17906 := stateFrom [28, 20, 16, 1, 0] 8661799170 1477787856
def cert17906 : SearchTree := .node []
theorem tree17906 : Closed state17906 := by
  apply closeTree state17906 [] cert17906
  · simp
  · decide
def state17908 := stateFrom [31, 20, 16, 1, 0] 8598882306 3222618136
def cert17908 : SearchTree := .node []
theorem tree17908 : Closed state17908 := by
  apply closeTree state17908 [] cert17908
  · simp
  · decide
def state17909 := stateFrom [20, 16, 1, 0] 8590491650 1075134480
def cert17909 : SearchTree := .node [(3, .node []), (5, .node [(31, .node [])]), (9, .node []), (11, .node []), (13, .node []), (14, .node []), (17, .hole 0), (18, .node []), (21, .hole 1), (22, .hole 2), (23, .hole 3), (26, .hole 4), (28, .hole 5), (31, .hole 6)]
theorem tree17909 : Closed state17909 := by
  apply closeTree state17909 [state17880, state17897, state17900, state17902, state17904, state17906, state17908] cert17909
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree17880
    · exact tree17897
    · exact tree17900
    · exact tree17902
    · exact tree17904
    · exact tree17906
    · exact tree17908
  · decide
def state17952 := stateFrom [7, 21, 16, 1, 0] 8625111554 941957344
def cert17952 : SearchTree := .node [(31, .node [])]
theorem tree17952 : Closed state17952 := by
  apply closeTree state17952 [] cert17952
  · simp
  · decide
def state17966 := stateFrom [18, 21, 16, 1, 0] 15034007566 539435040
def cert17966 : SearchTree := .node []
theorem tree17966 : Closed state17966 := by
  apply closeTree state17966 [] cert17966
  · simp
  · decide
def state17971 := stateFrom [22, 21, 16, 1, 0] 8859992130 543502368
def cert17971 : SearchTree := .node []
theorem tree17971 : Closed state17971 := by
  apply closeTree state17971 [] cert17971
  · simp
  · decide
def state17986 := stateFrom [30, 21, 16, 1, 0] 8625111554 1613045808
def cert17986 : SearchTree := .node [(31, .node [(24, .node [])])]
theorem tree17986 : Closed state17986 := by
  apply closeTree state17986 [] cert17986
  · simp
  · decide
def state17987 := stateFrom [31, 21, 16, 1, 0] 8608334850 3760529464
def cert17987 : SearchTree := .node []
theorem tree17987 : Closed state17987 := by
  apply closeTree state17987 [] cert17987
  · simp
  · decide
end E34C.Sorted34
