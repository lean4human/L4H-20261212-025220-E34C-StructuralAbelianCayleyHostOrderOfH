import Sorted28Compact8Bundle

namespace E34C.Sorted28
set_option maxRecDepth 10000
def state7547 := stateFrom [25, 11, 4, 0] 18874512 33703944
def cert7547 : SearchTree := .node [(1, .node []), (15, .node []), (18, .node [])]
theorem tree7547 : Closed state7547 := by
  apply closeTree state7547 [] cert7547
  · simp
  · decide
def state7559 := stateFrom [26, 11, 4, 0] 23068880 67282948
def cert7559 : SearchTree := .node []
theorem tree7559 : Closed state7559 := by
  apply closeTree state7559 [] cert7559
  · simp
  · decide
def state7570 := stateFrom [27, 11, 4, 0] 27263152 134420482
def cert7570 : SearchTree := .node []
theorem tree7570 : Closed state7570 := by
  apply closeTree state7570 [] cert7570
  · simp
  · decide
def state7571 := stateFrom [11, 4, 0] 18874512 133120
def cert7571 : SearchTree := .node [(12, .node [(19, .node [])]), (13, .node []), (14, .node []), (17, .node []), (19, .node []), (20, .node [(27, .node [])]), (22, .hole 0), (23, .hole 1), (25, .hole 2), (26, .hole 3), (27, .hole 4)]
theorem tree7571 : Closed state7571 := by
  apply closeTree state7571 [state7496, state7507, state7547, state7559, state7570] cert7571
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree7496
    · exact tree7507
    · exact tree7547
    · exact tree7559
    · exact tree7570
  · decide
def state7608 := stateFrom [26, 12, 4, 0] 22020432 67194884
def cert7608 : SearchTree := .node [(2, .node []), (16, .node []), (18, .node [])]
theorem tree7608 : Closed state7608 := by
  apply closeTree state7608 [] cert7608
  · simp
  · decide
def state7609 := stateFrom [12, 4, 0] 17826064 69632
def cert7609 : SearchTree := .node [(13, .node [(21, .node [])]), (14, .node []), (18, .node [(10, .node []), (16, .node []), (26, .node [])]), (26, .hole 0)]
theorem tree7609 : Closed state7609 := by
  apply closeTree state7609 [state7608] cert7609
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree7608
  · decide
def state7676 := stateFrom [21, 13, 4, 0] 17435152 3187072
def cert7676 : SearchTree := .node []
theorem tree7676 : Closed state7676 := by
  apply closeTree state7676 [] cert7676
  · simp
  · decide
def state7701 := stateFrom [23, 13, 4, 0] 17302032 8692768
def cert7701 : SearchTree := .node [(14, .node []), (17, .node []), (22, .node []), (27, .node [])]
theorem tree7701 : Closed state7701 := by
  apply closeTree state7701 [] cert7701
  · simp
  · decide
def state7712 := stateFrom [25, 13, 4, 0] 19399312 33665032
def cert7712 : SearchTree := .node []
theorem tree7712 : Closed state7712 := by
  apply closeTree state7712 [] cert7712
  · simp
  · decide
def state7734 := stateFrom [26, 13, 4, 0] 21496400 67149828
def cert7734 : SearchTree := .node [(7, .node []), (17, .node [])]
theorem tree7734 : Closed state7734 := by
  apply closeTree state7734 [] cert7734
  · simp
  · decide
def state7778 := stateFrom [24, 22, 18, 27, 13, 4, 0] 25690672 240577870
def cert7778 : SearchTree := .node [(1, .node [(15, .node [(10, .node [])])]), (15, .node []), (20, .node [])]
theorem tree7778 : Closed state7778 := by
  apply closeTree state7778 [] cert7778
  · simp
  · decide
def state7779 := stateFrom [22, 18, 27, 13, 4, 0] 25690672 138732610
def cert7779 : SearchTree := .node [(5, .node [(1, .node []), (10, .node [])]), (19, .node [(10, .node []), (15, .node [])]), (24, .hole 0)]
theorem tree7779 : Closed state7779 := by
  apply closeTree state7779 [state7778] cert7779
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree7778
  · decide
def state7780 := stateFrom [18, 27, 13, 4, 0] 25690672 134538242
def cert7780 : SearchTree := .node [(22, .hole 0)]
theorem tree7780 : Closed state7780 := by
  apply closeTree state7780 [state7779] cert7780
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree7779
  · decide
def state7785 := stateFrom [27, 13, 4, 0] 25690672 134275074
def cert7785 : SearchTree := .node [(3, .node []), (17, .node []), (18, .hole 0), (22, .node [])]
theorem tree7785 : Closed state7785 := by
  apply closeTree state7785 [state7780] cert7785
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree7780
  · decide
def state7786 := stateFrom [13, 4, 0] 17302032 40960
def cert7786 : SearchTree := .node [(14, .node []), (15, .node []), (18, .node [(17, .node []), (22, .node []), (27, .node [])]), (20, .node [(1, .node [])]), (21, .hole 0), (23, .hole 1), (25, .hole 2), (26, .hole 3), (27, .hole 4)]
theorem tree7786 : Closed state7786 := by
  apply closeTree state7786 [state7676, state7701, state7712, state7734, state7785] cert7786
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree7676
    · exact tree7701
    · exact tree7712
    · exact tree7734
    · exact tree7785
  · decide
def state7824 := stateFrom [18, 4, 0] 16793616 263168
def cert7824 : SearchTree := .node [(20, .node [(6, .node [])]), (26, .node [(2, .node []), (12, .node [])])]
theorem tree7824 : Closed state7824 := by
  apply closeTree state7824 [] cert7824
  · simp
  · decide
def state7833 := stateFrom [20, 4, 0] 16846864 1048832
def cert7833 : SearchTree := .node [(22, .node [(6, .node [])])]
theorem tree7833 : Closed state7833 := by
  apply closeTree state7833 [] cert7833
  · simp
  · decide
def state7834 := stateFrom [22, 4, 0] 17040400 4194368
def cert7834 : SearchTree := .node []
theorem tree7834 : Closed state7834 := by
  apply closeTree state7834 [] cert7834
  · simp
  · decide
def state7835 := stateFrom [26, 4, 0] 20971600 67108868
def cert7835 : SearchTree := .node []
theorem tree7835 : Closed state7835 := by
  apply closeTree state7835 [] cert7835
  · simp
  · decide
def state7836 := stateFrom [4, 0] 16777232 0
def cert7836 : SearchTree := .node [(1, .hole 0), (3, .hole 1), (5, .hole 2), (6, .hole 3), (7, .hole 4), (8, .hole 5), (9, .hole 6), (10, .hole 7), (11, .hole 8), (12, .hole 9), (13, .hole 10), (14, .node [(20, .node [(2, .node [])]), (22, .node [(12, .node []), (26, .node [])]), (26, .node [(20, .node [])])]), (18, .hole 11), (20, .hole 12), (22, .hole 13), (26, .hole 14)]
theorem tree7836 : Closed state7836 := by
  apply closeTree state7836 [state6065, state6363, state6641, state6764, state6997, state7152, state7338, state7399, state7571, state7609, state7786, state7824, state7833, state7834, state7835] cert7836
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree6065
    · exact tree6363
    · exact tree6641
    · exact tree6764
    · exact tree6997
    · exact tree7152
    · exact tree7338
    · exact tree7399
    · exact tree7571
    · exact tree7609
    · exact tree7786
    · exact tree7824
    · exact tree7833
    · exact tree7834
    · exact tree7835
  · decide
def state7900 := stateFrom [10, 1, 7, 0] 39846088 135005698
def cert7900 : SearchTree := .node [(23, .node [])]
theorem tree7900 : Closed state7900 := by
  apply closeTree state7900 [] cert7900
  · simp
  · decide
def state7911 := stateFrom [11, 1, 7, 0] 23068880 134614018
def cert7911 : SearchTree := .node [(25, .node [])]
theorem tree7911 : Closed state7911 := by
  apply closeTree state7911 [] cert7911
  · simp
  · decide
def state7939 := stateFrom [13, 1, 7, 0] 6291648 134328322
def cert7939 : SearchTree := .node [(8, .node []), (20, .node [])]
theorem tree7939 : Closed state7939 := by
  apply closeTree state7939 [] cert7939
  · simp
  · decide
def state7966 := stateFrom [14, 1, 7, 0] 6291648 134275074
def cert7966 : SearchTree := .node [(8, .node []), (20, .node []), (23, .node [])]
theorem tree7966 : Closed state7966 := by
  apply closeTree state7966 [] cert7966
  · simp
  · decide
def state7981 := stateFrom [15, 1, 7, 0] 7340480 134275074
def cert7981 : SearchTree := .node [(9, .node []), (23, .node [])]
theorem tree7981 : Closed state7981 := by
  apply closeTree state7981 [] cert7981
  · simp
  · decide
def state7996 := stateFrom [16, 1, 7, 0] 6816448 134328322
def cert7996 : SearchTree := .node [(10, .node []), (23, .node [])]
theorem tree7996 : Closed state7996 := by
  apply closeTree state7996 [] cert7996
  · simp
  · decide
def state8007 := stateFrom [17, 1, 7, 0] 6554816 134420482
def cert8007 : SearchTree := .node []
theorem tree8007 : Closed state8007 := by
  apply closeTree state8007 [] cert8007
  · simp
  · decide
def state8016 := stateFrom [19, 1, 7, 0] 6361280 135005698
def cert8016 : SearchTree := .node []
theorem tree8016 : Closed state8016 := by
  apply closeTree state8016 [] cert8016
  · simp
  · decide
def state8026 := stateFrom [20, 1, 7, 0] 6332608 135791362
def cert8026 : SearchTree := .node []
theorem tree8026 : Closed state8026 := by
  apply closeTree state8026 [] cert8026
  · simp
  · decide
def state8034 := stateFrom [24, 1, 7, 0] 6424768 159383602
def cert8034 : SearchTree := .node []
theorem tree8034 : Closed state8034 := by
  apply closeTree state8034 [] cert8034
  · simp
  · decide
def state8048 := stateFrom [25, 1, 7, 0] 6554816 184549402
def cert8048 : SearchTree := .node [(11, .node [])]
theorem tree8048 : Closed state8048 := by
  apply closeTree state8048 [] cert8048
  · simp
  · decide
def state8057 := stateFrom [26, 1, 7, 0] 6816448 234881038
def cert8057 : SearchTree := .node []
theorem tree8057 : Closed state8057 := by
  apply closeTree state8057 [] cert8057
  · simp
  · decide
def state8067 := stateFrom [27, 1, 7, 0] 7340480 201326598
def cert8067 : SearchTree := .node []
theorem tree8067 : Closed state8067 := by
  apply closeTree state8067 [] cert8067
  · simp
  · decide
def state8068 := stateFrom [1, 7, 0] 6291648 134217730
def cert8068 : SearchTree := .node [(2, .node [(8, .node []), (24, .node [])]), (3, .node []), (5, .node []), (9, .node [(15, .node [])]), (10, .hole 0), (11, .hole 1), (12, .node []), (13, .hole 2), (14, .hole 3), (15, .hole 4), (16, .hole 5), (17, .hole 6), (19, .hole 7), (20, .hole 8), (24, .hole 9), (25, .hole 10), (26, .hole 11), (27, .hole 12)]
theorem tree8068 : Closed state8068 := by
  apply closeTree state8068 [state7900, state7911, state7939, state7966, state7981, state7996, state8007, state8016, state8026, state8034, state8048, state8057, state8067] cert8068
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree7900
    · exact tree7911
    · exact tree7939
    · exact tree7966
    · exact tree7981
    · exact tree7996
    · exact tree8007
    · exact tree8016
    · exact tree8026
    · exact tree8034
    · exact tree8048
    · exact tree8057
    · exact tree8067
  · decide
def state8142 := stateFrom [11, 2, 7, 0] 27263152 67766788
def cert8142 : SearchTree := .node [(16, .node [])]
theorem tree8142 : Closed state8142 := by
  apply closeTree state8142 [] cert8142
  · simp
  · decide
def state8162 := stateFrom [12, 2, 7, 0] 10485920 67441668
def cert8162 : SearchTree := .node [(9, .node []), (17, .node []), (19, .node []), (25, .node [])]
theorem tree8162 : Closed state8162 := by
  apply closeTree state8162 [] cert8162
  · simp
  · decide
def state8171 := stateFrom [13, 2, 7, 0] 14680288 67282948
def cert8171 : SearchTree := .node []
theorem tree8171 : Closed state8171 := by
  apply closeTree state8171 [] cert8171
  · simp
  · decide
end E34C.Sorted28

namespace E34C.Sorted28
set_option maxRecDepth 10000
def state8201 := stateFrom [14, 2, 7, 0] 10485920 67194884
def cert8201 : SearchTree := .node [(8, .node []), (9, .node []), (19, .node []), (22, .node []), (25, .node [])]
theorem tree8201 : Closed state8201 := by
  apply closeTree state8201 [] cert8201
  · simp
  · decide
def state8217 := stateFrom [15, 2, 7, 0] 11534752 67149828
def cert8217 : SearchTree := .node [(10, .node []), (22, .node [])]
theorem tree8217 : Closed state8217 := by
  apply closeTree state8217 [] cert8217
  · simp
  · decide
def state8230 := stateFrom [16, 2, 7, 0] 11010720 67194884
def cert8230 : SearchTree := .node [(11, .node []), (25, .node [])]
theorem tree8230 : Closed state8230 := by
  apply closeTree state8230 [] cert8230
  · simp
  · decide
def state8240 := stateFrom [17, 2, 7, 0] 10749088 67282948
def cert8240 : SearchTree := .node [(27, .node [])]
theorem tree8240 : Closed state8240 := by
  apply closeTree state8240 [] cert8240
  · simp
  · decide
def state8252 := stateFrom [18, 2, 7, 0] 10619040 67441668
def cert8252 : SearchTree := .node [(13, .node []), (25, .node [])]
theorem tree8252 : Closed state8252 := by
  apply closeTree state8252 [] cert8252
  · simp
  · decide
def state8262 := stateFrom [19, 2, 7, 0] 10555552 67766788
def cert8262 : SearchTree := .node []
theorem tree8262 : Closed state8262 := by
  apply closeTree state8262 [] cert8262
  · simp
  · decide
def state8275 := stateFrom [20, 2, 7, 0] 10526880 68420868
def cert8275 : SearchTree := .node [(17, .node []), (25, .node [])]
theorem tree8275 : Closed state8275 := by
  apply closeTree state8275 [] cert8275
  · simp
  · decide
def state8288 := stateFrom [22, 2, 7, 0] 10526880 72352068
def cert8288 : SearchTree := .node [(9, .node []), (17, .node [])]
theorem tree8288 : Closed state8288 := by
  apply closeTree state8288 [] cert8288
  · simp
  · decide
def state8297 := stateFrom [24, 2, 7, 0] 10619040 88080468
def cert8297 : SearchTree := .node [(19, .node [])]
theorem tree8297 : Closed state8297 := by
  apply closeTree state8297 [] cert8297
  · simp
  · decide
def state8306 := stateFrom [26, 2, 7, 0] 11010720 83886100
def cert8306 : SearchTree := .node []
theorem tree8306 : Closed state8306 := by
  apply closeTree state8306 [] cert8306
  · simp
  · decide
def state8316 := stateFrom [27, 2, 7, 0] 11534752 234881038
def cert8316 : SearchTree := .node []
theorem tree8316 : Closed state8316 := by
  apply closeTree state8316 [] cert8316
  · simp
  · decide
def state8317 := stateFrom [2, 7, 0] 10485920 67108868
def cert8317 : SearchTree := .node [(3, .node []), (4, .node [(9, .node []), (27, .node [])]), (6, .node []), (8, .node [(9, .node [])]), (10, .node []), (11, .hole 0), (12, .hole 1), (13, .hole 2), (14, .hole 3), (15, .hole 4), (16, .hole 5), (17, .hole 6), (18, .hole 7), (19, .hole 8), (20, .hole 9), (22, .hole 10), (24, .hole 11), (26, .hole 12), (27, .hole 13)]
theorem tree8317 : Closed state8317 := by
  apply closeTree state8317 [state8142, state8162, state8171, state8201, state8217, state8230, state8240, state8252, state8262, state8275, state8288, state8297, state8306, state8316] cert8317
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree8142
    · exact tree8162
    · exact tree8171
    · exact tree8201
    · exact tree8217
    · exact tree8230
    · exact tree8240
    · exact tree8252
    · exact tree8262
    · exact tree8275
    · exact tree8288
    · exact tree8297
    · exact tree8306
    · exact tree8316
  · decide
def state8397 := stateFrom [11, 3, 7, 0] 18874512 34736392
def cert8397 : SearchTree := .node [(10, .node []), (15, .node [(27, .node [(12, .node []), (16, .node [])])]), (18, .node []), (27, .node [])]
theorem tree8397 : Closed state8397 := by
  apply closeTree state8397 [] cert8397
  · simp
  · decide
def state8419 := stateFrom [13, 3, 7, 0] 23068880 33858568
def cert8419 : SearchTree := .node [(17, .node [])]
theorem tree8419 : Closed state8419 := by
  apply closeTree state8419 [] cert8419
  · simp
  · decide
def state8443 := stateFrom [14, 3, 7, 0] 18874512 33703944
def cert8443 : SearchTree := .node [(10, .node []), (18, .node []), (27, .node [])]
theorem tree8443 : Closed state8443 := by
  apply closeTree state8443 [] cert8443
  · simp
  · decide
def state8452 := stateFrom [15, 3, 7, 0] 19923344 33665032
def cert8452 : SearchTree := .node [(23, .node [])]
theorem tree8452 : Closed state8452 := by
  apply closeTree state8452 [] cert8452
  · simp
  · decide
def state8461 := stateFrom [16, 3, 7, 0] 19399312 33665032
def cert8461 : SearchTree := .node []
theorem tree8461 : Closed state8461 := by
  apply closeTree state8461 [] cert8461
  · simp
  · decide
def state8474 := stateFrom [17, 3, 7, 0] 19137680 33703944
def cert8474 : SearchTree := .node [(13, .node []), (27, .node [])]
theorem tree8474 : Closed state8474 := by
  apply closeTree state8474 [] cert8474
  · simp
  · decide
def state8484 := stateFrom [18, 3, 7, 0] 19007632 33858568
def cert8484 : SearchTree := .node []
theorem tree8484 : Closed state8484 := by
  apply closeTree state8484 [] cert8484
  · simp
  · decide
def state8493 := stateFrom [20, 3, 7, 0] 18915472 34736392
def cert8493 : SearchTree := .node [(27, .node [])]
theorem tree8493 : Closed state8493 := by
  apply closeTree state8493 [] cert8493
  · simp
  · decide
def state8503 := stateFrom [22, 3, 7, 0] 18915472 38273608
def cert8503 : SearchTree := .node []
theorem tree8503 : Closed state8503 := by
  apply closeTree state8503 [] cert8503
  · simp
  · decide
def state8512 := stateFrom [23, 3, 7, 0] 18944144 42991912
def cert8512 : SearchTree := .node [(27, .node [])]
theorem tree8512 : Closed state8512 := by
  apply closeTree state8512 [] cert8512
  · simp
  · decide
def state8522 := stateFrom [25, 3, 7, 0] 19137680 37748808
def cert8522 : SearchTree := .node []
theorem tree8522 : Closed state8522 := by
  apply closeTree state8522 [] cert8522
  · simp
  · decide
def state8533 := stateFrom [26, 3, 7, 0] 19399312 109051948
def cert8533 : SearchTree := .node [(12, .node [])]
theorem tree8533 : Closed state8533 := by
  apply closeTree state8533 [] cert8533
  · simp
  · decide
def state8534 := stateFrom [3, 7, 0] 18874512 33554440
def cert8534 : SearchTree := .node [(6, .node [(2, .node []), (10, .node [])]), (8, .node [(10, .node [])]), (9, .node []), (11, .hole 0), (12, .node [(26, .node [])]), (13, .hole 1), (14, .hole 2), (15, .hole 3), (16, .hole 4), (17, .hole 5), (18, .hole 6), (20, .hole 7), (22, .hole 8), (23, .hole 9), (25, .hole 10), (26, .hole 11)]
theorem tree8534 : Closed state8534 := by
  apply closeTree state8534 [state8397, state8419, state8443, state8452, state8461, state8474, state8484, state8493, state8503, state8512, state8522, state8533] cert8534
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree8397
    · exact tree8419
    · exact tree8443
    · exact tree8452
    · exact tree8461
    · exact tree8474
    · exact tree8484
    · exact tree8493
    · exact tree8503
    · exact tree8512
    · exact tree8522
    · exact tree8533
  · decide
def state8605 := stateFrom [9, 4, 7, 0] 102760588 25690672
def cert8605 : SearchTree := .node [(6, .node []), (11, .node [])]
theorem tree8605 : Closed state8605 := by
  apply closeTree state8605 [] cert8605
  · simp
  · decide
def state8632 := stateFrom [10, 4, 7, 0] 35651720 21234768
def cert8632 : SearchTree := .node [(1, .node []), (11, .node []), (13, .node []), (17, .node [])]
theorem tree8632 : Closed state8632 := by
  apply closeTree state8632 [] cert8632
  · simp
  · decide
def state8652 := stateFrom [13, 4, 7, 0] 39846088 17342992
def cert8652 : SearchTree := .node []
theorem tree8652 : Closed state8652 := by
  apply closeTree state8652 [] cert8652
  · simp
  · decide
def state8685 := stateFrom [14, 4, 7, 0] 35651720 17056784
def cert8685 : SearchTree := .node [(1, .node []), (9, .node []), (11, .node []), (17, .node []), (23, .node [])]
theorem tree8685 : Closed state8685 := by
  apply closeTree state8685 [] cert8685
  · simp
  · decide
def state8697 := stateFrom [15, 4, 7, 0] 36700552 16951312
def cert8697 : SearchTree := .node [(18, .node [])]
theorem tree8697 : Closed state8697 := by
  apply closeTree state8697 [] cert8697
  · simp
  · decide
def state8714 := stateFrom [16, 4, 7, 0] 36176520 16846864
def cert8714 : SearchTree := .node [(13, .node []), (23, .node [])]
theorem tree8714 : Closed state8714 := by
  apply closeTree state8714 [] cert8714
  · simp
  · decide
def state8724 := stateFrom [17, 4, 7, 0] 35914888 16951312
def cert8724 : SearchTree := .node []
theorem tree8724 : Closed state8724 := by
  apply closeTree state8724 [] cert8724
  · simp
  · decide
def state8741 := stateFrom [18, 4, 7, 0] 35784840 17056784
def cert8741 : SearchTree := .node [(1, .node []), (15, .node [])]
theorem tree8741 : Closed state8741 := by
  apply closeTree state8741 [] cert8741
  · simp
  · decide
def state8751 := stateFrom [19, 4, 7, 0] 35721352 17342992
def cert8751 : SearchTree := .node [(26, .node [])]
theorem tree8751 : Closed state8751 := by
  apply closeTree state8751 [] cert8751
  · simp
  · decide
def state8763 := stateFrom [20, 4, 7, 0] 35692680 17895696
def cert8763 : SearchTree := .node []
theorem tree8763 : Closed state8763 := by
  apply closeTree state8763 [] cert8763
  · simp
  · decide
def state8778 := stateFrom [22, 4, 7, 0] 35692680 21234768
def cert8778 : SearchTree := .node [(1, .node [])]
theorem tree8778 : Closed state8778 := by
  apply closeTree state8778 [] cert8778
  · simp
  · decide
def state8790 := stateFrom [23, 4, 7, 0] 35721352 25690672
def cert8790 : SearchTree := .node [(11, .node [])]
theorem tree8790 : Closed state8790 := by
  apply closeTree state8790 [] cert8790
  · simp
  · decide
def state8801 := stateFrom [24, 4, 7, 0] 35784840 17826064
def cert8801 : SearchTree := .node []
theorem tree8801 : Closed state8801 := by
  apply closeTree state8801 [] cert8801
  · simp
  · decide
def state8810 := stateFrom [26, 4, 7, 0] 36176520 88080468
def cert8810 : SearchTree := .node [(23, .node [])]
theorem tree8810 : Closed state8810 := by
  apply closeTree state8810 [] cert8810
  · simp
  · decide
def state8819 := stateFrom [27, 4, 7, 0] 36700552 159383602
def cert8819 : SearchTree := .node []
theorem tree8819 : Closed state8819 := by
  apply closeTree state8819 [] cert8819
  · simp
  · decide
def state8820 := stateFrom [4, 7, 0] 35651720 16777232
def cert8820 : SearchTree := .node [(5, .node []), (6, .node [(5, .node []), (9, .node [])]), (8, .node [(5, .node []), (11, .node [])]), (9, .hole 0), (10, .hole 1), (12, .node []), (13, .hole 2), (14, .hole 3), (15, .hole 4), (16, .hole 5), (17, .hole 6), (18, .hole 7), (19, .hole 8), (20, .hole 9), (22, .hole 10), (23, .hole 11), (24, .hole 12), (26, .hole 13), (27, .hole 14)]
theorem tree8820 : Closed state8820 := by
  apply closeTree state8820 [state8605, state8632, state8652, state8685, state8697, state8714, state8724, state8741, state8751, state8763, state8778, state8790, state8801, state8810, state8819] cert8820
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree8605
    · exact tree8632
    · exact tree8652
    · exact tree8685
    · exact tree8697
    · exact tree8714
    · exact tree8724
    · exact tree8741
    · exact tree8751
    · exact tree8763
    · exact tree8778
    · exact tree8790
    · exact tree8801
    · exact tree8810
    · exact tree8819
  · decide
def state8822 := stateFrom [7, 0] 2097280 0
def cert8822 : SearchTree := .node [(1, .hole 0), (2, .hole 1), (3, .hole 2), (4, .hole 3), (14, .node [])]
theorem tree8822 : Closed state8822 := by
  apply closeTree state8822 [state8068, state8317, state8534, state8820] cert8822
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree8068
    · exact tree8317
    · exact tree8534
    · exact tree8820
  · decide
def state8887 := stateFrom [5, 1, 14, 0] 582144 159383602
def cert8887 : SearchTree := .node [(20, .node [])]
theorem tree8887 : Closed state8887 := by
  apply closeTree state8887 [] cert8887
  · simp
  · decide
def state8897 := stateFrom [6, 1, 14, 0] 1106176 146800738
def cert8897 : SearchTree := .node [(21, .node [])]
theorem tree8897 : Closed state8897 := by
  apply closeTree state8897 [] cert8897
  · simp
  · decide
def state8908 := stateFrom [8, 1, 14, 0] 4251712 137363842
def cert8908 : SearchTree := .node [(23, .node [])]
theorem tree8908 : Closed state8908 := by
  apply closeTree state8908 [] cert8908
  · simp
  · decide
end E34C.Sorted28
