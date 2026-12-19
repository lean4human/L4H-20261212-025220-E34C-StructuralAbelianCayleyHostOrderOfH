import Sorted34Compact12Bundle

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state7669 := stateFrom [32, 4, 1, 0] 10737418250 5637144660
def cert7669 : SearchTree := .node [(5, .node []), (7, .node []), (9, .node []), (11, .node []), (12, .node []), (13, .node []), (15, .node []), (17, .node []), (18, .hole 0), (20, .hole 1), (21, .hole 2), (23, .hole 3), (25, .hole 4), (27, .hole 5), (29, .hole 6)]
theorem tree7669 : Closed state7669 := by
  apply closeTree state7669 [state7654, state7658, state7661, state7664, state7666, state7667, state7668] cert7669
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree7654
    · exact tree7658
    · exact tree7661
    · exact tree7664
    · exact tree7666
    · exact tree7667
    · exact tree7668
  · decide
def state7670 := stateFrom [4, 1, 0] 10737418250 1073741840
def cert7670 : SearchTree := .node [(6, .node [(7, .node []), (9, .node []), (11, .node []), (22, .node [])]), (8, .hole 0), (9, .hole 1), (10, .hole 2), (11, .hole 3), (12, .hole 4), (13, .hole 5), (14, .hole 6), (15, .hole 7), (16, .hole 8), (17, .hole 9), (18, .hole 10), (19, .hole 11), (20, .hole 12), (21, .hole 13), (22, .hole 14), (23, .hole 15), (24, .hole 16), (25, .hole 17), (26, .node [(5, .node []), (29, .node [])]), (27, .hole 18), (28, .hole 19), (29, .hole 20), (30, .hole 21), (32, .hole 22)]
theorem tree7670 : Closed state7670 := by
  apply closeTree state7670 [state6566, state6631, state6666, state6700, state6749, state6788, state6827, state6858, state6913, state6949, state6999, state7124, state7183, state7259, state7286, state7320, state7361, state7416, state7472, state7511, state7546, state7587, state7669] cert7670
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree6566
    · exact tree6631
    · exact tree6666
    · exact tree6700
    · exact tree6749
    · exact tree6788
    · exact tree6827
    · exact tree6858
    · exact tree6913
    · exact tree6949
    · exact tree6999
    · exact tree7124
    · exact tree7183
    · exact tree7259
    · exact tree7286
    · exact tree7320
    · exact tree7361
    · exact tree7416
    · exact tree7472
    · exact tree7511
    · exact tree7546
    · exact tree7587
    · exact tree7669
  · decide
def state7710 := stateFrom [13, 7, 5, 1, 0] 9999221074 4972359844
def cert7710 : SearchTree := .node []
theorem tree7710 : Closed state7710 := by
  apply closeTree state7710 [] cert7710
  · simp
  · decide
def state7722 := stateFrom [7, 5, 1, 0] 9932111954 4966056100
def cert7722 : SearchTree := .node [(8, .node [(11, .node [(28, .node [(25, .node [])]), (30, .node [(26, .node []), (27, .node [])])])]), (11, .node []), (13, .hole 0)]
theorem tree7722 : Closed state7722 := by
  apply closeTree state7722 [state7710] cert7722
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree7710
  · decide
def state7811 := stateFrom [7, 10, 5, 1, 0] 16139682334 956302560
def cert7811 : SearchTree := .node [(8, .node [])]
theorem tree7811 : Closed state7811 := by
  apply closeTree state7811 [] cert7811
  · simp
  · decide
def state7829 := stateFrom [11, 10, 5, 1, 0] 9965666898 562039840
def cert7829 : SearchTree := .node []
theorem tree7829 : Closed state7829 := by
  apply closeTree state7829 [] cert7829
  · simp
  · decide
def state7836 := stateFrom [14, 10, 5, 1, 0] 9697231378 556819488
def cert7836 : SearchTree := .node []
theorem tree7836 : Closed state7836 := by
  apply closeTree state7836 [] cert7836
  · simp
  · decide
def state7842 := stateFrom [18, 10, 5, 1, 0] 9766445842 554107936
def cert7842 : SearchTree := .node []
theorem tree7842 : Closed state7842 := by
  apply closeTree state7842 [] cert7842
  · simp
  · decide
def state7844 := stateFrom [19, 10, 5, 1, 0] 9698296338 554533920
def cert7844 : SearchTree := .node []
theorem tree7844 : Closed state7844 := by
  apply closeTree state7844 [] cert7844
  · simp
  · decide
def state7849 := stateFrom [24, 10, 5, 1, 0] 9698853394 562039840
def cert7849 : SearchTree := .node []
theorem tree7849 : Closed state7849 := by
  apply closeTree state7849 [] cert7849
  · simp
  · decide
def state7851 := stateFrom [27, 10, 5, 1, 0] 9701560850 754976160
def cert7851 : SearchTree := .node []
theorem tree7851 : Closed state7851 := by
  apply closeTree state7851 [] cert7851
  · simp
  · decide
def state7854 := stateFrom [10, 5, 1, 0] 9697231378 553649184
def cert7854 : SearchTree := .node [(6, .node [(7, .node []), (8, .node []), (14, .node [(8, .node [(17, .node [])]), (17, .node [])])]), (7, .hole 0), (8, .node []), (11, .hole 1), (14, .hole 2), (18, .hole 3), (19, .hole 4), (24, .hole 5), (27, .hole 6)]
theorem tree7854 : Closed state7854 := by
  apply closeTree state7854 [state7811, state7829, state7836, state7842, state7844, state7849, state7851] cert7854
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree7811
    · exact tree7829
    · exact tree7836
    · exact tree7842
    · exact tree7844
    · exact tree7849
    · exact tree7851
  · decide
def state7912 := stateFrom [15, 11, 5, 1, 0] 9680454674 815319136
def cert7912 : SearchTree := .node []
theorem tree7912 : Closed state7912 := by
  apply closeTree state7912 [] cert7912
  · simp
  · decide
def state7920 := stateFrom [11, 5, 1, 0] 9680454674 813697120
def cert7920 : SearchTree := .node [(7, .node [(8, .node []), (9, .node [(30, .node []), (32, .node [])])]), (8, .node [(9, .node [])]), (9, .node []), (15, .hole 0)]
theorem tree7920 : Closed state7920 := by
  apply closeTree state7920 [state7912] cert7920
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree7912
  · decide
def state7952 := stateFrom [8, 12, 5, 1, 0] 11819550746 742396320
def cert7952 : SearchTree := .node [(9, .node [(3, .node [(14, .node [])]), (30, .node [(27, .node [(29, .node [])]), (29, .node [])]), (33, .node [])])]
theorem tree7952 : Closed state7952 := by
  apply closeTree state7952 [] cert7952
  · simp
  · decide
def state7982 := stateFrom [12, 5, 1, 0] 9672067090 675287200
def cert7982 : SearchTree := .node [(8, .hole 0), (9, .node []), (13, .node []), (16, .node []), (28, .node []), (29, .node [])]
theorem tree7982 : Closed state7982 := by
  apply closeTree state7982 [state7952] cert7982
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree7952
  · decide
def state8022 := stateFrom [13, 5, 1, 0] 9667874834 606085408
def cert8022 : SearchTree := .node [(6, .node []), (9, .node []), (14, .node []), (17, .node []), (27, .node [])]
theorem tree8022 : Closed state8022 := by
  apply closeTree state8022 [] cert8022
  · simp
  · decide
def state8068 := stateFrom [26, 14, 5, 1, 0] 9669980178 638599968
def cert8068 : SearchTree := .node [(27, .node [(12, .node [(11, .node []), (24, .node []), (29, .node [])]), (21, .node [(8, .node [])])])]
theorem tree8068 : Closed state8068 := by
  apply closeTree state8068 [] cert8068
  · simp
  · decide
def state8073 := stateFrom [14, 5, 1, 0] 9665781778 571490848
def cert8073 : SearchTree := .node [(6, .node []), (15, .node []), (18, .node []), (26, .hole 0), (27, .node [])]
theorem tree8073 : Closed state8073 := by
  apply closeTree state8073 [state8068] cert8073
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree8068
  · decide
def state8123 := stateFrom [15, 5, 1, 0] 9664741394 554206240
def cert8123 : SearchTree := .node [(6, .node []), (9, .node []), (11, .node []), (16, .node []), (19, .node [])]
theorem tree8123 : Closed state8123 := by
  apply closeTree state8123 [] cert8123
  · simp
  · decide
def state8154 := stateFrom [16, 5, 1, 0] 9664233490 545589280
def cert8154 : SearchTree := .node [(6, .node []), (9, .node []), (12, .node []), (17, .node []), (24, .node [])]
theorem tree8154 : Closed state8154 := by
  apply closeTree state8154 [] cert8154
  · simp
  · decide
def state8193 := stateFrom [17, 5, 1, 0] 9664004114 541200416
def cert8193 : SearchTree := .node [(6, .node []), (11, .node []), (13, .node []), (21, .node []), (23, .node []), (28, .node [])]
theorem tree8193 : Closed state8193 := by
  apply closeTree state8193 [] cert8193
  · simp
  · decide
def state8245 := stateFrom [19, 18, 5, 1, 0] 9664872466 539861024
def cert8245 : SearchTree := .node [(22, .node [(3, .node [(7, .node [])])])]
theorem tree8245 : Closed state8245 := by
  apply closeTree state8245 [] cert8245
  · simp
  · decide
def state8258 := stateFrom [32, 18, 5, 1, 0] 9799090322 6981754924
def cert8258 : SearchTree := .node []
theorem tree8258 : Closed state8258 := by
  apply closeTree state8258 [] cert8258
  · simp
  · decide
def state8259 := stateFrom [18, 5, 1, 0] 9663807506 539303968
def cert8259 : SearchTree := .node [(6, .node []), (14, .node [(22, .node [(8, .node [(16, .node [])]), (25, .node [])])]), (19, .hole 0), (22, .node []), (27, .node []), (32, .hole 1)]
theorem tree8259 : Closed state8259 := by
  apply closeTree state8259 [state8245, state8258] cert8259
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree8245
    · exact tree8258
  · decide
def state8302 := stateFrom [29, 19, 5, 1, 0] 9680782354 806928480
def cert8302 : SearchTree := .node []
theorem tree8302 : Closed state8302 := by
  apply closeTree state8302 [] cert8302
  · simp
  · decide
end E34C.Sorted34

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state8304 := stateFrom [19, 5, 1, 0] 9664004114 538492960
def cert8304 : SearchTree := .node [(15, .node []), (21, .node [(23, .node [(16, .node [(14, .node [])]), (32, .node [])])]), (22, .node []), (23, .node []), (29, .hole 0)]
theorem tree8304 : Closed state8304 := by
  apply closeTree state8304 [state8302] cert8304
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree8302
  · decide
def state8352 := stateFrom [19, 21, 5, 1, 0] 13959708694 539861024
def cert8352 : SearchTree := .node []
theorem tree8352 : Closed state8352 := by
  apply closeTree state8352 [] cert8352
  · simp
  · decide
def state8357 := stateFrom [22, 21, 5, 1, 0] 9664872466 543502368
def cert8357 : SearchTree := .node []
theorem tree8357 : Closed state8357 := by
  apply closeTree state8357 [] cert8357
  · simp
  · decide
def state8361 := stateFrom [25, 21, 5, 1, 0] 9664741394 589637152
def cert8361 : SearchTree := .node []
theorem tree8361 : Closed state8361 := by
  apply closeTree state8361 [] cert8361
  · simp
  · decide
def state8365 := stateFrom [21, 5, 1, 0] 9664741394 539303968
def cert8365 : SearchTree := .node [(6, .node [(25, .node [(14, .node [(18, .node [])]), (30, .node [])])]), (7, .node []), (9, .node []), (13, .node []), (19, .hole 0), (22, .hole 1), (25, .hole 2)]
theorem tree8365 : Closed state8365 := by
  apply closeTree state8365 [state8352, state8357, state8361] cert8365
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree8352
    · exact tree8357
    · exact tree8361
  · decide
def state8426 := stateFrom [22, 5, 1, 0] 9665781778 541200416
def cert8426 : SearchTree := .node [(6, .node []), (9, .node []), (18, .node [(19, .node [(3, .node [])])]), (19, .node []), (23, .node []), (26, .node [])]
theorem tree8426 : Closed state8426 := by
  apply closeTree state8426 [] cert8426
  · simp
  · decide
def state8467 := stateFrom [23, 5, 1, 0] 9667874834 545589280
def cert8467 : SearchTree := .node [(6, .node []), (11, .node []), (14, .node []), (17, .node []), (24, .node []), (27, .node [])]
theorem tree8467 : Closed state8467 := by
  apply closeTree state8467 [] cert8467
  · simp
  · decide
def state8493 := stateFrom [24, 5, 1, 0] 9672067090 554206240
def cert8493 : SearchTree := .node [(13, .node []), (16, .node []), (25, .node []), (28, .node []), (32, .node [])]
theorem tree8493 : Closed state8493 := by
  apply closeTree state8493 [] cert8493
  · simp
  · decide
def state8535 := stateFrom [25, 5, 1, 0] 9680454674 571490848
def cert8535 : SearchTree := .node [(6, .node []), (15, .node []), (26, .node []), (29, .node []), (32, .node [])]
theorem tree8535 : Closed state8535 := by
  apply closeTree state8535 [] cert8535
  · simp
  · decide
def state8579 := stateFrom [26, 5, 1, 0] 9697231378 606085408
def cert8579 : SearchTree := .node [(6, .node []), (14, .node []), (17, .node []), (22, .node []), (27, .node [])]
theorem tree8579 : Closed state8579 := by
  apply closeTree state8579 [] cert8579
  · simp
  · decide
def state8619 := stateFrom [27, 5, 1, 0] 9730785554 675287200
def cert8619 : SearchTree := .node [(6, .node []), (13, .node []), (16, .node []), (18, .node []), (19, .node []), (23, .node []), (24, .node []), (28, .node [])]
theorem tree8619 : Closed state8619 := by
  apply closeTree state8619 [] cert8619
  · simp
  · decide
def state8648 := stateFrom [28, 5, 1, 0] 9797894290 813697120
def cert8648 : SearchTree := .node [(6, .node []), (9, .node []), (29, .node []), (32, .node [])]
theorem tree8648 : Closed state8648 := by
  apply closeTree state8648 [] cert8648
  · simp
  · decide
def state8688 := stateFrom [29, 5, 1, 0] 9932111954 553649184
def cert8688 : SearchTree := .node [(9, .node []), (11, .node []), (12, .node []), (17, .node []), (23, .node []), (25, .node []), (27, .node [])]
theorem tree8688 : Closed state8688 := by
  apply closeTree state8688 [] cert8688
  · simp
  · decide
def state8758 := stateFrom [19, 31, 5, 1, 0] 9668939794 2752348456
def cert8758 : SearchTree := .node []
theorem tree8758 : Closed state8758 := by
  apply closeTree state8758 [] cert8758
  · simp
  · decide
def state8763 := stateFrom [22, 31, 5, 1, 0] 9697362450 2757767464
def cert8763 : SearchTree := .node []
theorem tree8763 : Closed state8763 := by
  apply closeTree state8763 [] cert8763
  · simp
  · decide
def state8765 := stateFrom [24, 31, 5, 1, 0] 9798451346 2776632616
def cert8765 : SearchTree := .node []
theorem tree8765 : Closed state8765 := by
  apply closeTree state8765 [] cert8765
  · simp
  · decide
def state8768 := stateFrom [25, 31, 5, 1, 0] 9933176914 2801796904
def cert8768 : SearchTree := .node []
theorem tree8768 : Closed state8768 := by
  apply closeTree state8768 [] cert8768
  · simp
  · decide
def state8770 := stateFrom [27, 31, 5, 1, 0] 9667874834 2885681576
def cert8770 : SearchTree := .node []
theorem tree8770 : Closed state8770 := by
  apply closeTree state8770 [] cert8770
  · simp
  · decide
def state8771 := stateFrom [29, 31, 5, 1, 0] 13975421974 3019899240
def cert8771 : SearchTree := .node []
theorem tree8771 : Closed state8771 := by
  apply closeTree state8771 [] cert8771
  · simp
  · decide
def state8772 := stateFrom [32, 31, 5, 1, 0] 9797894290 7046431020
def cert8772 : SearchTree := .node []
theorem tree8772 : Closed state8772 := by
  apply closeTree state8772 [] cert8772
  · simp
  · decide
def state8773 := stateFrom [31, 5, 1, 0] 9663676434 2751463720
def cert8773 : SearchTree := .node [(6, .node []), (7, .node []), (9, .node []), (11, .node []), (12, .node []), (14, .node []), (18, .node [(27, .node [])]), (19, .hole 0), (22, .hole 1), (24, .hole 2), (25, .hole 3), (27, .hole 4), (29, .hole 5), (32, .hole 6)]
theorem tree8773 : Closed state8773 := by
  apply closeTree state8773 [state8758, state8763, state8765, state8768, state8770, state8771, state8772] cert8773
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree8758
    · exact tree8763
    · exact tree8765
    · exact tree8768
    · exact tree8770
    · exact tree8771
    · exact tree8772
  · decide
def state8819 := stateFrom [32, 5, 1, 0] 11811160090 4966056100
def cert8819 : SearchTree := .node [(6, .node []), (8, .node []), (9, .node []), (28, .node []), (29, .node [])]
theorem tree8819 : Closed state8819 := by
  apply closeTree state8819 [] cert8819
  · simp
  · decide
def state8820 := stateFrom [5, 1, 0] 9663676434 536870944
def cert8820 : SearchTree := .node [(7, .hole 0), (8, .node [(6, .node []), (9, .node []), (12, .node []), (32, .node [])]), (10, .hole 1), (11, .hole 2), (12, .hole 3), (13, .hole 4), (14, .hole 5), (15, .hole 6), (16, .hole 7), (17, .hole 8), (18, .hole 9), (19, .hole 10), (21, .hole 11), (22, .hole 12), (23, .hole 13), (24, .hole 14), (25, .hole 15), (26, .hole 16), (27, .hole 17), (28, .hole 18), (29, .hole 19), (31, .hole 20), (32, .hole 21)]
theorem tree8820 : Closed state8820 := by
  apply closeTree state8820 [state7722, state7854, state7920, state7982, state8022, state8073, state8123, state8154, state8193, state8259, state8304, state8365, state8426, state8467, state8493, state8535, state8579, state8619, state8648, state8688, state8773, state8819] cert8820
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree7722
    · exact tree7854
    · exact tree7920
    · exact tree7982
    · exact tree8022
    · exact tree8073
    · exact tree8123
    · exact tree8154
    · exact tree8193
    · exact tree8259
    · exact tree8304
    · exact tree8365
    · exact tree8426
    · exact tree8467
    · exact tree8493
    · exact tree8535
    · exact tree8579
    · exact tree8619
    · exact tree8648
    · exact tree8688
    · exact tree8773
    · exact tree8819
  · decide
def state8901 := stateFrom [10, 9, 6, 1, 0] 10267656498 2466252360
def cert8901 : SearchTree := .node [(14, .node [(26, .node [(21, .node []), (25, .node [])]), (33, .node [(3, .node [])])])]
theorem tree8901 : Closed state8901 := by
  apply closeTree state8901 [] cert8901
  · simp
  · decide
def state8922 := stateFrom [9, 6, 1, 0] 9193914658 2449474120
def cert8922 : SearchTree := .node [(4, .node []), (7, .node [(11, .node [])]), (10, .hole 0), (11, .node []), (14, .node []), (32, .node [])]
theorem tree8922 : Closed state8922 := by
  apply closeTree state8922 [state8901] cert8922
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree8901
  · decide
def state8974 := stateFrom [10, 6, 1, 0] 9160360482 1358955600
def cert8974 : SearchTree := .node [(7, .node [(8, .node [])]), (8, .node []), (11, .node []), (15, .node []), (31, .node [])]
theorem tree8974 : Closed state8974 := by
  apply closeTree state8974 [] cert8974
  · simp
  · decide
def state9045 := stateFrom [22, 12, 6, 1, 0] 9152302114 274739264
def cert9045 : SearchTree := .node []
theorem tree9045 : Closed state9045 := by
  apply closeTree state9045 [] cert9045
  · simp
  · decide
def state9048 := stateFrom [26, 12, 6, 1, 0] 9136261154 373297984
def cert9048 : SearchTree := .node []
theorem tree9048 : Closed state9048 := by
  apply closeTree state9048 [] cert9048
  · simp
  · decide
end E34C.Sorted34
