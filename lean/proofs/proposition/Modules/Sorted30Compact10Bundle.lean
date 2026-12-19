import Sorted30Compact8Bundle

namespace E34C.Sorted30
set_option maxRecDepth 10000
def state6954 := stateFrom [28, 19, 17, 18, 3, 2, 0] 805388294 238992952
def cert6954 : SearchTree := .node [(12, .node [(27, .node [(11, .node [(13, .node [])]), (13, .node [])])]), (26, .node []), (27, .node [])]
theorem tree6954 : Closed state6954 := by
  apply closeTree state6954 [] cert6954
  · simp
  · decide
def state6962 := stateFrom [19, 17, 18, 3, 2, 0] 805388294 135182344
def cert6962 : SearchTree := .node [(14, .node [(12, .node []), (13, .node [])]), (28, .hole 0), (29, .node [(13, .node []), (27, .node [])])]
theorem tree6962 : Closed state6962 := by
  apply closeTree state6962 [state6954] cert6962
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6954
  · decide
def state6967 := stateFrom [17, 18, 3, 2, 0] 805388294 134656008
def cert6967 : SearchTree := .node [(19, .hole 0)]
theorem tree6967 : Closed state6967 := by
  apply closeTree state6967 [state6962] cert6967
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6962
  · decide
def state6979 := stateFrom [18, 3, 2, 0] 805388294 134516744
def cert6979 : SearchTree := .node [(5, .node []), (17, .hole 0), (19, .node []), (20, .node [])]
theorem tree6979 : Closed state6979 := by
  apply closeTree state6979 [state6967] cert6979
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6967
  · decide
def state7004 := stateFrom [29, 20, 18, 19, 3, 2, 0] 805478406 205348376
def cert7004 : SearchTree := .node [(12, .node []), (14, .node []), (27, .node [])]
theorem tree7004 : Closed state7004 := by
  apply closeTree state7004 [] cert7004
  · simp
  · decide
def state7005 := stateFrom [20, 18, 19, 3, 2, 0] 805478406 136141832
def cert7005 : SearchTree := .node [(13, .node [(11, .node []), (14, .node [])]), (28, .node [(26, .node [])]), (29, .hole 0)]
theorem tree7005 : Closed state7005 := by
  apply closeTree state7005 [state7004] cert7005
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree7004
  · decide
def state7009 := stateFrom [18, 19, 3, 2, 0] 805478406 135092232
def cert7009 : SearchTree := .node [(20, .hole 0)]
theorem tree7009 : Closed state7009 := by
  apply closeTree state7009 [state7005] cert7009
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree7005
  · decide
def state7019 := stateFrom [19, 3, 2, 0] 805445638 134825992
def cert7019 : SearchTree := .node [(18, .hole 0), (20, .node [])]
theorem tree7019 : Closed state7019 := by
  apply closeTree state7019 [state7009] cert7019
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree7009
  · decide
def state7044 := stateFrom [20, 3, 2, 0] 805572614 135406600
def cert7044 : SearchTree := .node [(5, .node [(19, .node [])]), (19, .node []), (21, .node [])]
theorem tree7044 : Closed state7044 := by
  apply closeTree state7044 [] cert7044
  · simp
  · decide
def state7060 := stateFrom [21, 3, 2, 0] 805832710 136581640
def cert7060 : SearchTree := .node [(22, .node []), (23, .node [])]
theorem tree7060 : Closed state7060 := by
  apply closeTree state7060 [] cert7060
  · simp
  · decide
def state7077 := stateFrom [22, 3, 2, 0] 806355974 138938632
def cert7077 : SearchTree := .node [(13, .node []), (21, .node []), (23, .node []), (24, .node [])]
theorem tree7077 : Closed state7077 := by
  apply closeTree state7077 [] cert7077
  · simp
  · decide
def state7113 := stateFrom [23, 3, 2, 0] 807404038 143656072
def cert7113 : SearchTree := .node [(12, .node [(14, .node [])]), (14, .node []), (22, .node [(24, .node [])]), (24, .node [])]
theorem tree7113 : Closed state7113 := by
  apply closeTree state7113 [] cert7113
  · simp
  · decide
def state7125 := stateFrom [24, 3, 2, 0] 809500934 153092680
def cert7125 : SearchTree := .node [(25, .node [])]
theorem tree7125 : Closed state7125 := by
  apply closeTree state7125 [] cert7125
  · simp
  · decide
def state7146 := stateFrom [25, 3, 2, 0] 813695110 171966760
def cert7146 : SearchTree := .node [(10, .node []), (26, .node []), (27, .node [])]
theorem tree7146 : Closed state7146 := by
  apply closeTree state7146 [] cert7146
  · simp
  · decide
def state7159 := stateFrom [26, 3, 2, 0] 822083654 209715352
def cert7159 : SearchTree := .node [(27, .node [])]
theorem tree7159 : Closed state7159 := by
  apply closeTree state7159 [] cert7159
  · simp
  · decide
def state7175 := stateFrom [27, 3, 2, 0] 838860838 150995016
def cert7175 : SearchTree := .node [(26, .node [])]
theorem tree7175 : Closed state7175 := by
  apply closeTree state7175 [] cert7175
  · simp
  · decide
def state7176 := stateFrom [3, 2, 0] 805306374 134217736
def cert7176 : SearchTree := .node [(6, .hole 0), (7, .node [(8, .node []), (9, .node [])]), (8, .node [(7, .node [(9, .node [])]), (9, .node [])]), (9, .hole 1), (10, .hole 2), (11, .hole 3), (12, .hole 4), (13, .hole 5), (14, .hole 6), (15, .hole 7), (17, .hole 8), (18, .hole 9), (19, .hole 10), (20, .hole 11), (21, .hole 12), (22, .hole 13), (23, .hole 14), (24, .hole 15), (25, .hole 16), (26, .hole 17), (27, .hole 18)]
theorem tree7176 : Closed state7176 := by
  apply closeTree state7176 [state6663, state6748, state6764, state6787, state6819, state6851, state6866, state6889, state6919, state6979, state7019, state7044, state7060, state7077, state7113, state7125, state7146, state7159, state7175] cert7176
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree6663
    · exact tree6748
    · exact tree6764
    · exact tree6787
    · exact tree6819
    · exact tree6851
    · exact tree6866
    · exact tree6889
    · exact tree6919
    · exact tree6979
    · exact tree7019
    · exact tree7044
    · exact tree7060
    · exact tree7077
    · exact tree7113
    · exact tree7125
    · exact tree7146
    · exact tree7159
    · exact tree7175
  · decide
def state7243 := stateFrom [7, 4, 2, 0] 301989924 209715352
def cert7243 : SearchTree := .node [(6, .node []), (9, .node []), (12, .node []), (22, .node []), (29, .node [])]
theorem tree7243 : Closed state7243 := by
  apply closeTree state7243 [] cert7243
  · simp
  · decide
def state7303 := stateFrom [14, 8, 4, 2, 0] 286262340 71651600
def cert7303 : SearchTree := .node []
theorem tree7303 : Closed state7303 := by
  apply closeTree state7303 [] cert7303
  · simp
  · decide
def state7306 := stateFrom [21, 8, 4, 2, 0] 285352004 73927440
def cert7306 : SearchTree := .node []
theorem tree7306 : Closed state7306 := by
  apply closeTree state7306 [] cert7306
  · simp
  · decide
def state7310 := stateFrom [22, 8, 4, 2, 0] 285560900 72353040
def cert7310 : SearchTree := .node []
theorem tree7310 : Closed state7310 := by
  apply closeTree state7310 [] cert7310
  · simp
  · decide
def state7311 := stateFrom [23, 8, 4, 2, 0] 285771844 81789840
def cert7311 : SearchTree := .node []
theorem tree7311 : Closed state7311 := by
  apply closeTree state7311 [] cert7311
  · simp
  · decide
def state7315 := stateFrom [8, 4, 2, 0] 285212740 71303440
def cert7315 : SearchTree := .node [(1, .node []), (7, .node [(10, .node [(27, .node [])])]), (9, .node []), (10, .node [(22, .node []), (23, .node [])]), (14, .hole 0), (21, .hole 1), (22, .hole 2), (23, .hole 3)]
theorem tree7315 : Closed state7315 := by
  apply closeTree state7315 [state7303, state7306, state7310, state7311] cert7315
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree7303
    · exact tree7306
    · exact tree7310
    · exact tree7311
  · decide
def state7351 := stateFrom [9, 4, 2, 0] 276824196 102761008
def cert7351 : SearchTree := .node [(6, .node []), (11, .node [(27, .node [])]), (16, .node []), (20, .node []), (27, .node [])]
theorem tree7351 : Closed state7351 := by
  apply closeTree state7351 [] cert7351
  · simp
  · decide
def state7398 := stateFrom [10, 4, 2, 0] 272630020 84935760
def cert7398 : SearchTree := .node [(7, .node []), (12, .node [(26, .node [(22, .node [])])]), (26, .node [])]
theorem tree7398 : Closed state7398 := by
  apply closeTree state7398 [] cert7398
  · simp
  · decide
def state7434 := stateFrom [11, 4, 2, 0] 270533124 76023952
def cert7434 : SearchTree := .node [(6, .node []), (13, .node [(25, .node [])]), (16, .node []), (20, .node []), (25, .node [])]
theorem tree7434 : Closed state7434 := by
  apply closeTree state7434 [] cert7434
  · simp
  · decide
def state7456 := stateFrom [12, 4, 2, 0] 269485060 71569680
def cert7456 : SearchTree := .node [(13, .node []), (14, .node []), (23, .node []), (27, .node [])]
theorem tree7456 : Closed state7456 := by
  apply closeTree state7456 [] cert7456
  · simp
  · decide
def state7484 := stateFrom [13, 4, 2, 0] 268961796 69345808
def cert7484 : SearchTree := .node [(6, .node []), (15, .node []), (23, .node []), (24, .node []), (27, .node [])]
theorem tree7484 : Closed state7484 := by
  apply closeTree state7484 [] cert7484
  · simp
  · decide
def state7515 := stateFrom [14, 4, 2, 0] 268701700 68240400
def cert7515 : SearchTree := .node [(6, .node []), (9, .node []), (16, .node []), (26, .node [])]
theorem tree7515 : Closed state7515 := by
  apply closeTree state7515 [] cert7515
  · simp
  · decide
end E34C.Sorted30

namespace E34C.Sorted30
set_option maxRecDepth 10000
def state7554 := stateFrom [15, 4, 2, 0] 268574724 67667984
def cert7554 : SearchTree := .node [(1, .node []), (6, .node []), (16, .node []), (21, .node [])]
theorem tree7554 : Closed state7554 := by
  apply closeTree state7554 [] cert7554
  · simp
  · decide
def state7629 := stateFrom [12, 17, 4, 2, 0] 306217252 68563984
def cert7629 : SearchTree := .node []
theorem tree7629 : Closed state7629 := by
  apply closeTree state7629 [] cert7629
  · simp
  · decide
def state7633 := stateFrom [14, 17, 4, 2, 0] 403735564 67596304
def cert7633 : SearchTree := .node []
theorem tree7633 : Closed state7633 := by
  apply closeTree state7633 [] cert7633
  · simp
  · decide
def state7645 := stateFrom [16, 17, 4, 2, 0] 805605382 67330064
def cert7645 : SearchTree := .node [(19, .node [])]
theorem tree7645 : Closed state7645 := by
  apply closeTree state7645 [] cert7645
  · simp
  · decide
def state7658 := stateFrom [19, 17, 4, 2, 0] 268468228 67774480
def cert7658 : SearchTree := .node [(20, .node [])]
theorem tree7658 : Closed state7658 := by
  apply closeTree state7658 [] cert7658
  · simp
  · decide
def state7660 := stateFrom [20, 17, 4, 2, 0] 402767884 68563984
def cert7660 : SearchTree := .node []
theorem tree7660 : Closed state7660 := by
  apply closeTree state7660 [] cert7660
  · simp
  · decide
def state7663 := stateFrom [22, 17, 4, 2, 0] 302288932 72492304
def cert7663 : SearchTree := .node []
theorem tree7663 : Closed state7663 := by
  apply closeTree state7663 [] cert7663
  · simp
  · decide
def state7665 := stateFrom [23, 17, 4, 2, 0] 285771844 77734544
def cert7665 : SearchTree := .node []
theorem tree7665 : Closed state7665 := by
  apply closeTree state7665 [] cert7665
  · simp
  · decide
def state7667 := stateFrom [24, 17, 4, 2, 0] 277906564 88219984
def cert7667 : SearchTree := .node []
theorem tree7667 : Closed state7667 := by
  apply closeTree state7667 [] cert7667
  · simp
  · decide
def state7670 := stateFrom [26, 17, 4, 2, 0] 274760452 84025424
def cert7670 : SearchTree := .node []
theorem tree7670 : Closed state7670 := by
  apply closeTree state7670 [] cert7670
  · simp
  · decide
def state7671 := stateFrom [27, 17, 4, 2, 0] 277906564 235020344
def cert7671 : SearchTree := .node []
theorem tree7671 : Closed state7671 := by
  apply closeTree state7671 [] cert7671
  · simp
  · decide
def state7673 := stateFrom [17, 4, 2, 0] 268468228 67248144
def cert7673 : SearchTree := .node [(1, .node [(19, .node [])]), (5, .node [(19, .node [])]), (6, .node []), (7, .node []), (10, .node []), (11, .node []), (12, .hole 0), (14, .hole 1), (16, .hole 2), (19, .hole 3), (20, .hole 4), (22, .hole 5), (23, .hole 6), (24, .hole 7), (26, .hole 8), (27, .hole 9)]
theorem tree7673 : Closed state7673 := by
  apply closeTree state7673 [state7629, state7633, state7645, state7658, state7660, state7663, state7665, state7667, state7670, state7671] cert7673
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree7629
    · exact tree7633
    · exact tree7645
    · exact tree7658
    · exact tree7660
    · exact tree7663
    · exact tree7665
    · exact tree7667
    · exact tree7670
    · exact tree7671
  · decide
def state7739 := stateFrom [6, 19, 4, 2, 0] 268574724 84445264
def cert7739 : SearchTree := .node [(20, .node [(14, .node []), (29, .node [])])]
theorem tree7739 : Closed state7739 := by
  apply closeTree state7739 [] cert7739
  · simp
  · decide
def state7744 := stateFrom [10, 19, 4, 2, 0] 287449668 72912144
def cert7744 : SearchTree := .node []
theorem tree7744 : Closed state7744 := by
  apply closeTree state7744 [] cert7744
  · simp
  · decide
def state7752 := stateFrom [16, 19, 4, 2, 0] 403058700 67749904
def cert7752 : SearchTree := .node []
theorem tree7752 : Closed state7752 := by
  apply closeTree state7752 [] cert7752
  · simp
  · decide
def state7766 := stateFrom [20, 19, 4, 2, 0] 805527558 68983824
def cert7766 : SearchTree := .node [(21, .node [(14, .node []), (29, .node [])])]
theorem tree7766 : Closed state7766 := by
  apply closeTree state7766 [] cert7766
  · simp
  · decide
def state7772 := stateFrom [21, 19, 4, 2, 0] 268574724 69765648
def cert7772 : SearchTree := .node []
theorem tree7772 : Closed state7772 := by
  apply closeTree state7772 [] cert7772
  · simp
  · decide
def state7775 := stateFrom [25, 19, 4, 2, 0] 287449668 109611184
def cert7775 : SearchTree := .node []
theorem tree7775 : Closed state7775 := by
  apply closeTree state7775 [] cert7775
  · simp
  · decide
def state7779 := stateFrom [19, 4, 2, 0] 268574724 67667984
def cert7779 : SearchTree := .node [(1, .node []), (5, .node [(6, .node [(14, .node []), (29, .node [])]), (21, .node [(14, .node []), (29, .node [])])]), (6, .hole 0), (10, .hole 1), (16, .hole 2), (20, .hole 3), (21, .hole 4), (25, .hole 5)]
theorem tree7779 : Closed state7779 := by
  apply closeTree state7779 [state7739, state7744, state7752, state7766, state7772, state7775] cert7779
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree7739
    · exact tree7744
    · exact tree7752
    · exact tree7766
    · exact tree7772
    · exact tree7775
  · decide
def state7799 := stateFrom [20, 4, 2, 0] 268701700 68240400
def cert7799 : SearchTree := .node [(5, .node []), (19, .node []), (22, .node []), (27, .node [])]
theorem tree7799 : Closed state7799 := by
  apply closeTree state7799 [] cert7799
  · simp
  · decide
def state7837 := stateFrom [21, 4, 2, 0] 268961796 69345808
def cert7837 : SearchTree := .node [(6, .node []), (10, .node []), (15, .node []), (23, .node [])]
theorem tree7837 : Closed state7837 := by
  apply closeTree state7837 [] cert7837
  · simp
  · decide
def state7868 := stateFrom [22, 4, 2, 0] 269485060 71569680
def cert7868 : SearchTree := .node [(6, .node []), (7, .node []), (13, .node []), (23, .node []), (24, .node [])]
theorem tree7868 : Closed state7868 := by
  apply closeTree state7868 [] cert7868
  · simp
  · decide
def state7894 := stateFrom [23, 4, 2, 0] 270533124 76023952
def cert7894 : SearchTree := .node [(6, .node []), (13, .node []), (14, .node []), (25, .node [])]
theorem tree7894 : Closed state7894 := by
  apply closeTree state7894 [] cert7894
  · simp
  · decide
def state7921 := stateFrom [24, 4, 2, 0] 272630020 84935760
def cert7921 : SearchTree := .node [(6, .node []), (16, .node []), (26, .node []), (29, .node [])]
theorem tree7921 : Closed state7921 := by
  apply closeTree state7921 [] cert7921
  · simp
  · decide
def state7952 := stateFrom [14, 27, 11, 25, 4, 2, 0] 276906116 238960184
def cert7952 : SearchTree := .node [(12, .node [(21, .node [(5, .node [(19, .node [])]), (19, .node [])])]), (21, .node [])]
theorem tree7952 : Closed state7952 := by
  apply closeTree state7952 [] cert7952
  · simp
  · decide
def state7971 := stateFrom [28, 27, 11, 25, 4, 2, 0] 276906116 791292538
def cert7971 : SearchTree := .node [(5, .node [(26, .node [])]), (12, .node [(21, .node [(19, .node [])])]), (21, .node [(26, .node [])]), (26, .node [])]
theorem tree7971 : Closed state7971 := by
  apply closeTree state7971 [] cert7971
  · simp
  · decide
def state7972 := stateFrom [27, 11, 25, 4, 2, 0] 276906116 237505080
def cert7972 : SearchTree := .node [(7, .node [(5, .node []), (21, .node [])]), (14, .hole 0), (28, .hole 1)]
theorem tree7972 : Closed state7972 := by
  apply closeTree state7972 [state7952, state7971] cert7972
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree7952
    · exact tree7971
  · decide
def state7973 := stateFrom [11, 25, 4, 2, 0] 276906116 103287344
def cert7973 : SearchTree := .node [(27, .hole 0)]
theorem tree7973 : Closed state7973 := by
  apply closeTree state7973 [state7972] cert7973
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree7972
  · decide
def state7982 := stateFrom [25, 4, 2, 0] 276824196 102761008
def cert7982 : SearchTree := .node [(6, .node []), (11, .hole 0), (27, .node [])]
theorem tree7982 : Closed state7982 := by
  apply closeTree state7982 [state7973] cert7982
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree7973
  · decide
def state8021 := stateFrom [26, 4, 2, 0] 285212740 71303440
def cert8021 : SearchTree := .node [(1, .node []), (10, .node []), (15, .node []), (16, .node []), (20, .node []), (27, .node [])]
theorem tree8021 : Closed state8021 := by
  apply closeTree state8021 [] cert8021
  · simp
  · decide
def state8053 := stateFrom [27, 4, 2, 0] 301989924 209715352
def cert8053 : SearchTree := .node [(6, .node []), (9, .node []), (12, .node []), (13, .node []), (22, .node []), (29, .node [])]
theorem tree8053 : Closed state8053 := by
  apply closeTree state8053 [] cert8053
  · simp
  · decide
def state8099 := stateFrom [29, 4, 2, 0] 402653196 637534258
def cert8099 : SearchTree := .node [(1, .node []), (6, .node []), (7, .node []), (26, .node [])]
theorem tree8099 : Closed state8099 := by
  apply closeTree state8099 [] cert8099
  · simp
  · decide
def state8100 := stateFrom [4, 2, 0] 268435460 67108880
def cert8100 : SearchTree := .node [(5, .node [(7, .node []), (19, .node []), (20, .node [])]), (7, .hole 0), (8, .hole 1), (9, .hole 2), (10, .hole 3), (11, .hole 4), (12, .hole 5), (13, .hole 6), (14, .hole 7), (15, .hole 8), (17, .hole 9), (19, .hole 10), (20, .hole 11), (21, .hole 12), (22, .hole 13), (23, .hole 14), (24, .hole 15), (25, .hole 16), (26, .hole 17), (27, .hole 18), (29, .hole 19)]
theorem tree8100 : Closed state8100 := by
  apply closeTree state8100 [state7243, state7315, state7351, state7398, state7434, state7456, state7484, state7515, state7554, state7673, state7779, state7799, state7837, state7868, state7894, state7921, state7982, state8021, state8053, state8099] cert8100
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree7243
    · exact tree7315
    · exact tree7351
    · exact tree7398
    · exact tree7434
    · exact tree7456
    · exact tree7484
    · exact tree7515
    · exact tree7554
    · exact tree7673
    · exact tree7779
    · exact tree7799
    · exact tree7837
    · exact tree7868
    · exact tree7894
    · exact tree7921
    · exact tree7982
    · exact tree8021
    · exact tree8053
    · exact tree8099
  · decide
def state8162 := stateFrom [9, 5, 2, 0] 411041932 102761008
def cert8162 : SearchTree := .node [(6, .node [(8, .node [(27, .node [(26, .node [])])])]), (8, .node []), (12, .node [])]
theorem tree8162 : Closed state8162 := by
  apply closeTree state8162 [] cert8162
  · simp
  · decide
end E34C.Sorted30
