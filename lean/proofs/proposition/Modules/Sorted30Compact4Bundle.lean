import Sorted30Compact2Bundle

namespace E34C.Sorted30
set_option maxRecDepth 10000
def state2838 := stateFrom [20, 6, 1, 0] 570951714 17908800
def cert2838 : SearchTree := .node [(21, .node [])]
theorem tree2838 : Closed state2838 := by
  apply closeTree state2838 [] cert2838
  · simp
  · decide
def state2862 := stateFrom [21, 6, 1, 0] 571474978 18907712
def cert2862 : SearchTree := .node [(7, .node []), (16, .node []), (22, .node [])]
theorem tree2862 : Closed state2862 := by
  apply closeTree state2862 [] cert2862
  · simp
  · decide
def state2872 := stateFrom [22, 6, 1, 0] 572523042 21053760
def cert2872 : SearchTree := .node [(27, .node [])]
theorem tree2872 : Closed state2872 := by
  apply closeTree state2872 [] cert2872
  · simp
  · decide
def state2882 := stateFrom [23, 6, 1, 0] 574619938 25305280
def cert2882 : SearchTree := .node [(28, .node [])]
theorem tree2882 : Closed state2882 := by
  apply closeTree state2882 [] cert2882
  · simp
  · decide
def state2907 := stateFrom [24, 6, 1, 0] 578814114 17043520
def cert2907 : SearchTree := .node [(13, .node []), (19, .node [])]
theorem tree2907 : Closed state2907 := by
  apply closeTree state2907 [] cert2907
  · simp
  · decide
def state2934 := stateFrom [26, 6, 1, 0] 570425378 84935760
def cert2934 : SearchTree := .node [(7, .node []), (11, .node []), (21, .node []), (27, .node [])]
theorem tree2934 : Closed state2934 := by
  apply closeTree state2934 [] cert2934
  · simp
  · decide
def state2947 := stateFrom [27, 6, 1, 0] 637534258 153092680
def cert2947 : SearchTree := .node [(23, .node [])]
theorem tree2947 : Closed state2947 := by
  apply closeTree state2947 [] cert2947
  · simp
  · decide
def state2960 := stateFrom [28, 6, 1, 0] 704643114 289407300
def cert2960 : SearchTree := .node []
theorem tree2960 : Closed state2960 := by
  apply closeTree state2960 [] cert2960
  · simp
  · decide
def state2961 := stateFrom [6, 1, 0] 570425378 16777280
def cert2961 : SearchTree := .node [(8, .node [(13, .node [])]), (9, .node [(4, .node []), (7, .node []), (14, .node [])]), (10, .hole 0), (12, .hole 1), (13, .node [(24, .node [])]), (14, .hole 2), (15, .hole 3), (16, .hole 4), (17, .hole 5), (18, .hole 6), (19, .hole 7), (20, .hole 8), (21, .hole 9), (22, .hole 10), (23, .hole 11), (24, .hole 12), (26, .hole 13), (27, .hole 14), (28, .hole 15)]
theorem tree2961 : Closed state2961 := by
  apply closeTree state2961 [state2654, state2686, state2717, state2736, state2761, state2770, state2800, state2823, state2838, state2862, state2872, state2882, state2907, state2934, state2947, state2960] cert2961
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2654
    · exact tree2686
    · exact tree2717
    · exact tree2736
    · exact tree2761
    · exact tree2770
    · exact tree2800
    · exact tree2823
    · exact tree2838
    · exact tree2862
    · exact tree2872
    · exact tree2882
    · exact tree2907
    · exact tree2934
    · exact tree2947
    · exact tree2960
  · decide
def state3003 := stateFrom [11, 7, 1, 0] 554697794 76023952
def cert3003 : SearchTree := .node [(12, .node []), (17, .node [])]
theorem tree3003 : Closed state3003 := by
  apply closeTree state3003 [] cert3003
  · simp
  · decide
def state3026 := stateFrom [12, 7, 1, 0] 554174530 42209440
def cert3026 : SearchTree := .node [(13, .node []), (18, .node [])]
theorem tree3026 : Closed state3026 := by
  apply closeTree state3026 [] cert3026
  · simp
  · decide
def state3053 := stateFrom [14, 7, 1, 0] 553787458 8470656
def cert3053 : SearchTree := .node [(8, .node [(20, .node [(12, .node [])])]), (20, .node []), (26, .node [])]
theorem tree3053 : Closed state3053 := by
  apply closeTree state3053 [] cert3053
  · simp
  · decide
def state3074 := stateFrom [15, 7, 1, 0] 553730114 12616064
def cert3074 : SearchTree := .node [(9, .node []), (21, .node [])]
theorem tree3074 : Closed state3074 := by
  apply closeTree state3074 [] cert3074
  · simp
  · decide
def state3098 := stateFrom [16, 7, 1, 0] 553680962 10568320
def cert3098 : SearchTree := .node [(10, .node []), (13, .node []), (17, .node []), (22, .node [])]
theorem tree3098 : Closed state3098 := by
  apply closeTree state3098 [] cert3098
  · simp
  · decide
def state3133 := stateFrom [18, 7, 1, 0] 553787458 9181312
def cert3133 : SearchTree := .node [(12, .node [])]
theorem tree3133 : Closed state3133 := by
  apply closeTree state3133 [] cert3133
  · simp
  · decide
def state3157 := stateFrom [20, 7, 1, 0] 554174530 9577600
def cert3157 : SearchTree := .node [(8, .node [(26, .node [(24, .node [])])]), (26, .node [])]
theorem tree3157 : Closed state3157 := by
  apply closeTree state3157 [] cert3157
  · simp
  · decide
def state3168 := stateFrom [21, 7, 1, 0] 554697794 10568320
def cert3168 : SearchTree := .node [(22, .node []), (27, .node [])]
theorem tree3168 : Closed state3168 := by
  apply closeTree state3168 [] cert3168
  · simp
  · decide
def state3198 := stateFrom [22, 7, 1, 0] 555745858 12616064
def cert3198 : SearchTree := .node [(8, .node []), (13, .node []), (16, .node []), (23, .node []), (28, .node [])]
theorem tree3198 : Closed state3198 := by
  apply closeTree state3198 [] cert3198
  · simp
  · decide
def state3215 := stateFrom [23, 7, 1, 0] 557842754 8470656
def cert3215 : SearchTree := .node [(15, .node [])]
theorem tree3215 : Closed state3215 := by
  apply closeTree state3215 [] cert3215
  · simp
  · decide
def state3246 := stateFrom [25, 7, 1, 0] 553648194 42209440
def cert3246 : SearchTree := .node [(8, .node []), (10, .node []), (16, .node []), (22, .node []), (26, .node [])]
theorem tree3246 : Closed state3246 := by
  apply closeTree state3246 [] cert3246
  · simp
  · decide
def state3263 := stateFrom [26, 7, 1, 0] 587202658 76023952
def cert3263 : SearchTree := .node [(8, .node [])]
theorem tree3263 : Closed state3263 := by
  apply closeTree state3263 [] cert3263
  · simp
  · decide
def state3286 := stateFrom [27, 7, 1, 0] 620757074 143656072
def cert3286 : SearchTree := .node [(3, .node [])]
theorem tree3286 : Closed state3286 := by
  apply closeTree state3286 [] cert3286
  · simp
  · decide
def state3306 := stateFrom [28, 7, 1, 0] 687865930 278921860
def cert3306 : SearchTree := .node [(10, .node []), (13, .node []), (22, .node [])]
theorem tree3306 : Closed state3306 := by
  apply closeTree state3306 [] cert3306
  · simp
  · decide
def state3307 := stateFrom [7, 1, 0] 553648194 8388736
def cert3307 : SearchTree := .node [(9, .node [(3, .node []), (15, .node [])]), (10, .node [(16, .node []), (28, .node [])]), (11, .hole 0), (12, .hole 1), (14, .hole 2), (15, .hole 3), (16, .hole 4), (17, .node [(23, .node [])]), (18, .hole 5), (20, .hole 6), (21, .hole 7), (22, .hole 8), (23, .hole 9), (25, .hole 10), (26, .hole 11), (27, .hole 12), (28, .hole 13)]
theorem tree3307 : Closed state3307 := by
  apply closeTree state3307 [state3003, state3026, state3053, state3074, state3098, state3133, state3157, state3168, state3198, state3215, state3246, state3263, state3286, state3306] cert3307
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3003
    · exact tree3026
    · exact tree3053
    · exact tree3074
    · exact tree3098
    · exact tree3133
    · exact tree3157
    · exact tree3168
    · exact tree3198
    · exact tree3215
    · exact tree3246
    · exact tree3263
    · exact tree3286
    · exact tree3306
  · decide
def state3368 := stateFrom [13, 8, 1, 0] 545525890 37888288
def cert3368 : SearchTree := .node [(14, .node [(20, .node [(18, .node [])])]), (20, .node [])]
theorem tree3368 : Closed state3368 := by
  apply closeTree state3368 [] cert3368
  · simp
  · decide
def state3385 := stateFrom [14, 8, 1, 0] 545398914 21053760
def cert3385 : SearchTree := .node [(15, .node []), (21, .node []), (26, .node [])]
theorem tree3385 : Closed state3385 := by
  apply closeTree state3385 [] cert3385
  · simp
  · decide
def state3423 := stateFrom [16, 8, 1, 0] 545292418 4276480
def cert3423 : SearchTree := .node [(9, .node []), (12, .node []), (17, .node []), (27, .node [])]
theorem tree3423 : Closed state3423 := by
  apply closeTree state3423 [] cert3423
  · simp
  · decide
def state3447 := stateFrom [18, 8, 1, 0] 545398914 5510400
def cert3447 : SearchTree := .node [(25, .node [])]
theorem tree3447 : Closed state3447 := by
  apply closeTree state3447 [] cert3447
  · simp
  · decide
def state3472 := stateFrom [19, 8, 1, 0] 545525890 4720896
def cert3472 : SearchTree := .node [(14, .node []), (20, .node [(26, .node [(6, .node [])])]), (26, .node [])]
theorem tree3472 : Closed state3472 := by
  apply closeTree state3472 [] cert3472
  · simp
  · decide
def state3490 := stateFrom [20, 8, 1, 0] 545785986 5510400
def cert3490 : SearchTree := .node [(9, .node []), (14, .node []), (27, .node [])]
theorem tree3490 : Closed state3490 := by
  apply closeTree state3490 [] cert3490
  · simp
  · decide
def state3501 := stateFrom [21, 8, 1, 0] 546309250 6431488
def cert3501 : SearchTree := .node [(28, .node [])]
theorem tree3501 : Closed state3501 := by
  apply closeTree state3501 [] cert3501
  · simp
  · decide
def state3519 := stateFrom [22, 8, 1, 0] 547357314 4276480
def cert3519 : SearchTree := .node [(15, .node [])]
theorem tree3519 : Closed state3519 := by
  apply closeTree state3519 [] cert3519
  · simp
  · decide
def state3547 := stateFrom [24, 8, 1, 0] 545259650 21053760
def cert3547 : SearchTree := .node [(9, .node []), (15, .node []), (17, .node []), (25, .node [])]
theorem tree3547 : Closed state3547 := by
  apply closeTree state3547 [] cert3547
  · simp
  · decide
end E34C.Sorted30

namespace E34C.Sorted30
set_option maxRecDepth 10000
def state3562 := stateFrom [25, 8, 1, 0] 562036930 37888288
def cert3562 : SearchTree := .node [(9, .node []), (26, .node [])]
theorem tree3562 : Closed state3562 := by
  apply closeTree state3562 [] cert3562
  · simp
  · decide
def state3573 := stateFrom [26, 8, 1, 0] 578814114 71569680
def cert3573 : SearchTree := .node [(3, .node [])]
theorem tree3573 : Closed state3573 := by
  apply closeTree state3573 [] cert3573
  · simp
  · decide
def state3596 := stateFrom [27, 8, 1, 0] 612368530 138938632
def cert3596 : SearchTree := .node [(12, .node []), (20, .node [])]
theorem tree3596 : Closed state3596 := by
  apply closeTree state3596 [] cert3596
  · simp
  · decide
def state3611 := stateFrom [28, 8, 1, 0] 679477386 273679620
def cert3611 : SearchTree := .node [(5, .node [])]
theorem tree3611 : Closed state3611 := by
  apply closeTree state3611 [] cert3611
  · simp
  · decide
def state3612 := stateFrom [8, 1, 0] 545259650 4194560
def cert3612 : SearchTree := .node [(10, .node [(17, .node [])]), (11, .node [(18, .node [])]), (12, .node [(5, .node []), (27, .node [])]), (13, .hole 0), (14, .hole 1), (16, .hole 2), (17, .node []), (18, .hole 3), (19, .hole 4), (20, .hole 5), (21, .hole 6), (22, .hole 7), (24, .hole 8), (25, .hole 9), (26, .hole 10), (27, .hole 11), (28, .hole 12)]
theorem tree3612 : Closed state3612 := by
  apply closeTree state3612 [state3368, state3385, state3423, state3447, state3472, state3490, state3501, state3519, state3547, state3562, state3573, state3596, state3611] cert3612
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3368
    · exact tree3385
    · exact tree3423
    · exact tree3447
    · exact tree3472
    · exact tree3490
    · exact tree3501
    · exact tree3519
    · exact tree3547
    · exact tree3562
    · exact tree3573
    · exact tree3596
    · exact tree3611
  · decide
def state3676 := stateFrom [14, 9, 1, 0] 541204738 35734048
def cert3676 : SearchTree := .node [(10, .node []), (26, .node []), (27, .node [])]
theorem tree3676 : Closed state3676 := by
  apply closeTree state3676 [] cert3676
  · simp
  · decide
def state3723 := stateFrom [16, 9, 1, 0] 541098242 10568320
def cert3723 : SearchTree := .node [(10, .node []), (17, .node []), (24, .node [])]
theorem tree3723 : Closed state3723 := by
  apply closeTree state3723 [] cert3723
  · simp
  · decide
def state3742 := stateFrom [18, 9, 1, 0] 541204738 2363904
def cert3742 : SearchTree := .node [(10, .node []), (26, .node [])]
theorem tree3742 : Closed state3742 := by
  apply closeTree state3742 [] cert3742
  · simp
  · decide
def state3765 := stateFrom [19, 9, 1, 0] 541331714 3673600
def cert3765 : SearchTree := .node [(11, .node []), (21, .node [])]
theorem tree3765 : Closed state3765 := by
  apply closeTree state3765 [] cert3765
  · simp
  · decide
def state3779 := stateFrom [21, 9, 1, 0] 542115074 2363904
def cert3779 : SearchTree := .node [(19, .node [])]
theorem tree3779 : Closed state3779 := by
  apply closeTree state3779 [] cert3779
  · simp
  · decide
def state3807 := stateFrom [23, 9, 1, 0] 541065474 10568320
def cert3807 : SearchTree := .node [(10, .node []), (15, .node []), (17, .node []), (24, .node [])]
theorem tree3807 : Closed state3807 := by
  apply closeTree state3807 [] cert3807
  · simp
  · decide
def state3849 := stateFrom [29, 17, 16, 24, 9, 1, 0] 549454210 322434660
def cert3849 : SearchTree := .node [(6, .node [(21, .node [(13, .node [(14, .node [])]), (14, .node [])])]), (21, .node []), (28, .node [])]
theorem tree3849 : Closed state3849 := by
  apply closeTree state3849 [] cert3849
  · simp
  · decide
def state3850 := stateFrom [17, 16, 24, 9, 1, 0] 549454210 19128896
def cert3850 : SearchTree := .node [(7, .node [(6, .node []), (14, .node [])]), (22, .node [(14, .node []), (21, .node [])]), (29, .hole 0)]
theorem tree3850 : Closed state3850 := by
  apply closeTree state3850 [state3849] cert3850
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3849
  · decide
def state3855 := stateFrom [16, 24, 9, 1, 0] 549454210 18989632
def cert3855 : SearchTree := .node [(17, .hole 0)]
theorem tree3855 : Closed state3855 := by
  apply closeTree state3855 [state3850] cert3855
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3850
  · decide
def state3866 := stateFrom [24, 9, 1, 0] 549454210 18907712
def cert3866 : SearchTree := .node [(10, .node []), (16, .hole 0), (17, .node []), (25, .node [])]
theorem tree3866 : Closed state3866 := by
  apply closeTree state3866 [state3855] cert3866
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3855
  · decide
def state3893 := stateFrom [25, 9, 1, 0] 557842754 35734048
def cert3893 : SearchTree := .node [(3, .node []), (10, .node [(17, .node [])]), (17, .node [])]
theorem tree3893 : Closed state3893 := by
  apply closeTree state3893 [] cert3893
  · simp
  · decide
def state3915 := stateFrom [26, 9, 1, 0] 574619938 69345808
def cert3915 : SearchTree := .node [(4, .node [])]
theorem tree3915 : Closed state3915 := by
  apply closeTree state3915 [] cert3915
  · simp
  · decide
def state3929 := stateFrom [27, 9, 1, 0] 608174354 136581640
def cert3929 : SearchTree := .node [(10, .node [])]
theorem tree3929 : Closed state3929 := by
  apply closeTree state3929 [] cert3929
  · simp
  · decide
def state3944 := stateFrom [28, 9, 1, 0] 675283210 271059460
def cert3944 : SearchTree := .node [(6, .node [])]
theorem tree3944 : Closed state3944 := by
  apply closeTree state3944 [] cert3944
  · simp
  · decide
def state3945 := stateFrom [9, 1, 0] 541065474 2097664
def cert3945 : SearchTree := .node [(11, .node [(19, .node [])]), (12, .node [(10, .node [])]), (13, .node [(21, .node [])]), (14, .hole 0), (15, .node [(7, .node [])]), (16, .hole 1), (18, .hole 2), (19, .hole 3), (21, .hole 4), (23, .hole 5), (24, .hole 6), (25, .hole 7), (26, .hole 8), (27, .hole 9), (28, .hole 10)]
theorem tree3945 : Closed state3945 := by
  apply closeTree state3945 [state3676, state3723, state3742, state3765, state3779, state3807, state3866, state3893, state3915, state3929, state3944] cert3945
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3676
    · exact tree3723
    · exact tree3742
    · exact tree3765
    · exact tree3779
    · exact tree3807
    · exact tree3866
    · exact tree3893
    · exact tree3915
    · exact tree3929
    · exact tree3944
  · decide
def state4005 := stateFrom [15, 10, 1, 0] 539050498 34636832
def cert4005 : SearchTree := .node [(6, .node []), (24, .node [])]
theorem tree4005 : Closed state4005 := by
  apply closeTree state4005 [] cert4005
  · simp
  · decide
def state4041 := stateFrom [16, 10, 1, 0] 539001346 17908800
def cert4041 : SearchTree := .node [(7, .node []), (11, .node []), (13, .node []), (17, .node [(25, .node [])]), (19, .node []), (25, .node []), (28, .node [])]
theorem tree4041 : Closed state4041 := by
  apply closeTree state4041 [] cert4041
  · simp
  · decide
def state4053 := stateFrom [17, 10, 1, 0] 539050498 9577600
def cert4053 : SearchTree := .node [(25, .node [])]
theorem tree4053 : Closed state4053 := by
  apply closeTree state4053 [] cert4053
  · simp
  · decide
def state4066 := stateFrom [18, 10, 1, 0] 539107842 5510400
def cert4066 : SearchTree := .node [(19, .node []), (27, .node [])]
theorem tree4066 : Closed state4066 := by
  apply closeTree state4066 [] cert4066
  · simp
  · decide
def state4083 := stateFrom [20, 10, 1, 0] 539494914 1049600
def cert4083 : SearchTree := .node []
theorem tree4083 : Closed state4083 := by
  apply closeTree state4083 [] cert4083
  · simp
  · decide
def state4112 := stateFrom [22, 10, 1, 0] 538968578 5510400
def cert4112 : SearchTree := .node [(7, .node []), (13, .node []), (16, .node []), (19, .node []), (23, .node []), (25, .node []), (27, .node [])]
theorem tree4112 : Closed state4112 := by
  apply closeTree state4112 [] cert4112
  · simp
  · decide
def state4135 := stateFrom [23, 10, 1, 0] 543163138 9577600
def cert4135 : SearchTree := .node [(11, .node []), (14, .node []), (24, .node [])]
theorem tree4135 : Closed state4135 := by
  apply closeTree state4135 [] cert4135
  · simp
  · decide
def state4156 := stateFrom [24, 10, 1, 0] 547357314 17908800
def cert4156 : SearchTree := .node [(3, .node []), (17, .node [(25, .node [])]), (25, .node [])]
theorem tree4156 : Closed state4156 := by
  apply closeTree state4156 [] cert4156
  · simp
  · decide
def state4186 := stateFrom [25, 10, 1, 0] 555745858 34636832
def cert4186 : SearchTree := .node [(4, .node []), (16, .node []), (17, .node []), (19, .node [])]
theorem tree4186 : Closed state4186 := by
  apply closeTree state4186 [] cert4186
  · simp
  · decide
def state4203 := stateFrom [26, 10, 1, 0] 572523042 68240400
def cert4203 : SearchTree := .node [(11, .node []), (18, .node [])]
theorem tree4203 : Closed state4203 := by
  apply closeTree state4203 [] cert4203
  · simp
  · decide
def state4220 := stateFrom [27, 10, 1, 0] 606077458 135406600
def cert4220 : SearchTree := .node [(6, .node []), (18, .node []), (19, .node [])]
theorem tree4220 : Closed state4220 := by
  apply closeTree state4220 [] cert4220
  · simp
  · decide
end E34C.Sorted30
