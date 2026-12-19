import Sorted31Compact2Bundle

namespace E34C.Sorted31
set_option maxRecDepth 10000
def state2748 := stateFrom [28, 5, 1, 0] 1207959570 343933224
def cert2748 : SearchTree := .node [(6, .node []), (7, .node []), (9, .node []), (16, .node []), (17, .node []), (19, .node []), (24, .node []), (26, .node []), (29, .hole 0)]
theorem tree2748 : Closed state2748 := by
  apply closeTree state2748 [state2747] cert2748
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2747
  · decide
def state2774 := stateFrom [29, 5, 1, 0] 1476395034 620757156
def cert2774 : SearchTree := .node [(6, .node []), (9, .node []), (26, .node [])]
theorem tree2774 : Closed state2774 := by
  apply closeTree state2774 [] cert2774
  · simp
  · decide
def state2775 := stateFrom [5, 1, 0] 1207959570 67108896
def cert2775 : SearchTree := .node [(7, .node [(8, .node [(11, .node [])]), (11, .node [])]), (8, .node [(6, .node []), (9, .node []), (12, .node [])]), (10, .hole 0), (11, .hole 1), (12, .hole 2), (13, .hole 3), (14, .hole 4), (15, .hole 5), (17, .hole 6), (18, .hole 7), (19, .hole 8), (20, .hole 9), (21, .hole 10), (22, .hole 11), (23, .hole 12), (24, .hole 13), (25, .hole 14), (26, .hole 15), (28, .hole 16), (29, .hole 17)]
theorem tree2775 : Closed state2775 := by
  apply closeTree state2775 [state2423, state2453, state2472, state2494, state2514, state2527, state2540, state2563, state2588, state2599, state2612, state2625, state2659, state2680, state2691, state2703, state2748, state2774] cert2775
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2423
    · exact tree2453
    · exact tree2472
    · exact tree2494
    · exact tree2514
    · exact tree2527
    · exact tree2540
    · exact tree2563
    · exact tree2588
    · exact tree2599
    · exact tree2612
    · exact tree2625
    · exact tree2659
    · exact tree2680
    · exact tree2691
    · exact tree2703
    · exact tree2748
    · exact tree2774
  · decide
def state2846 := stateFrom [10, 6, 1, 0] 1145045538 169870416
def cert2846 : SearchTree := .node [(11, .node []), (15, .node []), (28, .node [])]
theorem tree2846 : Closed state2846 := by
  apply closeTree state2846 [] cert2846
  · simp
  · decide
def state2880 := stateFrom [12, 6, 1, 0] 1141901346 34082880
def cert2880 : SearchTree := .node [(7, .node [(17, .node [(10, .node [])])]), (16, .node []), (17, .node [])]
theorem tree2880 : Closed state2880 := by
  apply closeTree state2880 [] cert2880
  · simp
  · decide
def state2900 := stateFrom [13, 6, 1, 0] 1141379106 50602176
def cert2900 : SearchTree := .node [(18, .node []), (25, .node [])]
theorem tree2900 : Closed state2900 := by
  apply closeTree state2900 [] cert2900
  · simp
  · decide
def state2918 := stateFrom [14, 6, 1, 0] 1141121058 42090816
def cert2918 : SearchTree := .node [(10, .node []), (15, .node [])]
theorem tree2918 : Closed state2918 := by
  apply closeTree state2918 [] cert2918
  · simp
  · decide
def state2928 := stateFrom [15, 6, 1, 0] 1140998178 37847616
def cert2928 : SearchTree := .node [(20, .node [])]
theorem tree2928 : Closed state2928 := by
  apply closeTree state2928 [] cert2928
  · simp
  · decide
def state2948 := stateFrom [17, 6, 1, 0] 1140949026 34752576
def cert2948 : SearchTree := .node [(7, .node []), (21, .node []), (22, .node [])]
theorem tree2948 : Closed state2948 := by
  apply closeTree state2948 [] cert2948
  · simp
  · decide
def state2968 := stateFrom [18, 6, 1, 0] 1140998178 34353216
def cert2968 : SearchTree := .node [(13, .node []), (23, .node [])]
theorem tree2968 : Closed state2968 := by
  apply closeTree state2968 [] cert2968
  · simp
  · decide
def state2996 := stateFrom [20, 6, 1, 0] 1141379106 34752576
def cert2996 : SearchTree := .node [(7, .node [(25, .node [])]), (25, .node [])]
theorem tree2996 : Closed state2996 := by
  apply closeTree state2996 [] cert2996
  · simp
  · decide
def state3014 := stateFrom [21, 6, 1, 0] 1141901346 35750976
def cert3014 : SearchTree := .node [(17, .node [])]
theorem tree3014 : Closed state3014 := by
  apply closeTree state3014 [] cert3014
  · simp
  · decide
def state3029 := stateFrom [22, 6, 1, 0] 1142948898 37847616
def cert3029 : SearchTree := .node [(17, .node [])]
theorem tree3029 : Closed state3029 := by
  apply closeTree state3029 [] cert3029
  · simp
  · decide
def state3042 := stateFrom [23, 6, 1, 0] 1145045538 42090816
def cert3042 : SearchTree := .node [(24, .node []), (28, .node [])]
theorem tree3042 : Closed state3042 := by
  apply closeTree state3042 [] cert3042
  · simp
  · decide
def state3054 := stateFrom [24, 6, 1, 0] 1149239586 50602176
def cert3054 : SearchTree := .node [(29, .node [])]
theorem tree3054 : Closed state3054 := by
  apply closeTree state3054 [] cert3054
  · simp
  · decide
def state3072 := stateFrom [25, 6, 1, 0] 1157628066 34082880
def cert3072 : SearchTree := .node [(20, .node [])]
theorem tree3072 : Closed state3072 := by
  apply closeTree state3072 [] cert3072
  · simp
  · decide
def state3116 := stateFrom [27, 6, 1, 0] 1140850722 169870416
def cert3116 : SearchTree := .node [(7, .node [(22, .node [(15, .node [(10, .node [])]), (20, .node [])])]), (11, .node []), (22, .node []), (28, .node [])]
theorem tree3116 : Closed state3116 := by
  apply closeTree state3116 [] cert3116
  · simp
  · decide
def state3135 := stateFrom [28, 6, 1, 0] 1275068466 306184776
def cert3135 : SearchTree := .node [(10, .node []), (24, .node []), (29, .node [])]
theorem tree3135 : Closed state3135 := by
  apply closeTree state3135 [] cert3135
  · simp
  · decide
def state3149 := stateFrom [6, 1, 0] 1140850722 33554496
def cert3149 : SearchTree := .node [(8, .node [(13, .node [])]), (9, .node [(4, .node []), (7, .node []), (10, .node []), (14, .node [])]), (10, .hole 0), (12, .hole 1), (13, .hole 2), (14, .hole 3), (15, .hole 4), (17, .hole 5), (18, .hole 6), (20, .hole 7), (21, .hole 8), (22, .hole 9), (23, .hole 10), (24, .hole 11), (25, .hole 12), (27, .hole 13), (28, .hole 14), (29, .node [])]
theorem tree3149 : Closed state3149 := by
  apply closeTree state3149 [state2846, state2880, state2900, state2918, state2928, state2948, state2968, state2996, state3014, state3029, state3042, state3054, state3072, state3116, state3135] cert3149
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2846
    · exact tree2880
    · exact tree2900
    · exact tree2918
    · exact tree2928
    · exact tree2948
    · exact tree2968
    · exact tree2996
    · exact tree3014
    · exact tree3029
    · exact tree3042
    · exact tree3054
    · exact tree3072
    · exact tree3116
    · exact tree3135
  · decide
def state3215 := stateFrom [11, 7, 1, 0] 1109394498 152045712
def cert3215 : SearchTree := .node [(5, .node []), (9, .node []), (12, .node [(17, .node [])]), (17, .node [])]
theorem tree3215 : Closed state3215 := by
  apply closeTree state3215 [] cert3215
  · simp
  · decide
def state3237 := stateFrom [12, 7, 1, 0] 1108346946 84414624
def cert3237 : SearchTree := .node [(13, .node []), (18, .node []), (27, .node [])]
theorem tree3237 : Closed state3237 := by
  apply closeTree state3237 [] cert3237
  · simp
  · decide
def state3265 := stateFrom [14, 7, 1, 0] 1107566658 16924800
def cert3265 : SearchTree := .node [(8, .node [(27, .node [])]), (20, .node []), (27, .node [])]
theorem tree3265 : Closed state3265 := by
  apply closeTree state3265 [] cert3265
  · simp
  · decide
def state3283 := stateFrom [15, 7, 1, 0] 1107443778 25264512
def cert3283 : SearchTree := .node [(21, .node []), (24, .node [])]
theorem tree3283 : Closed state3283 := by
  apply closeTree state3283 [] cert3283
  · simp
  · decide
def state3300 := stateFrom [17, 7, 1, 0] 1107394626 19022976
def cert3300 : SearchTree := .node [(8, .node []), (12, .node []), (22, .node []), (23, .node [])]
theorem tree3300 : Closed state3300 := by
  apply closeTree state3300 [] cert3300
  · simp
  · decide
def state3316 := stateFrom [18, 7, 1, 0] 1107443778 18098304
def cert3316 : SearchTree := .node [(13, .node []), (24, .node [])]
theorem tree3316 : Closed state3316 := by
  apply closeTree state3316 [] cert3316
  · simp
  · decide
def state3346 := stateFrom [19, 7, 1, 0] 1107566658 17305728
def cert3346 : SearchTree := .node [(8, .node []), (20, .node [])]
theorem tree3346 : Closed state3346 := by
  apply closeTree state3346 [] cert3346
  · simp
  · decide
def state3380 := stateFrom [21, 7, 1, 0] 1108346946 19022976
def cert3380 : SearchTree := .node [(27, .node [])]
theorem tree3380 : Closed state3380 := by
  apply closeTree state3380 [] cert3380
  · simp
  · decide
def state3405 := stateFrom [22, 7, 1, 0] 1109394498 21070464
def cert3405 : SearchTree := .node [(12, .node [(17, .node [(5, .node [])])]), (17, .node []), (28, .node [])]
theorem tree3405 : Closed state3405 := by
  apply closeTree state3405 [] cert3405
  · simp
  · decide
def state3417 := stateFrom [23, 7, 1, 0] 1111491138 25264512
def cert3417 : SearchTree := .node [(29, .node [])]
theorem tree3417 : Closed state3417 := by
  apply closeTree state3417 [] cert3417
  · simp
  · decide
def state3437 := stateFrom [24, 7, 1, 0] 1115685186 16924800
def cert3437 : SearchTree := .node [(15, .node []), (16, .node [])]
theorem tree3437 : Closed state3437 := by
  apply closeTree state3437 [] cert3437
  · simp
  · decide
end E34C.Sorted31

namespace E34C.Sorted31
set_option maxRecDepth 10000
def state3467 := stateFrom [26, 7, 1, 0] 1107296322 84414624
def cert3467 : SearchTree := .node [(8, .node []), (20, .node []), (27, .node [])]
theorem tree3467 : Closed state3467 := by
  apply closeTree state3467 [] cert3467
  · simp
  · decide
def state3491 := stateFrom [27, 7, 1, 0] 1174405218 152045712
def cert3491 : SearchTree := .node [(8, .node []), (12, .node []), (13, .node []), (17, .node []), (22, .node []), (28, .node [])]
theorem tree3491 : Closed state3491 := by
  apply closeTree state3491 [] cert3491
  · simp
  · decide
def state3514 := stateFrom [28, 7, 1, 0] 1241514066 287310984
def cert3514 : SearchTree := .node [(3, .node [])]
theorem tree3514 : Closed state3514 := by
  apply closeTree state3514 [] cert3514
  · simp
  · decide
def state3530 := stateFrom [29, 7, 1, 0] 1375731786 557843076
def cert3530 : SearchTree := .node [(13, .node []), (23, .node [])]
theorem tree3530 : Closed state3530 := by
  apply closeTree state3530 [] cert3530
  · simp
  · decide
def state3531 := stateFrom [7, 1, 0] 1107296322 16777344
def cert3531 : SearchTree := .node [(9, .node [(3, .node []), (15, .node [])]), (10, .node [(16, .node []), (29, .node [])]), (11, .hole 0), (12, .hole 1), (14, .hole 2), (15, .hole 3), (17, .hole 4), (18, .hole 5), (19, .hole 6), (20, .node [(8, .node [])]), (21, .hole 7), (22, .hole 8), (23, .hole 9), (24, .hole 10), (26, .hole 11), (27, .hole 12), (28, .hole 13), (29, .hole 14)]
theorem tree3531 : Closed state3531 := by
  apply closeTree state3531 [state3215, state3237, state3265, state3283, state3300, state3316, state3346, state3380, state3405, state3417, state3437, state3467, state3491, state3514, state3530] cert3531
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3215
    · exact tree3237
    · exact tree3265
    · exact tree3283
    · exact tree3300
    · exact tree3316
    · exact tree3346
    · exact tree3380
    · exact tree3405
    · exact tree3417
    · exact tree3437
    · exact tree3467
    · exact tree3491
    · exact tree3514
    · exact tree3530
  · decide
def state3588 := stateFrom [13, 8, 1, 0] 1091047554 75768096
def cert3588 : SearchTree := .node [(14, .node [])]
theorem tree3588 : Closed state3588 := by
  apply closeTree state3588 [] cert3588
  · simp
  · decide
def state3626 := stateFrom [26, 14, 8, 1, 0] 1091317890 109199712
def cert3626 : SearchTree := .node [(27, .node [(12, .node []), (18, .node [(6, .node [])])])]
theorem tree3626 : Closed state3626 := by
  apply closeTree state3626 [] cert3626
  · simp
  · decide
def state3629 := stateFrom [14, 8, 1, 0] 1090789506 42090816
def cert3629 : SearchTree := .node [(15, .node [(27, .node [(12, .node [])])]), (21, .node []), (26, .hole 0), (27, .node [])]
theorem tree3629 : Closed state3629 := by
  apply closeTree state3629 [state3626] cert3629
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3626
  · decide
def state3656 := stateFrom [17, 8, 1, 0] 1090617474 12731136
def cert3656 : SearchTree := .node [(10, .node []), (18, .node []), (23, .node [])]
theorem tree3656 : Closed state3656 := by
  apply closeTree state3656 [] cert3656
  · simp
  · decide
def state3679 := stateFrom [19, 8, 1, 0] 1090789506 9967872
def cert3679 : SearchTree := .node [(26, .node [])]
theorem tree3679 : Closed state3679 := by
  apply closeTree state3679 [] cert3679
  · simp
  · decide
def state3697 := stateFrom [21, 8, 1, 0] 1091569794 10757376
def cert3697 : SearchTree := .node [(9, .node []), (28, .node [])]
theorem tree3697 : Closed state3697 := by
  apply closeTree state3697 [] cert3697
  · simp
  · decide
def state3716 := stateFrom [22, 8, 1, 0] 1092617346 12731136
def cert3716 : SearchTree := .node [(15, .node []), (23, .node []), (29, .node [])]
theorem tree3716 : Closed state3716 := by
  apply closeTree state3716 [] cert3716
  · simp
  · decide
def state3735 := stateFrom [23, 8, 1, 0] 1094713986 8487168
def cert3735 : SearchTree := .node [(17, .node [])]
theorem tree3735 : Closed state3735 := by
  apply closeTree state3735 [] cert3735
  · simp
  · decide
def state3767 := stateFrom [29, 25, 8, 1, 0] 1226835090 847397196
def cert3767 : SearchTree := .node []
theorem tree3767 : Closed state3767 := by
  apply closeTree state3767 [] cert3767
  · simp
  · decide
def state3768 := stateFrom [25, 8, 1, 0] 1090519170 42090816
def cert3768 : SearchTree := .node [(9, .node [(10, .node [])]), (10, .node []), (15, .node []), (18, .node []), (23, .node []), (26, .node []), (27, .node []), (29, .hole 0)]
theorem tree3768 : Closed state3768 := by
  apply closeTree state3768 [state3767] cert3768
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3767
  · decide
def state3791 := stateFrom [26, 8, 1, 0] 1124073666 75768096
def cert3791 : SearchTree := .node [(14, .node []), (15, .node []), (19, .node []), (27, .node [])]
theorem tree3791 : Closed state3791 := by
  apply closeTree state3791 [] cert3791
  · simp
  · decide
def state3807 := stateFrom [27, 8, 1, 0] 1157628066 143134992
def cert3807 : SearchTree := .node [(3, .node [])]
theorem tree3807 : Closed state3807 := by
  apply closeTree state3807 [] cert3807
  · simp
  · decide
def state3827 := stateFrom [28, 8, 1, 0] 1224736914 277874952
def cert3827 : SearchTree := .node [(9, .node []), (29, .node [])]
theorem tree3827 : Closed state3827 := by
  apply closeTree state3827 [] cert3827
  · simp
  · decide
def state3843 := stateFrom [29, 8, 1, 0] 1358954634 547357956
def cert3843 : SearchTree := .node [(5, .node [])]
theorem tree3843 : Closed state3843 := by
  apply closeTree state3843 [] cert3843
  · simp
  · decide
def state3844 := stateFrom [8, 1, 0] 1090519170 8388864
def cert3844 : SearchTree := .node [(10, .node [(17, .node []), (19, .node [])]), (11, .node [(18, .node [])]), (12, .node [(19, .node [])]), (13, .hole 0), (14, .hole 1), (17, .hole 2), (18, .node []), (19, .hole 3), (21, .hole 4), (22, .hole 5), (23, .hole 6), (25, .hole 7), (26, .hole 8), (27, .hole 9), (28, .hole 10), (29, .hole 11)]
theorem tree3844 : Closed state3844 := by
  apply closeTree state3844 [state3588, state3629, state3656, state3679, state3697, state3716, state3735, state3768, state3791, state3807, state3827, state3843] cert3844
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3588
    · exact tree3629
    · exact tree3656
    · exact tree3679
    · exact tree3697
    · exact tree3716
    · exact tree3735
    · exact tree3768
    · exact tree3791
    · exact tree3807
    · exact tree3827
    · exact tree3843
  · decide
def state3918 := stateFrom [14, 9, 1, 0] 1082401026 71451168
def cert3918 : SearchTree := .node [(10, .node []), (22, .node []), (27, .node [])]
theorem tree3918 : Closed state3918 := by
  apply closeTree state3918 [] cert3918
  · simp
  · decide
def state3937 := stateFrom [15, 9, 1, 0] 1082278146 37847616
def cert3937 : SearchTree := .node [(16, .node [])]
theorem tree3937 : Closed state3937 := by
  apply closeTree state3937 [] cert3937
  · simp
  · decide
def state3964 := stateFrom [18, 9, 1, 0] 1082278146 4465152
def cert3964 : SearchTree := .node [(10, .node [(26, .node [])]), (26, .node [])]
theorem tree3964 : Closed state3964 := by
  apply closeTree state3964 [] cert3964
  · simp
  · decide
def state3976 := stateFrom [19, 9, 1, 0] 1082401026 6821376
def cert3976 : SearchTree := .node [(27, .node [])]
theorem tree3976 : Closed state3976 := by
  apply closeTree state3976 [] cert3976
  · simp
  · decide
def state3997 := stateFrom [20, 9, 1, 0] 1082659074 5245440
def cert3997 : SearchTree := .node [(16, .node []), (21, .node []), (28, .node [])]
theorem tree3997 : Closed state3997 := by
  apply closeTree state3997 [] cert3997
  · simp
  · decide
def state4024 := stateFrom [21, 9, 1, 0] 1083181314 6821376
def cert4024 : SearchTree := .node [(10, .node []), (13, .node []), (29, .node [])]
theorem tree4024 : Closed state4024 := by
  apply closeTree state4024 [] cert4024
  · simp
  · decide
def state4044 := stateFrom [22, 9, 1, 0] 1084228866 4465152
def cert4044 : SearchTree := .node [(14, .node [])]
theorem tree4044 : Closed state4044 := by
  apply closeTree state4044 [] cert4044
  · simp
  · decide
def state4066 := stateFrom [24, 9, 1, 0] 1082130690 21070464
def cert4066 : SearchTree := .node [(10, .node []), (13, .node [])]
theorem tree4066 : Closed state4066 := by
  apply closeTree state4066 [] cert4066
  · simp
  · decide
def state4083 := stateFrom [25, 9, 1, 0] 1098908034 37847616
def cert4083 : SearchTree := .node [(17, .node []), (26, .node [])]
theorem tree4083 : Closed state4083 := by
  apply closeTree state4083 [] cert4083
  · simp
  · decide
def state4102 := stateFrom [26, 9, 1, 0] 1115685186 71451168
def cert4102 : SearchTree := .node [(3, .node []), (10, .node [])]
theorem tree4102 : Closed state4102 := by
  apply closeTree state4102 [] cert4102
  · simp
  · decide
def state4124 := stateFrom [27, 9, 1, 0] 1149239586 138682896
def cert4124 : SearchTree := .node [(4, .node [])]
theorem tree4124 : Closed state4124 := by
  apply closeTree state4124 [] cert4124
  · simp
  · decide
def state4136 := stateFrom [28, 9, 1, 0] 1216348434 273158664
def cert4136 : SearchTree := .node [(13, .node []), (29, .node [])]
theorem tree4136 : Closed state4136 := by
  apply closeTree state4136 [] cert4136
  · simp
  · decide
def state4157 := stateFrom [29, 9, 1, 0] 1350566154 542116356
def cert4157 : SearchTree := .node [(6, .node []), (21, .node [])]
theorem tree4157 : Closed state4157 := by
  apply closeTree state4157 [] cert4157
  · simp
  · decide
end E34C.Sorted31
