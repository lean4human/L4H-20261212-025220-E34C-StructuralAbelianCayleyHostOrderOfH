import Sorted32Compact4Bundle

namespace E34C.Sorted32
set_option maxRecDepth 10000
def state3517 := stateFrom [13, 4, 1, 0] 2685407242 277357072
def cert3517 : SearchTree := .node [(5, .node []), (16, .node []), (24, .node []), (25, .node [])]
theorem tree3517 : Closed state3517 := by
  apply closeTree state3517 [] cert3517
  · simp
  · decide
def state3529 := stateFrom [14, 4, 1, 0] 2684887050 272909328
def cert3529 : SearchTree := .node [(17, .node [])]
theorem tree3529 : Closed state3529 := by
  apply closeTree state3529 [] cert3529
  · simp
  · decide
def state3550 := stateFrom [15, 4, 1, 0] 2684633098 270698512
def cert3550 : SearchTree := .node [(16, .node []), (22, .node [])]
theorem tree3550 : Closed state3550 := by
  apply closeTree state3550 [] cert3550
  · simp
  · decide
def state3569 := stateFrom [16, 4, 1, 0] 2684518410 269553680
def cert3569 : SearchTree := .node [(19, .node [])]
theorem tree3569 : Closed state3569 := by
  apply closeTree state3569 [] cert3569
  · simp
  · decide
def state3603 := stateFrom [17, 4, 1, 0] 2684420106 269131792
def cert3603 : SearchTree := .node [(5, .node []), (7, .node []), (14, .node []), (20, .node [])]
theorem tree3603 : Closed state3603 := by
  apply closeTree state3603 [] cert3603
  · simp
  · decide
def state3656 := stateFrom [18, 4, 1, 0] 2684518410 268714000
def cert3656 : SearchTree := .node [(5, .node [(21, .node [])]), (19, .node [(20, .node []), (21, .node [])]), (20, .node [(21, .node [])]), (21, .node [])]
theorem tree3656 : Closed state3656 := by
  apply closeTree state3656 [] cert3656
  · simp
  · decide
def state3691 := stateFrom [19, 4, 1, 0] 2684633098 269131792
def cert3691 : SearchTree := .node [(5, .node []), (16, .node []), (20, .node [(22, .node [])]), (22, .node [])]
theorem tree3691 : Closed state3691 := by
  apply closeTree state3691 [] cert3691
  · simp
  · decide
def state3730 := stateFrom [20, 4, 1, 0] 2684887050 269553680
def cert3730 : SearchTree := .node [(5, .node []), (7, .node []), (17, .node []), (21, .node []), (23, .node [])]
theorem tree3730 : Closed state3730 := by
  apply closeTree state3730 [] cert3730
  · simp
  · decide
def state3747 := stateFrom [21, 4, 1, 0] 2685407242 270698512
def cert3747 : SearchTree := .node [(5, .node []), (24, .node [])]
theorem tree3747 : Closed state3747 := by
  apply closeTree state3747 [] cert3747
  · simp
  · decide
def state3772 := stateFrom [22, 4, 1, 0] 2686453770 272909328
def cert3772 : SearchTree := .node [(15, .node []), (19, .node []), (25, .node [])]
theorem tree3772 : Closed state3772 := by
  apply closeTree state3772 [] cert3772
  · simp
  · decide
def state3793 := stateFrom [23, 4, 1, 0] 2688549898 277357072
def cert3793 : SearchTree := .node [(7, .node []), (20, .node []), (24, .node []), (26, .node [])]
theorem tree3793 : Closed state3793 := by
  apply closeTree state3793 [] cert3793
  · simp
  · decide
def state3816 := stateFrom [24, 4, 1, 0] 2692743690 286265616
def cert3816 : SearchTree := .node [(13, .node []), (14, .node []), (27, .node [])]
theorem tree3816 : Closed state3816 := by
  apply closeTree state3816 [] cert3816
  · simp
  · decide
def state3838 := stateFrom [25, 4, 1, 0] 2701132042 304089232
def cert3838 : SearchTree := .node [(5, .node []), (28, .node [])]
theorem tree3838 : Closed state3838 := by
  apply closeTree state3838 [] cert3838
  · simp
  · decide
def state3861 := stateFrom [26, 4, 1, 0] 2717909130 339739728
def cert3861 : SearchTree := .node [(5, .node []), (15, .node [])]
theorem tree3861 : Closed state3861 := by
  apply closeTree state3861 [] cert3861
  · simp
  · decide
def state3883 := stateFrom [27, 4, 1, 0] 2751463498 411042352
def cert3883 : SearchTree := .node [(5, .node []), (28, .node [])]
theorem tree3883 : Closed state3883 := by
  apply closeTree state3883 [] cert3883
  · simp
  · decide
def state3941 := stateFrom [30, 4, 1, 0] 2684354570 1409286228
def cert3941 : SearchTree := .node [(5, .node []), (7, .node []), (14, .node []), (17, .node []), (20, .node []), (27, .node [])]
theorem tree3941 : Closed state3941 := by
  apply closeTree state3941 [] cert3941
  · simp
  · decide
def state3942 := stateFrom [4, 1, 0] 2684354570 268435472
def cert3942 : SearchTree := .node [(6, .node [(7, .node []), (9, .node []), (11, .node [])]), (8, .hole 0), (9, .hole 1), (10, .node [(7, .node []), (13, .node [])]), (11, .hole 2), (12, .hole 3), (13, .hole 4), (14, .hole 5), (15, .hole 6), (16, .hole 7), (17, .hole 8), (18, .hole 9), (19, .hole 10), (20, .hole 11), (21, .hole 12), (22, .hole 13), (23, .hole 14), (24, .hole 15), (25, .hole 16), (26, .hole 17), (27, .hole 18), (28, .node []), (30, .hole 19)]
theorem tree3942 : Closed state3942 := by
  apply closeTree state3942 [state3384, state3428, state3476, state3500, state3517, state3529, state3550, state3569, state3603, state3656, state3691, state3730, state3747, state3772, state3793, state3816, state3838, state3861, state3883, state3941] cert3942
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3384
    · exact tree3428
    · exact tree3476
    · exact tree3500
    · exact tree3517
    · exact tree3529
    · exact tree3550
    · exact tree3569
    · exact tree3603
    · exact tree3656
    · exact tree3691
    · exact tree3730
    · exact tree3747
    · exact tree3772
    · exact tree3793
    · exact tree3816
    · exact tree3838
    · exact tree3861
    · exact tree3883
    · exact tree3941
  · decide
def state4008 := stateFrom [8, 5, 1, 0] 2449473682 687866152
def cert4008 : SearchTree := .node [(6, .node []), (9, .node []), (12, .node []), (30, .node [])]
theorem tree4008 : Closed state4008 := by
  apply closeTree state4008 [] cert4008
  · simp
  · decide
def state4062 := stateFrom [10, 5, 1, 0] 2424308242 138413088
def cert4062 : SearchTree := .node [(6, .node [(14, .node [])]), (7, .node []), (8, .node []), (11, .node []), (14, .node [])]
theorem tree4062 : Closed state4062 := by
  apply closeTree state4062 [] cert4062
  · simp
  · decide
def state4097 := stateFrom [11, 5, 1, 0] 2420114450 203425888
def cert4097 : SearchTree := .node [(7, .node []), (8, .node []), (9, .node []), (15, .node []), (21, .node []), (27, .node [])]
theorem tree4097 : Closed state4097 := by
  apply closeTree state4097 [] cert4097
  · simp
  · decide
def state4125 := stateFrom [12, 5, 1, 0] 2418018322 168824992
def cert4125 : SearchTree := .node [(8, .node []), (9, .node []), (13, .node []), (16, .node [])]
theorem tree4125 : Closed state4125 := by
  apply closeTree state4125 [] cert4125
  · simp
  · decide
def state4163 := stateFrom [9, 13, 5, 1, 0] 2416971794 159916832
def cert4163 : SearchTree := .node [(25, .node [(16, .node [(15, .node [])]), (20, .node [(19, .node [])]), (28, .node [(27, .node [])])])]
theorem tree4163 : Closed state4163 := by
  apply closeTree state4163 [] cert4163
  · simp
  · decide
def state4180 := stateFrom [13, 5, 1, 0] 2416971794 151527712
def cert4180 : SearchTree := .node [(6, .node []), (9, .hole 0), (14, .node []), (17, .node []), (25, .node [])]
theorem tree4180 : Closed state4180 := by
  apply closeTree state4180 [state4163] cert4180
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4163
  · decide
def state4219 := stateFrom [14, 5, 1, 0] 2416451602 142885408
def cert4219 : SearchTree := .node [(6, .node []), (15, .node []), (18, .node []), (24, .node [])]
theorem tree4219 : Closed state4219 := by
  apply closeTree state4219 [] cert4219
  · simp
  · decide
def state4251 := stateFrom [16, 5, 1, 0] 2416082962 136382496
def cert4251 : SearchTree := .node [(20, .node [])]
theorem tree4251 : Closed state4251 := by
  apply closeTree state4251 [] cert4251
  · simp
  · decide
end E34C.Sorted32

namespace E34C.Sorted32
set_option maxRecDepth 10000
def state4294 := stateFrom [13, 17, 5, 1, 0] 2432762130 135966752
def cert4294 : SearchTree := .node [(21, .node [(8, .node [(7, .node [])]), (24, .node [(23, .node [])]), (28, .node [(27, .node [])])])]
theorem tree4294 : Closed state4294 := by
  apply closeTree state4294 [] cert4294
  · simp
  · decide
def state4311 := stateFrom [17, 5, 1, 0] 2415984658 135434272
def cert4311 : SearchTree := .node [(6, .node []), (11, .node []), (13, .hole 0), (18, .node []), (21, .node []), (27, .node [])]
theorem tree4311 : Closed state4311 := by
  apply closeTree state4311 [state4294] cert4311
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4294
  · decide
def state4329 := stateFrom [18, 5, 1, 0] 2416082962 135028768
def cert4329 : SearchTree := .node [(20, .node []), (21, .node []), (22, .node [])]
theorem tree4329 : Closed state4329 := by
  apply closeTree state4329 [] cert4329
  · simp
  · decide
def state4360 := stateFrom [20, 5, 1, 0] 2416451602 135434272
def cert4360 : SearchTree := .node [(6, .node [(24, .node [])]), (18, .node []), (21, .node []), (24, .node [])]
theorem tree4360 : Closed state4360 := by
  apply closeTree state4360 [] cert4360
  · simp
  · decide
def state4394 := stateFrom [21, 5, 1, 0] 2416971794 136382496
def cert4394 : SearchTree := .node [(6, .node []), (9, .node []), (17, .node []), (22, .node []), (25, .node [])]
theorem tree4394 : Closed state4394 := by
  apply closeTree state4394 [] cert4394
  · simp
  · decide
def state4420 := stateFrom [22, 5, 1, 0] 2418018322 138576928
def cert4420 : SearchTree := .node [(6, .node []), (23, .node []), (26, .node [])]
theorem tree4420 : Closed state4420 := by
  apply closeTree state4420 [] cert4420
  · simp
  · decide
def state4444 := stateFrom [23, 5, 1, 0] 2420114450 142885408
def cert4444 : SearchTree := .node [(15, .node []), (24, .node []), (27, .node [])]
theorem tree4444 : Closed state4444 := by
  apply closeTree state4444 [] cert4444
  · simp
  · decide
def state4486 := stateFrom [24, 5, 1, 0] 2424308242 151527712
def cert4486 : SearchTree := .node [(6, .node []), (14, .node [(15, .node [])]), (15, .node []), (25, .node [])]
theorem tree4486 : Closed state4486 := by
  apply closeTree state4486 [] cert4486
  · simp
  · decide
def state4500 := stateFrom [25, 5, 1, 0] 2432696594 168824992
def cert4500 : SearchTree := .node [(21, .node [])]
theorem tree4500 : Closed state4500 := by
  apply closeTree state4500 [] cert4500
  · simp
  · decide
def state4512 := stateFrom [26, 5, 1, 0] 2449473682 203425888
def cert4512 : SearchTree := .node [(30, .node [])]
theorem tree4512 : Closed state4512 := by
  apply closeTree state4512 [] cert4512
  · simp
  · decide
def state4543 := stateFrom [27, 5, 1, 0] 2483028050 138413088
def cert4543 : SearchTree := .node [(9, .node []), (11, .node []), (21, .node []), (23, .node [])]
theorem tree4543 : Closed state4543 := by
  apply closeTree state4543 [] cert4543
  · simp
  · decide
def state4589 := stateFrom [9, 29, 5, 1, 0] 2416971794 696255272
def cert4589 : SearchTree := .node [(25, .node [(12, .node [(11, .node [])]), (16, .node []), (20, .node [(19, .node [])])])]
theorem tree4589 : Closed state4589 := by
  apply closeTree state4589 [] cert4589
  · simp
  · decide
def state4607 := stateFrom [29, 5, 1, 0] 2415919122 687866152
def cert4607 : SearchTree := .node [(6, .node []), (7, .node []), (9, .hole 0), (17, .node []), (25, .node []), (27, .node []), (30, .node [])]
theorem tree4607 : Closed state4607 := by
  apply closeTree state4607 [state4589] cert4607
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4589
  · decide
def state4645 := stateFrom [30, 5, 1, 0] 2952790042 1241514148
def cert4645 : SearchTree := .node [(6, .node []), (8, .node []), (9, .node []), (26, .node []), (27, .node [])]
theorem tree4645 : Closed state4645 := by
  apply closeTree state4645 [] cert4645
  · simp
  · decide
def state4646 := stateFrom [5, 1, 0] 2415919122 134217760
def cert4646 : SearchTree := .node [(7, .node [(8, .node [(11, .node [(28, .node [])])]), (11, .node [])]), (8, .hole 0), (10, .hole 1), (11, .hole 2), (12, .hole 3), (13, .hole 4), (14, .hole 5), (15, .node [(6, .node []), (23, .node [])]), (16, .hole 6), (17, .hole 7), (18, .hole 8), (20, .hole 9), (21, .hole 10), (22, .hole 11), (23, .hole 12), (24, .hole 13), (25, .hole 14), (26, .hole 15), (27, .hole 16), (29, .hole 17), (30, .hole 18)]
theorem tree4646 : Closed state4646 := by
  apply closeTree state4646 [state4008, state4062, state4097, state4125, state4180, state4219, state4251, state4311, state4329, state4360, state4394, state4420, state4444, state4486, state4500, state4512, state4543, state4607, state4645] cert4646
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree4008
    · exact tree4062
    · exact tree4097
    · exact tree4125
    · exact tree4180
    · exact tree4219
    · exact tree4251
    · exact tree4311
    · exact tree4329
    · exact tree4360
    · exact tree4394
    · exact tree4420
    · exact tree4444
    · exact tree4486
    · exact tree4500
    · exact tree4512
    · exact tree4543
    · exact tree4607
    · exact tree4645
  · decide
def state4706 := stateFrom [9, 6, 1, 0] 2298478882 612368968
def cert4706 : SearchTree := .node [(4, .node []), (7, .node []), (10, .node []), (11, .node []), (14, .node [])]
theorem tree4706 : Closed state4706 := by
  apply closeTree state4706 [] cert4706
  · simp
  · decide
def state4741 := stateFrom [10, 6, 1, 0] 2290090530 339739728
def cert4741 : SearchTree := .node [(7, .node []), (8, .node []), (11, .node []), (15, .node []), (29, .node [])]
theorem tree4741 : Closed state4741 := by
  apply closeTree state4741 [] cert4741
  · simp
  · decide
def state4790 := stateFrom [16, 12, 6, 1, 0] 2556431410 68390976
def cert4790 : SearchTree := .node []
theorem tree4790 : Closed state4790 := by
  apply closeTree state4790 [] cert4790
  · simp
  · decide
def state4793 := stateFrom [17, 12, 6, 1, 0] 2283800610 68390976
def cert4793 : SearchTree := .node []
theorem tree4793 : Closed state4793 := by
  apply closeTree state4793 [] cert4793
  · simp
  · decide
def state4797 := stateFrom [23, 12, 6, 1, 0] 2283964450 80746048
def cert4797 : SearchTree := .node []
theorem tree4797 : Closed state4797 := by
  apply closeTree state4797 [] cert4797
  · simp
  · decide
def state4801 := stateFrom [12, 6, 1, 0] 2283800610 68161600
def cert4801 : SearchTree := .node [(7, .node [(17, .node [(10, .node [(20, .node [])]), (21, .node [(26, .node [])])]), (23, .node [])]), (13, .node []), (16, .hole 0), (17, .hole 1), (23, .hole 2)]
theorem tree4801 : Closed state4801 := by
  apply closeTree state4801 [state4790, state4793, state4797] cert4801
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree4790
    · exact tree4793
    · exact tree4797
  · decide
def state4840 := stateFrom [14, 6, 1, 0] 2282233890 84164928
def cert4840 : SearchTree := .node [(10, .node []), (15, .node []), (26, .node [])]
theorem tree4840 : Closed state4840 := by
  apply closeTree state4840 [] cert4840
  · simp
  · decide
def state4871 := stateFrom [15, 6, 1, 0] 2281979938 75661888
def cert4871 : SearchTree := .node [(10, .node [(11, .node [(4, .node [(8, .node [])])])]), (11, .node []), (20, .node [])]
theorem tree4871 : Closed state4871 := by
  apply closeTree state4871 [] cert4871
  · simp
  · decide
def state4896 := stateFrom [16, 6, 1, 0] 2281865250 71369792
def cert4896 : SearchTree := .node [(11, .node []), (21, .node []), (23, .node [])]
theorem tree4896 : Closed state4896 := by
  apply closeTree state4896 [] cert4896
  · simp
  · decide
def state4923 := stateFrom [17, 6, 1, 0] 2281766946 69371968
def cert4923 : SearchTree := .node [(7, .node []), (18, .node []), (22, .node [])]
theorem tree4923 : Closed state4923 := by
  apply closeTree state4923 [] cert4923
  · simp
  · decide
end E34C.Sorted32
