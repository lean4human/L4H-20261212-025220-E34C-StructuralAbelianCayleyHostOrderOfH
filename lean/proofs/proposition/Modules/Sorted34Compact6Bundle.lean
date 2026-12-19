import Sorted34Compact4Bundle

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state3003 := stateFrom [31, 22, 2, 1, 0] 9162465826 7521456156
def cert3003 : SearchTree := .node []
theorem tree3003 : Closed state3003 := by
  apply closeTree state3003 [] cert3003
  · simp
  · decide
def state3005 := stateFrom [22, 2, 1, 0] 8592039938 4300230660
def cert3005 : SearchTree := .node [(3, .node []), (5, .node []), (9, .hole 0), (12, .node []), (15, .hole 1), (19, .node []), (23, .node [(30, .node [])]), (25, .node []), (29, .node []), (30, .hole 2), (31, .hole 3)]
theorem tree3005 : Closed state3005 := by
  apply closeTree state3005 [state2927, state2977, state3002, state3003] cert3005
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree2927
    · exact tree2977
    · exact tree3002
    · exact tree3003
  · decide
def state3076 := stateFrom [11, 23, 2, 1, 0] 8627687938 4322241540
def cert3076 : SearchTree := .node [(14, .node [(9, .node [(6, .node []), (18, .node []), (21, .node [])]), (25, .node [(16, .node []), (28, .node [])])])]
theorem tree3076 : Closed state3076 := by
  apply closeTree state3076 [] cert3076
  · simp
  · decide
def state3098 := stateFrom [20, 23, 2, 1, 0] 10741944330 4307085316
def cert3098 : SearchTree := .node []
theorem tree3098 : Closed state3098 := by
  apply closeTree state3098 [] cert3098
  · simp
  · decide
def state3113 := stateFrom [24, 23, 2, 1, 0] 8594132994 4322241540
def cert3113 : SearchTree := .node [(30, .node [(6, .node [(5, .node [])])])]
theorem tree3113 : Closed state3113 := by
  apply closeTree state3113 [] cert3113
  · simp
  · decide
def state3114 := stateFrom [26, 23, 2, 1, 0] 10758394890 4406127364
def cert3114 : SearchTree := .node []
theorem tree3114 : Closed state3114 := by
  apply closeTree state3114 [] cert3114
  · simp
  · decide
def state3117 := stateFrom [30, 23, 2, 1, 0] 8996786370 5916076084
def cert3117 : SearchTree := .node []
theorem tree3117 : Closed state3117 := by
  apply closeTree state3117 [] cert3117
  · simp
  · decide
def state3120 := stateFrom [23, 2, 1, 0] 8594132994 4305463300
def cert3120 : SearchTree := .node [(3, .node []), (6, .node []), (7, .node [(24, .node [])]), (9, .node []), (11, .hole 0), (14, .node []), (16, .node []), (19, .node []), (20, .hole 1), (24, .hole 2), (26, .hole 3), (30, .hole 4)]
theorem tree3120 : Closed state3120 := by
  apply closeTree state3120 [state3076, state3098, state3113, state3114, state3117] cert3120
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree3076
    · exact tree3098
    · exact tree3113
    · exact tree3114
    · exact tree3117
  · decide
def state3219 := stateFrom [17, 30, 13, 24, 2, 1, 0] 8866891842 6063764660
def cert3219 : SearchTree := .node [(16, .node [])]
theorem tree3219 : Closed state3219 := by
  apply closeTree state3219 [] cert3219
  · simp
  · decide
def state3233 := stateFrom [28, 30, 13, 24, 2, 1, 0] 8866891842 6130546100
def cert3233 : SearchTree := .node [(5, .node []), (22, .node [(27, .node [])]), (27, .node [])]
theorem tree3233 : Closed state3233 := by
  apply closeTree state3233 [] cert3233
  · simp
  · decide
def state3252 := stateFrom [33, 30, 13, 24, 2, 1, 0] 8866891842 8110765628
def cert3252 : SearchTree := .node [(5, .node []), (16, .node []), (22, .node [])]
theorem tree3252 : Closed state3252 := by
  apply closeTree state3252 [] cert3252
  · simp
  · decide
def state3253 := stateFrom [30, 13, 24, 2, 1, 0] 8866891842 5928662068
def cert3253 : SearchTree := .node [(6, .node [(5, .node [])]), (11, .node [(5, .node []), (10, .node [(22, .node [])]), (22, .node [])]), (17, .hole 0), (28, .hole 1), (33, .hole 2)]
theorem tree3253 : Closed state3253 := by
  apply closeTree state3253 [state3219, state3233, state3252] cert3253
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree3219
    · exact tree3233
    · exact tree3252
  · decide
def state3256 := stateFrom [13, 24, 2, 1, 0] 8598325250 4318049284
def cert3256 : SearchTree := .node [(19, .node [(5, .node []), (11, .node [(22, .node [])]), (17, .node [(22, .node [])]), (28, .node [(22, .node [])])]), (30, .hole 0)]
theorem tree3256 : Closed state3256 := by
  apply closeTree state3256 [state3253] cert3256
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3253
  · decide
def state3284 := stateFrom [19, 24, 2, 1, 0] 9135327266 4316828676
def cert3284 : SearchTree := .node [(25, .node [(11, .node []), (17, .node [(22, .node [])]), (28, .node [(22, .node [])])])]
theorem tree3284 : Closed state3284 := by
  apply closeTree state3284 [] cert3284
  · simp
  · decide
def state3292 := stateFrom [25, 24, 2, 1, 0] 8598325250 4349498884
def cert3292 : SearchTree := .node []
theorem tree3292 : Closed state3292 := by
  apply closeTree state3292 [] cert3292
  · simp
  · decide
def state3294 := stateFrom [27, 24, 2, 1, 0] 10779363850 4517270916
def cert3294 : SearchTree := .node []
theorem tree3294 : Closed state3294 := by
  apply closeTree state3294 [] cert3294
  · simp
  · decide
def state3296 := stateFrom [30, 24, 2, 1, 0] 8866760770 5926556724
def cert3296 : SearchTree := .node []
theorem tree3296 : Closed state3296 := by
  apply closeTree state3296 [] cert3296
  · simp
  · decide
def state3298 := stateFrom [32, 24, 2, 1, 0] 9739176210 6463427596
def cert3298 : SearchTree := .node []
theorem tree3298 : Closed state3298 := by
  apply closeTree state3298 [] cert3298
  · simp
  · decide
def state3299 := stateFrom [24, 2, 1, 0] 8598325250 4315943940
def cert3299 : SearchTree := .node [(3, .node []), (5, .node []), (7, .node [(25, .node [])]), (8, .node [(25, .node [])]), (13, .hole 0), (15, .node []), (19, .hole 1), (20, .node []), (25, .hole 2), (27, .hole 3), (30, .hole 4), (32, .hole 5)]
theorem tree3299 : Closed state3299 := by
  apply closeTree state3299 [state3256, state3284, state3292, state3294, state3296, state3298] cert3299
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3256
    · exact tree3284
    · exact tree3292
    · exact tree3294
    · exact tree3296
    · exact tree3298
  · decide
def state3333 := stateFrom [33, 15, 3, 25, 2, 1, 0] 8613016578 7627197212
def cert3333 : SearchTree := .node [(9, .node [(32, .node [])]), (20, .node []), (32, .node [])]
theorem tree3333 : Closed state3333 := by
  apply closeTree state3333 [] cert3333
  · simp
  · decide
def state3334 := stateFrom [15, 3, 25, 2, 1, 0] 8613016578 6486018572
def cert3334 : SearchTree := .node [(10, .node [(9, .node [(32, .node [])]), (31, .node []), (32, .node [])]), (21, .node [(9, .node [])]), (33, .hole 0)]
theorem tree3334 : Closed state3334 := by
  apply closeTree state3334 [state3333] cert3334
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3333
  · decide
def state3341 := stateFrom [3, 25, 2, 1, 0] 8610911234 6484396556
def cert3341 : SearchTree := .node [(15, .hole 0)]
theorem tree3341 : Closed state3341 := by
  apply closeTree state3341 [state3334] cert3341
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3334
  · decide
def state3428 := stateFrom [26, 12, 25, 2, 1, 0] 8609883138 4408220420
def cert3428 : SearchTree := .node [(10, .node [(30, .node [])]), (20, .node [])]
theorem tree3428 : Closed state3428 := by
  apply closeTree state3428 [] cert3428
  · simp
  · decide
def state3433 := stateFrom [12, 25, 2, 1, 0] 8608818178 4341111300
def cert3433 : SearchTree := .node [(15, .node [(10, .node [(7, .node [])]), (21, .node [(8, .node [])]), (31, .node [])]), (26, .hole 0)]
theorem tree3433 : Closed state3433 := by
  apply closeTree state3433 [state3428] cert3433
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3428
  · decide
def state3445 := stateFrom [17, 25, 2, 1, 0] 8674379010 4337371652
def cert3445 : SearchTree := .node []
theorem tree3445 : Closed state3445 := by
  apply closeTree state3445 [] cert3445
  · simp
  · decide
def state3450 := stateFrom [19, 25, 2, 1, 0] 8875279426 4337797636
def cert3450 : SearchTree := .node []
theorem tree3450 : Closed state3450 := by
  apply closeTree state3450 [] cert3450
  · simp
  · decide
def state3454 := stateFrom [20, 25, 2, 1, 0] 9143911458 4338534916
def cert3454 : SearchTree := .node []
theorem tree3454 : Closed state3454 := by
  apply closeTree state3454 [] cert3454
  · simp
  · decide
def state3457 := stateFrom [21, 25, 2, 1, 0] 9681011730 4340083204
def cert3457 : SearchTree := .node []
theorem tree3457 : Closed state3457 := by
  apply closeTree state3457 [] cert3457
  · simp
  · decide
def state3460 := stateFrom [22, 25, 2, 1, 0] 10755261450 4343216644
def cert3460 : SearchTree := .node []
theorem tree3460 : Closed state3460 := by
  apply closeTree state3460 [] cert3460
  · simp
  · decide
def state3480 := stateFrom [26, 25, 2, 1, 0] 8606712834 4404022020
def cert3480 : SearchTree := .node [(31, .node [(5, .node [(4, .node [])]), (10, .node [(4, .node []), (9, .node [])])])]
theorem tree3480 : Closed state3480 := by
  apply closeTree state3480 [] cert3480
  · simp
  · decide
def state3481 := stateFrom [28, 25, 2, 1, 0] 10821305610 4739566276
def cert3481 : SearchTree := .node []
theorem tree3481 : Closed state3481 := by
  apply closeTree state3481 [] cert3481
  · simp
  · decide
def state3483 := stateFrom [31, 25, 2, 1, 0] 9412019298 7558138396
def cert3483 : SearchTree := .node []
theorem tree3483 : Closed state3483 := by
  apply closeTree state3483 [] cert3483
  · simp
  · decide
end E34C.Sorted34

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state3485 := stateFrom [25, 2, 1, 0] 8606712834 4336912900
def cert3485 : SearchTree := .node [(3, .hole 0), (5, .node []), (6, .node [(21, .node [])]), (7, .node []), (8, .node []), (9, .node [(26, .node [])]), (12, .hole 1), (15, .node []), (17, .hole 2), (19, .hole 3), (20, .hole 4), (21, .hole 5), (22, .hole 6), (26, .hole 7), (28, .hole 8), (31, .hole 9)]
theorem tree3485 : Closed state3485 := by
  apply closeTree state3485 [state3341, state3433, state3445, state3450, state3454, state3457, state3460, state3480, state3481, state3483] cert3485
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3341
    · exact tree3433
    · exact tree3445
    · exact tree3450
    · exact tree3454
    · exact tree3457
    · exact tree3460
    · exact tree3480
    · exact tree3481
    · exact tree3483
  · decide
def state3510 := stateFrom [33, 14, 3, 26, 2, 1, 0] 8636078594 7738025372
def cert3510 : SearchTree := .node [(21, .node []), (32, .node [])]
theorem tree3510 : Closed state3510 := by
  apply closeTree state3510 [] cert3510
  · simp
  · decide
def state3511 := stateFrom [14, 3, 26, 2, 1, 0] 8636078594 6529508620
def cert3511 : SearchTree := .node [(9, .node [(20, .node []), (21, .node []), (32, .node [])]), (22, .node [(21, .node [])]), (33, .hole 0)]
theorem tree3511 : Closed state3511 := by
  apply closeTree state3511 [state3510] cert3511
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3510
  · decide
def state3527 := stateFrom [3, 26, 2, 1, 0] 8631880194 6526338316
def cert3527 : SearchTree := .node [(14, .hole 0), (15, .node [(33, .node [])])]
theorem tree3527 : Closed state3527 := by
  apply closeTree state3527 [state3511] cert3527
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3511
  · decide
def state3589 := stateFrom [17, 26, 2, 1, 0] 8624046594 4379313412
def cert3589 : SearchTree := .node []
theorem tree3589 : Closed state3589 := by
  apply closeTree state3589 [] cert3589
  · simp
  · decide
def state3594 := stateFrom [19, 26, 2, 1, 0] 8757838466 4379739396
def cert3594 : SearchTree := .node []
theorem tree3594 : Closed state3594 := by
  apply closeTree state3594 [] cert3594
  · simp
  · decide
def state3598 := stateFrom [20, 26, 2, 1, 0] 8892252738 4380476676
def cert3598 : SearchTree := .node []
theorem tree3598 : Closed state3598 := by
  apply closeTree state3598 [] cert3598
  · simp
  · decide
def state3601 := stateFrom [21, 26, 2, 1, 0] 9160917538 4382024964
def cert3601 : SearchTree := .node []
theorem tree3601 : Closed state3601 := by
  apply closeTree state3601 [] cert3601
  · simp
  · decide
def state3604 := stateFrom [23, 26, 2, 1, 0] 10773078538 4391443716
def cert3604 : SearchTree := .node []
theorem tree3604 : Closed state3604 := by
  apply closeTree state3604 [] cert3604
  · simp
  · decide
def state3606 := stateFrom [27, 26, 2, 1, 0] 8623489538 4513072516
def cert3606 : SearchTree := .node []
theorem tree3606 : Closed state3606 := by
  apply closeTree state3606 [] cert3606
  · simp
  · decide
def state3607 := stateFrom [29, 26, 2, 1, 0] 10905191050 5184161124
def cert3607 : SearchTree := .node []
theorem tree3607 : Closed state3607 := by
  apply closeTree state3607 [] cert3607
  · simp
  · decide
def state3608 := stateFrom [31, 26, 2, 1, 0] 9160360482 7600080156
def cert3608 : SearchTree := .node []
theorem tree3608 : Closed state3608 := by
  apply closeTree state3608 [] cert3608
  · simp
  · decide
def state3609 := stateFrom [32, 26, 2, 1, 0] 9965666898 6526338316
def cert3609 : SearchTree := .node []
theorem tree3609 : Closed state3609 := by
  apply closeTree state3609 [] cert3609
  · simp
  · decide
def state3610 := stateFrom [26, 2, 1, 0] 8623489538 4378854660
def cert3610 : SearchTree := .node [(3, .hole 0), (6, .node []), (8, .node []), (11, .node [(27, .node [(33, .node [])])]), (14, .node []), (15, .node [(27, .node [])]), (17, .hole 1), (19, .hole 2), (20, .hole 3), (21, .hole 4), (23, .hole 5), (27, .hole 6), (29, .hole 7), (31, .hole 8), (32, .hole 9)]
theorem tree3610 : Closed state3610 := by
  apply closeTree state3610 [state3527, state3589, state3594, state3598, state3601, state3604, state3606, state3607, state3608, state3609] cert3610
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3527
    · exact tree3589
    · exact tree3594
    · exact tree3598
    · exact tree3601
    · exact tree3604
    · exact tree3606
    · exact tree3607
    · exact tree3608
    · exact tree3609
  · decide
def state3665 := stateFrom [16, 28, 10, 27, 2, 1, 0] 8657502466 4762164932
def cert3665 : SearchTree := .node [(15, .node [(24, .node [(7, .node [])])]), (24, .node []), (32, .node [])]
theorem tree3665 : Closed state3665 := by
  apply closeTree state3665 [] cert3665
  · simp
  · decide
def state3682 := stateFrom [32, 33, 28, 10, 27, 2, 1, 0] 8657502466 8518639356
def cert3682 : SearchTree := .node []
theorem tree3682 : Closed state3682 := by
  apply closeTree state3682 [] cert3682
  · simp
  · decide
def state3683 := stateFrom [33, 28, 10, 27, 2, 1, 0] 8657502466 7440699116
def cert3683 : SearchTree := .node [(7, .node [(32, .node [(24, .node [])])]), (15, .node [(25, .node [])]), (25, .node [(32, .node [(24, .node [])])]), (32, .hole 0)]
theorem tree3683 : Closed state3683 := by
  apply closeTree state3683 [state3682] cert3683
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3682
  · decide
def state3684 := stateFrom [28, 10, 27, 2, 1, 0] 8657502466 4747953860
def cert3684 : SearchTree := .node [(8, .node [(7, .node []), (24, .node []), (25, .node [])]), (16, .hole 0), (33, .hole 1)]
theorem tree3684 : Closed state3684 := by
  apply closeTree state3684 [state3665, state3683] cert3684
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree3665
    · exact tree3683
  · decide
def state3687 := stateFrom [10, 27, 2, 1, 0] 8657174786 4479518340
def cert3687 : SearchTree := .node [(28, .hole 0)]
theorem tree3687 : Closed state3687 := by
  apply closeTree state3687 [state3684] cert3687
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3684
  · decide
def state3724 := stateFrom [17, 27, 2, 1, 0] 8674379010 4463198852
def cert3724 : SearchTree := .node []
theorem tree3724 : Closed state3724 := by
  apply closeTree state3724 [] cert3724
  · simp
  · decide
def state3730 := stateFrom [19, 27, 2, 1, 0] 8657174786 4463624836
def cert3730 : SearchTree := .node []
theorem tree3730 : Closed state3730 := by
  apply closeTree state3730 [] cert3730
  · simp
  · decide
def state3733 := stateFrom [21, 27, 2, 1, 0] 8926036290 4465910404
def cert3733 : SearchTree := .node []
theorem tree3733 : Closed state3733 := by
  apply closeTree state3733 [] cert3733
  · simp
  · decide
def state3736 := stateFrom [23, 27, 2, 1, 0] 9732890898 4475329156
def cert3736 : SearchTree := .node []
theorem tree3736 : Closed state3736 := by
  apply closeTree state3736 [] cert3736
  · simp
  · decide
def state3757 := stateFrom [28, 27, 2, 1, 0] 8657043714 4731175620
def cert3757 : SearchTree := .node [(32, .node [(4, .node [(12, .node [])]), (8, .node [(12, .node [])])])]
theorem tree3757 : Closed state3757 := by
  apply closeTree state3757 [] cert3757
  · simp
  · decide
def state3758 := stateFrom [30, 27, 2, 1, 0] 11072962890 6073352884
def cert3758 : SearchTree := .node []
theorem tree3758 : Closed state3758 := by
  apply closeTree state3758 [] cert3758
  · simp
  · decide
def state3759 := stateFrom [32, 27, 2, 1, 0] 10267656498 6610223756
def cert3759 : SearchTree := .node []
theorem tree3759 : Closed state3759 := by
  apply closeTree state3759 [] cert3759
  · simp
  · decide
def state3760 := stateFrom [27, 2, 1, 0] 8657043714 4462740100
def cert3760 : SearchTree := .node [(3, .node []), (5, .node []), (6, .node []), (10, .hole 0), (12, .node []), (15, .node [(28, .node [(8, .node []), (21, .node [])])]), (17, .hole 1), (19, .hole 2), (21, .hole 3), (23, .hole 4), (28, .hole 5), (30, .hole 6), (32, .hole 7)]
theorem tree3760 : Closed state3760 := by
  apply closeTree state3760 [state3687, state3724, state3730, state3733, state3736, state3757, state3758, state3759] cert3760
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3687
    · exact tree3724
    · exact tree3730
    · exact tree3733
    · exact tree3736
    · exact tree3757
    · exact tree3758
    · exact tree3759
  · decide
def state3826 := stateFrom [29, 9, 28, 2, 1, 0] 8725774466 5200937828
def cert3826 : SearchTree := .node [(7, .node [(6, .node []), (26, .node [])]), (33, .node [])]
theorem tree3826 : Closed state3826 := by
  apply closeTree state3826 [] cert3826
  · simp
  · decide
def state3828 := stateFrom [9, 28, 2, 1, 0] 8724709506 4664066884
def cert3828 : SearchTree := .node [(21, .node [(7, .node [(26, .node [])]), (12, .node [(5, .node [])]), (15, .node [(30, .node [])])]), (29, .hole 0)]
theorem tree3828 : Closed state3828 := by
  apply closeTree state3828 [state3826] cert3828
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3826
  · decide
def state3859 := stateFrom [16, 28, 2, 1, 0] 8729415810 4631396676
def cert3859 : SearchTree := .node [(29, .node [(20, .node [])])]
theorem tree3859 : Closed state3859 := by
  apply closeTree state3859 [] cert3859
  · simp
  · decide
def state3875 := stateFrom [19, 28, 2, 1, 0] 8757838466 4631396676
def cert3875 : SearchTree := .node [(29, .node [(17, .node [])])]
theorem tree3875 : Closed state3875 := by
  apply closeTree state3875 [] cert3875
  · simp
  · decide
def state3884 := stateFrom [29, 28, 2, 1, 0] 8724152450 5167382884
def cert3884 : SearchTree := .node []
theorem tree3884 : Closed state3884 := by
  apply closeTree state3884 [] cert3884
  · simp
  · decide
def state3885 := stateFrom [32, 28, 2, 1, 0] 9797894290 6777995596
def cert3885 : SearchTree := .node []
theorem tree3885 : Closed state3885 := by
  apply closeTree state3885 [] cert3885
  · simp
  · decide
def state3886 := stateFrom [28, 2, 1, 0] 8724152450 4630511940
def cert3886 : SearchTree := .node [(3, .node []), (5, .node []), (9, .hole 0), (11, .node [(29, .node [(25, .node [])])]), (15, .node []), (16, .hole 1), (19, .hole 2), (21, .node []), (23, .node []), (29, .hole 3), (32, .hole 4)]
theorem tree3886 : Closed state3886 := by
  apply closeTree state3886 [state3828, state3859, state3875, state3884, state3885] cert3886
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree3828
    · exact tree3859
    · exact tree3875
    · exact tree3884
    · exact tree3885
  · decide
def state3942 := stateFrom [8, 29, 2, 1, 0] 8860475458 5033165220
def cert3942 : SearchTree := .node [(23, .node []), (30, .node [(6, .node [(19, .node []), (27, .node [])]), (12, .node [])])]
theorem tree3942 : Closed state3942 := by
  apply closeTree state3942 [] cert3942
  · simp
  · decide
def state3983 := stateFrom [16, 29, 2, 1, 0] 8861540418 4966940836
def cert3983 : SearchTree := .node [(30, .node [(13, .node [(27, .node [])]), (20, .node [])])]
theorem tree3983 : Closed state3983 := by
  apply closeTree state3983 [] cert3983
  · simp
  · decide
def state3996 := stateFrom [19, 29, 2, 1, 0] 8875279426 4966940836
def cert3996 : SearchTree := .node [(30, .node [(17, .node [])])]
theorem tree3996 : Closed state3996 := by
  apply closeTree state3996 [] cert3996
  · simp
  · decide
end E34C.Sorted34
