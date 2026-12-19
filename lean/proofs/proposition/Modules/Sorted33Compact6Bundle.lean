import Sorted33Compact4Bundle

namespace E34C.Sorted33
set_option maxRecDepth 10000
def state3432 := stateFrom [15, 31, 20, 19, 18, 3, 1, 0] 6442647558 1887238200
def cert3432 : SearchTree := .node [(29, .node [(13, .node [])]), (30, .node [(13, .node [])])]
theorem tree3432 : Closed state3432 := by
  apply closeTree state3432 [] cert3432
  · simp
  · decide
def state3438 := stateFrom [31, 20, 19, 18, 3, 1, 0] 6442647558 1350367272
def cert3438 : SearchTree := .node [(14, .node [(29, .node [(12, .node [(13, .node [])]), (13, .node [])])]), (15, .hole 0), (27, .node []), (29, .node []), (30, .node [])]
theorem tree3438 : Closed state3438 := by
  apply closeTree state3438 [state3432] cert3438
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3432
  · decide
def state3439 := stateFrom [20, 19, 18, 3, 1, 0] 6442647558 1075634184
def cert3439 : SearchTree := .node [(8, .node [(7, .node []), (24, .node [])]), (25, .node [(24, .node [])]), (31, .hole 0)]
theorem tree3439 : Closed state3439 := by
  apply closeTree state3439 [state3438] cert3439
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3438
  · decide
def state3455 := stateFrom [19, 18, 3, 1, 0] 6442647558 1074577416
def cert3455 : SearchTree := .node [(20, .hole 0), (27, .node [(8, .node [])])]
theorem tree3455 : Closed state3455 := by
  apply closeTree state3455 [state3439] cert3455
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3439
  · decide
def state3469 := stateFrom [27, 18, 3, 1, 0] 6459425286 1275363528
def cert3469 : SearchTree := .node []
theorem tree3469 : Closed state3469 := by
  apply closeTree state3469 [] cert3469
  · simp
  · decide
def state3473 := stateFrom [18, 3, 1, 0] 6442647558 1074036744
def cert3473 : SearchTree := .node [(4, .node [(5, .node [])]), (5, .node []), (10, .node [(11, .node [])]), (11, .node []), (19, .hole 0), (20, .node []), (22, .node []), (27, .hole 1)]
theorem tree3473 : Closed state3473 := by
  apply closeTree state3473 [state3455, state3469] cert3473
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree3455
    · exact tree3469
  · decide
def state3505 := stateFrom [19, 3, 1, 0] 6442745862 1074479112
def cert3505 : SearchTree := .node [(4, .node []), (21, .node [])]
theorem tree3505 : Closed state3505 := by
  apply closeTree state3505 [] cert3505
  · simp
  · decide
def state3556 := stateFrom [20, 3, 1, 0] 6442991622 1074995208
def cert3556 : SearchTree := .node [(5, .node []), (21, .node [(22, .node [(14, .node [(13, .node [])]), (31, .node [(30, .node [])])])]), (22, .node [])]
theorem tree3556 : Closed state3556 := by
  apply closeTree state3556 [] cert3556
  · simp
  · decide
def state3611 := stateFrom [17, 21, 3, 1, 0] 6980919318 1076334600
def cert3611 : SearchTree := .node []
theorem tree3611 : Closed state3611 := by
  apply closeTree state3611 [] cert3611
  · simp
  · decide
def state3617 := stateFrom [19, 21, 3, 1, 0] 6443704326 1076678664
def cert3617 : SearchTree := .node []
theorem tree3617 : Closed state3617 := by
  apply closeTree state3617 [] cert3617
  · simp
  · decide
def state3627 := stateFrom [22, 21, 3, 1, 0] 6444048390 1080334344
def cert3627 : SearchTree := .node [(23, .node [])]
theorem tree3627 : Closed state3627 := by
  apply closeTree state3627 [] cert3627
  · simp
  · decide
def state3630 := stateFrom [23, 21, 3, 1, 0] 6443507718 1088723976
def cert3630 : SearchTree := .node []
theorem tree3630 : Closed state3630 := by
  apply closeTree state3630 [] cert3630
  · simp
  · decide
def state3636 := stateFrom [21, 3, 1, 0] 6443507718 1076137992
def cert3636 : SearchTree := .node [(4, .node [(5, .node [(31, .node [(15, .node [])])])]), (5, .node [(22, .node [])]), (12, .node []), (16, .node []), (17, .hole 0), (19, .hole 1), (22, .hole 2), (23, .hole 3)]
theorem tree3636 : Closed state3636 := by
  apply closeTree state3636 [state3611, state3617, state3627, state3630] cert3636
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree3611
    · exact tree3617
    · exact tree3627
    · exact tree3630
  · decide
def state3695 := stateFrom [23, 22, 3, 1, 0] 6445608966 1086868488
def cert3695 : SearchTree := .node [(24, .node [])]
theorem tree3695 : Closed state3695 := by
  apply closeTree state3695 [] cert3695
  · simp
  · decide
def state3697 := stateFrom [24, 22, 3, 1, 0] 6444552198 1103646216
def cert3697 : SearchTree := .node []
theorem tree3697 : Closed state3697 := by
  apply closeTree state3697 [] cert3697
  · simp
  · decide
def state3701 := stateFrom [29, 22, 3, 1, 0] 6511661190 1883785272
def cert3701 : SearchTree := .node []
theorem tree3701 : Closed state3701 := by
  apply closeTree state3701 [] cert3701
  · simp
  · decide
def state3703 := stateFrom [22, 3, 1, 0] 6444552198 1078478856
def cert3703 : SearchTree := .node [(4, .node [(5, .node []), (20, .node [])]), (5, .node [(20, .node [])]), (10, .node []), (15, .node []), (20, .node []), (23, .hole 0), (24, .hole 1), (29, .hole 2)]
theorem tree3703 : Closed state3703 := by
  apply closeTree state3703 [state3695, state3697, state3701] cert3703
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree3695
    · exact tree3697
    · exact tree3701
  · decide
def state3756 := stateFrom [24, 23, 3, 1, 0] 6448748550 1099965960
def cert3756 : SearchTree := .node [(25, .node [(31, .node [(9, .node []), (10, .node [(20, .node [])]), (20, .node [])])])]
theorem tree3756 : Closed state3756 := by
  apply closeTree state3756 [] cert3756
  · simp
  · decide
def state3762 := stateFrom [23, 3, 1, 0] 6446647302 1083188232
def cert3762 : SearchTree := .node [(4, .node []), (5, .node []), (14, .node []), (21, .node []), (24, .hole 0), (25, .node [])]
theorem tree3762 : Closed state3762 := by
  apply closeTree state3762 [state3756] cert3762
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3756
  · decide
def state3810 := stateFrom [31, 14, 13, 24, 3, 1, 0] 6455036934 1430254248
def cert3810 : SearchTree := .node [(9, .node [(21, .node [])]), (20, .node []), (21, .node []), (30, .node [])]
theorem tree3810 : Closed state3810 := by
  apply closeTree state3810 [] cert3810
  · simp
  · decide
def state3811 := stateFrom [14, 13, 24, 3, 1, 0] 6455036934 1094218248
def cert3811 : SearchTree := .node [(10, .node [(9, .node [(21, .node [])]), (20, .node []), (21, .node [])]), (31, .hole 0)]
theorem tree3811 : Closed state3811 := by
  apply closeTree state3811 [state3810] cert3811
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3810
  · decide
def state3817 := stateFrom [13, 24, 3, 1, 0] 6455036934 1093677576
def cert3817 : SearchTree := .node [(14, .hole 0)]
theorem tree3817 : Closed state3817 := by
  apply closeTree state3817 [state3811] cert3817
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3811
  · decide
def state3840 := stateFrom [14, 24, 3, 1, 0] 6455036934 1094218248
def cert3840 : SearchTree := .node [(25, .node [(10, .node [(9, .node [(21, .node [])]), (20, .node []), (21, .node [])]), (31, .node [(21, .node [])])])]
theorem tree3840 : Closed state3840 := by
  apply closeTree state3840 [] cert3840
  · simp
  · decide
def state3864 := stateFrom [25, 24, 3, 1, 0] 6455036934 1126175496
def cert3864 : SearchTree := .node [(26, .node [(10, .node [(9, .node [(21, .node [])]), (21, .node [])])])]
theorem tree3864 : Closed state3864 := by
  apply closeTree state3864 [] cert3864
  · simp
  · decide
def state3868 := stateFrom [24, 3, 1, 0] 6450840582 1092620808
def cert3868 : SearchTree := .node [(4, .node []), (5, .node []), (13, .hole 0), (14, .hole 1), (22, .node []), (25, .hole 2), (26, .node [])]
theorem tree3868 : Closed state3868 := by
  apply closeTree state3868 [state3817, state3840, state3864] cert3868
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree3817
    · exact tree3840
    · exact tree3864
  · decide
def state3919 := stateFrom [26, 25, 3, 1, 0] 6467618310 1178601864
def cert3919 : SearchTree := .node [(27, .node [(9, .node [(8, .node []), (19, .node [])])])]
theorem tree3919 : Closed state3919 := by
  apply closeTree state3919 [] cert3919
  · simp
  · decide
end E34C.Sorted33

namespace E34C.Sorted33
set_option maxRecDepth 10000
def state3922 := stateFrom [25, 3, 1, 0] 6459228678 1111492872
def cert3922 : SearchTree := .node [(4, .node []), (5, .node []), (12, .node []), (15, .node []), (23, .node []), (26, .hole 0), (27, .node [])]
theorem tree3922 : Closed state3922 := by
  apply closeTree state3922 [state3919] cert3922
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3919
  · decide
def state3960 := stateFrom [28, 26, 3, 1, 0] 6476005638 1551893736
def cert3960 : SearchTree := .node []
theorem tree3960 : Closed state3960 := by
  apply closeTree state3960 [] cert3960
  · simp
  · decide
def state3961 := stateFrom [26, 3, 1, 0] 6476005638 1149240456
def cert3961 : SearchTree := .node [(4, .node []), (11, .node []), (24, .node []), (27, .node [(28, .node [(8, .node [(7, .node []), (16, .node [])])])]), (28, .hole 0)]
theorem tree3961 : Closed state3961 := by
  apply closeTree state3961 [state3960] cert3961
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3960
  · decide
def state4026 := stateFrom [28, 27, 3, 1, 0] 6543114630 1493172840
def cert4026 : SearchTree := .node [(29, .node [(7, .node [(6, .node [])])])]
theorem tree4026 : Closed state4026 := by
  apply closeTree state4026 [] cert4026
  · simp
  · decide
def state4027 := stateFrom [29, 27, 3, 1, 0] 6509559942 2030043768
def cert4027 : SearchTree := .node []
theorem tree4027 : Closed state4027 := by
  apply closeTree state4027 [] cert4027
  · simp
  · decide
def state4028 := stateFrom [27, 3, 1, 0] 6509559942 1224737352
def cert4028 : SearchTree := .node [(4, .node []), (5, .node []), (10, .node [(11, .node [])]), (11, .node []), (19, .node []), (20, .node []), (25, .node []), (28, .hole 0), (29, .hole 1)]
theorem tree4028 : Closed state4028 := by
  apply closeTree state4028 [state4026, state4027] cert4028
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree4026
    · exact tree4027
  · decide
def state4075 := stateFrom [28, 3, 1, 0] 6576668742 1375732008
def cert4075 : SearchTree := .node [(4, .node []), (5, .node []), (29, .node [(30, .node [(6, .node [(12, .node [])])])]), (30, .node [])]
theorem tree4075 : Closed state4075 := by
  apply closeTree state4075 [] cert4075
  · simp
  · decide
def state4111 := stateFrom [29, 3, 1, 0] 6710886438 1677721752
def cert4111 : SearchTree := .node [(4, .node []), (8, .node []), (27, .node []), (30, .node [])]
theorem tree4111 : Closed state4111 := by
  apply closeTree state4111 [] cert4111
  · simp
  · decide
def state4145 := stateFrom [30, 3, 1, 0] 6979321878 1207959624
def cert4145 : SearchTree := .node [(7, .node []), (8, .node []), (26, .node []), (28, .node [])]
theorem tree4145 : Closed state4145 := by
  apply closeTree state4145 [] cert4145
  · simp
  · decide
def state4146 := stateFrom [3, 1, 0] 6442450950 1073741832
def cert4146 : SearchTree := .node [(6, .hole 0), (7, .node [(5, .node []), (8, .node [(9, .node [(27, .node [(26, .node [])])])]), (9, .node []), (30, .node [])]), (8, .hole 1), (9, .hole 2), (10, .hole 3), (11, .hole 4), (12, .hole 5), (13, .hole 6), (14, .hole 7), (15, .hole 8), (16, .hole 9), (18, .hole 10), (19, .hole 11), (20, .hole 12), (21, .hole 13), (22, .hole 14), (23, .hole 15), (24, .hole 16), (25, .hole 17), (26, .hole 18), (27, .hole 19), (28, .hole 20), (29, .hole 21), (30, .hole 22)]
theorem tree4146 : Closed state4146 := by
  apply closeTree state4146 [state2729, state2826, state2890, state2953, state3007, state3077, state3202, state3257, state3302, state3346, state3473, state3505, state3556, state3636, state3703, state3762, state3868, state3922, state3961, state4028, state4075, state4111, state4145] cert4146
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2729
    · exact tree2826
    · exact tree2890
    · exact tree2953
    · exact tree3007
    · exact tree3077
    · exact tree3202
    · exact tree3257
    · exact tree3302
    · exact tree3346
    · exact tree3473
    · exact tree3505
    · exact tree3556
    · exact tree3636
    · exact tree3703
    · exact tree3762
    · exact tree3868
    · exact tree3922
    · exact tree3961
    · exact tree4028
    · exact tree4075
    · exact tree4111
    · exact tree4145
  · decide
def state4230 := stateFrom [6, 8, 4, 1, 0] 7583301774 973078896
def cert4230 : SearchTree := .node []
theorem tree4230 : Closed state4230 := by
  apply closeTree state4230 [] cert4230
  · simp
  · decide
def state4244 := stateFrom [9, 8, 4, 1, 0] 5704253610 587203344
def cert4244 : SearchTree := .node [(11, .node [])]
theorem tree4244 : Closed state4244 := by
  apply closeTree state4244 [] cert4244
  · simp
  · decide
def state4250 := stateFrom [10, 8, 4, 1, 0] 7717519566 595592976
def cert4250 : SearchTree := .node []
theorem tree4250 : Closed state4250 := by
  apply closeTree state4250 [] cert4250
  · simp
  · decide
def state4258 := stateFrom [11, 8, 4, 1, 0] 5435818122 583011600
def cert4258 : SearchTree := .node []
theorem tree4258 : Closed state4258 := by
  apply closeTree state4258 [] cert4258
  · simp
  · decide
def state4265 := stateFrom [15, 8, 4, 1, 0] 5440014474 571261200
def cert4265 : SearchTree := .node []
theorem tree4265 : Closed state4265 := by
  apply closeTree state4265 [] cert4265
  · simp
  · decide
def state4272 := stateFrom [23, 8, 4, 1, 0] 5436653706 583011600
def cert4272 : SearchTree := .node []
theorem tree4272 : Closed state4272 := by
  apply closeTree state4272 [] cert4272
  · simp
  · decide
def state4276 := stateFrom [8, 4, 1, 0] 5435818122 570425616
def cert4276 : SearchTree := .node [(5, .node [(6, .node [(26, .node [(25, .node [(29, .node [])]), (28, .node []), (29, .node [])])]), (11, .node [])]), (6, .hole 0), (9, .hole 1), (10, .hole 2), (11, .hole 3), (15, .hole 4), (23, .hole 5)]
theorem tree4276 : Closed state4276 := by
  apply closeTree state4276 [state4230, state4244, state4250, state4258, state4265, state4272] cert4276
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree4230
    · exact tree4244
    · exact tree4250
    · exact tree4258
    · exact tree4265
    · exact tree4272
  · decide
def state4299 := stateFrom [7, 6, 9, 4, 1, 0] 7549747470 1023410928
def cert4299 : SearchTree := .node [(25, .node [(23, .node []), (24, .node []), (27, .node []), (28, .node [])]), (30, .node [(27, .node []), (28, .node [])])]
theorem tree4299 : Closed state4299 := by
  apply closeTree state4299 [] cert4299
  · simp
  · decide
def state4307 := stateFrom [6, 9, 4, 1, 0] 7549747470 956301936
def cert4307 : SearchTree := .node [(7, .hole 0)]
theorem tree4307 : Closed state4307 := by
  apply closeTree state4307 [state4299] cert4307
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4299
  · decide
def state4330 := stateFrom [9, 4, 1, 0] 5402263818 822084144
def cert4330 : SearchTree := .node [(6, .hole 0), (7, .node []), (12, .node [])]
theorem tree4330 : Closed state4330 := by
  apply closeTree state4330 [state4307] cert4330
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4307
  · decide
def state4384 := stateFrom [11, 4, 1, 0] 5377098762 608176272
def cert4384 : SearchTree := .node [(5, .node []), (14, .node []), (21, .node []), (27, .node [])]
theorem tree4384 : Closed state4384 := by
  apply closeTree state4384 [] cert4384
  · simp
  · decide
def state4418 := stateFrom [12, 4, 1, 0] 5372905482 572526864
def cert4418 : SearchTree := .node [(5, .node []), (7, .node []), (13, .node []), (15, .node []), (26, .node [])]
theorem tree4418 : Closed state4418 := by
  apply closeTree state4418 [] cert4418
  · simp
  · decide
def state4451 := stateFrom [13, 4, 1, 0] 5370810378 554705424
def cert4451 : SearchTree := .node [(5, .node []), (10, .node []), (14, .node []), (16, .node []), (25, .node [])]
theorem tree4451 : Closed state4451 := by
  apply closeTree state4451 [] cert4451
  · simp
  · decide
def state4471 := stateFrom [14, 4, 1, 0] 5369765898 545801232
def cert4471 : SearchTree := .node [(11, .node []), (17, .node [])]
theorem tree4471 : Closed state4471 := by
  apply closeTree state4471 [] cert4471
  · simp
  · decide
def state4499 := stateFrom [15, 4, 1, 0] 5369249802 541362192
def cert4499 : SearchTree := .node [(12, .node []), (18, .node []), (23, .node [])]
theorem tree4499 : Closed state4499 := by
  apply closeTree state4499 [] cert4499
  · simp
  · decide
def state4542 := stateFrom [16, 4, 1, 0] 5369004042 539168784
def cert4542 : SearchTree := .node [(5, .node []), (7, .node []), (10, .node []), (13, .node []), (17, .node []), (22, .node [])]
theorem tree4542 : Closed state4542 := by
  apply closeTree state4542 [] cert4542
  · simp
  · decide
def state4593 := stateFrom [18, 4, 1, 0] 5368905738 537706512
def cert4593 : SearchTree := .node [(5, .node []), (15, .node []), (20, .node [(21, .node [(30, .node [(14, .node []), (29, .node [])])])]), (21, .node [])]
theorem tree4593 : Closed state4593 := by
  apply closeTree state4593 [] cert4593
  · simp
  · decide
end E34C.Sorted33
