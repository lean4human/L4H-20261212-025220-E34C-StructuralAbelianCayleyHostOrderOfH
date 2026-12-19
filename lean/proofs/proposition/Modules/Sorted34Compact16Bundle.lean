import Sorted34Compact14Bundle

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state9052 := stateFrom [12, 6, 1, 0] 9135196194 272633920
def cert9052 : SearchTree := .node [(7, .node [(17, .node [(33, .node [(32, .node [])])])]), (8, .node []), (9, .node []), (13, .node []), (17, .node []), (22, .hole 0), (26, .hole 1)]
theorem tree9052 : Closed state9052 := by
  apply closeTree state9052 [state9045, state9048] cert9052
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree9045
    · exact tree9048
  · decide
def state9091 := stateFrom [13, 6, 1, 0] 9131003938 404758720
def cert9091 : SearchTree := .node [(8, .node []), (11, .node []), (14, .node []), (18, .node [])]
theorem tree9091 : Closed state9091 := by
  apply closeTree state9091 [] cert9091
  · simp
  · decide
def state9117 := stateFrom [14, 6, 1, 0] 9128910882 336609600
def cert9117 : SearchTree := .node [(9, .node []), (10, .node []), (19, .node []), (27, .node []), (31, .node [])]
theorem tree9117 : Closed state9117 := by
  apply closeTree state9117 [] cert9117
  · simp
  · decide
def state9180 := stateFrom [15, 6, 1, 0] 9127870498 302547520
def cert9180 : SearchTree := .node [(7, .node []), (10, .node [(11, .node [(4, .node [])])]), (11, .node []), (16, .node [(26, .node [])]), (26, .node [])]
theorem tree9180 : Closed state9180 := by
  apply closeTree state9180 [] cert9180
  · simp
  · decide
def state9219 := stateFrom [16, 6, 1, 0] 9127362594 285541440
def cert9219 : SearchTree := .node [(7, .node []), (11, .node [(31, .node [(29, .node [(24, .node [])])])]), (17, .node []), (21, .node []), (31, .node [])]
theorem tree9219 : Closed state9219 := by
  apply closeTree state9219 [] cert9219
  · simp
  · decide
def state9304 := stateFrom [23, 18, 6, 1, 0] 9126936610 281352256
def cert9304 : SearchTree := .node []
theorem tree9304 : Closed state9304 := by
  apply closeTree state9304 [] cert9304
  · simp
  · decide
def state9308 := stateFrom [31, 18, 6, 1, 0] 9162596898 3494187096
def cert9308 : SearchTree := .node []
theorem tree9308 : Closed state9308 := by
  apply closeTree state9308 [] cert9308
  · simp
  · decide
def state9310 := stateFrom [18, 6, 1, 0] 9126936610 272961600
def cert9310 : SearchTree := .node [(7, .node []), (8, .node []), (10, .node [(14, .node [])]), (11, .node []), (13, .node []), (14, .node []), (19, .node []), (23, .hole 0), (31, .hole 1)]
theorem tree9310 : Closed state9310 := by
  apply closeTree state9310 [state9304, state9308] cert9310
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree9304
    · exact tree9308
  · decide
def state9348 := stateFrom [19, 6, 1, 0] 9127133218 271097920
def cert9348 : SearchTree := .node [(7, .node [(24, .node [])]), (11, .node []), (14, .node []), (23, .node []), (24, .node [])]
theorem tree9348 : Closed state9348 := by
  apply closeTree state9348 [] cert9348
  · simp
  · decide
def state9411 := stateFrom [22, 20, 6, 1, 0] 13422657574 275804224
def cert9411 : SearchTree := .node []
theorem tree9411 : Closed state9411 := by
  apply closeTree state9411 [] cert9411
  · simp
  · decide
def state9416 := stateFrom [25, 20, 6, 1, 0] 9127362594 319833664
def cert9416 : SearchTree := .node []
theorem tree9416 : Closed state9416 := by
  apply closeTree state9416 [] cert9416
  · simp
  · decide
def state9420 := stateFrom [20, 6, 1, 0] 9127362594 269500480
def cert9420 : SearchTree := .node [(4, .node []), (7, .node []), (11, .node []), (13, .node []), (21, .node [(25, .node [(4, .node [(3, .node [])])])]), (22, .hole 0), (25, .hole 1)]
theorem tree9420 : Closed state9420 := by
  apply closeTree state9420 [state9411, state9416] cert9420
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree9411
    · exact tree9416
  · decide
def state9460 := stateFrom [16, 21, 6, 1, 0] 9144648738 271425600
def cert9460 : SearchTree := .node [(26, .node [(10, .node [(9, .node [])]), (24, .node [(19, .node [])]), (29, .node [(19, .node [])])])]
theorem tree9460 : Closed state9460 := by
  apply closeTree state9460 [] cert9460
  · simp
  · decide
def state9475 := stateFrom [21, 6, 1, 0] 9127870498 271097920
def cert9475 : SearchTree := .node [(7, .node []), (16, .hole 0), (22, .node []), (26, .node []), (31, .node [])]
theorem tree9475 : Closed state9475 := by
  apply closeTree state9475 [state9460] cert9475
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree9460
  · decide
def state9499 := stateFrom [22, 6, 1, 0] 9128910882 272961600
def cert9499 : SearchTree := .node [(17, .node []), (23, .node []), (27, .node []), (31, .node [])]
theorem tree9499 : Closed state9499 := by
  apply closeTree state9499 [] cert9499
  · simp
  · decide
def state9569 := stateFrom [28, 23, 6, 1, 0] 9131003938 411175104
def cert9569 : SearchTree := .node []
theorem tree9569 : Closed state9569 := by
  apply closeTree state9569 [] cert9569
  · simp
  · decide
def state9572 := stateFrom [23, 6, 1, 0] 9131003938 276957248
def cert9572 : SearchTree := .node [(7, .node []), (11, .node [(18, .node [(29, .node [])])]), (18, .node [(28, .node [(12, .node [])])]), (24, .node []), (28, .hole 0)]
theorem tree9572 : Closed state9572 := by
  apply closeTree state9572 [state9569] cert9572
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree9569
  · decide
def state9613 := stateFrom [24, 6, 1, 0] 9135196194 285541440
def cert9613 : SearchTree := .node [(7, .node []), (13, .node []), (17, .node []), (19, .node []), (25, .node [])]
theorem tree9613 : Closed state9613 := by
  apply closeTree state9613 [] cert9613
  · simp
  · decide
def state9634 := stateFrom [25, 6, 1, 0] 9143583778 302547520
def cert9634 : SearchTree := .node [(7, .node []), (26, .node [])]
theorem tree9634 : Closed state9634 := by
  apply closeTree state9634 [] cert9634
  · simp
  · decide
def state9678 := stateFrom [26, 6, 1, 0] 9160360482 336609600
def cert9678 : SearchTree := .node [(7, .node []), (11, .node []), (16, .node []), (21, .node [(31, .node [])]), (27, .node []), (31, .node [])]
theorem tree9678 : Closed state9678 := by
  apply closeTree state9678 [] cert9678
  · simp
  · decide
def state9716 := stateFrom [27, 6, 1, 0] 9193914658 404758720
def cert9716 : SearchTree := .node [(7, .node []), (10, .node []), (11, .node []), (22, .node []), (28, .node []), (32, .node [])]
theorem tree9716 : Closed state9716 := by
  apply closeTree state9716 [] cert9716
  · simp
  · decide
def state9754 := stateFrom [28, 6, 1, 0] 9261023394 272633920
def cert9754 : SearchTree := .node [(11, .node []), (13, .node []), (17, .node []), (21, .node []), (23, .node [])]
theorem tree9754 : Closed state9754 := by
  apply closeTree state9754 [] cert9754
  · simp
  · decide
def state9800 := stateFrom [9, 30, 6, 1, 0] 11276394538 1459619664
def cert9800 : SearchTree := .node []
theorem tree9800 : Closed state9800 := by
  apply closeTree state9800 [] cert9800
  · simp
  · decide
def state9824 := stateFrom [33, 25, 11, 30, 6, 1, 0] 9128427554 8048877532
def cert9824 : SearchTree := .node [(13, .node [])]
theorem tree9824 : Closed state9824 := by
  apply closeTree state9824 [] cert9824
  · simp
  · decide
end E34C.Sorted34

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state9825 := stateFrom [25, 11, 30, 6, 1, 0] 9128427554 1400901200
def cert9825 : SearchTree := .node [(14, .node [(9, .node []), (13, .node []), (28, .node [])]), (19, .node [(4, .node []), (18, .node [])]), (33, .hole 0)]
theorem tree9825 : Closed state9825 := by
  apply closeTree state9825 [state9824] cert9825
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree9824
  · decide
def state9837 := stateFrom [11, 30, 6, 1, 0] 9127362594 1367346256
def cert9837 : SearchTree := .node [(25, .hole 0), (31, .node [])]
theorem tree9837 : Closed state9837 := by
  apply closeTree state9837 [state9825] cert9837
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree9825
  · decide
def state9842 := stateFrom [13, 30, 6, 1, 0] 9261154466 1365259344
def cert9842 : SearchTree := .node []
theorem tree9842 : Closed state9842 := by
  apply closeTree state9842 [] cert9842
  · simp
  · decide
def state9850 := stateFrom [18, 30, 6, 1, 0] 9131003938 1359414352
def cert9850 : SearchTree := .node []
theorem tree9850 : Closed state9850 := by
  apply closeTree state9850 [] cert9850
  · simp
  · decide
def state9854 := stateFrom [21, 30, 6, 1, 0] 9160917538 1362125904
def cert9854 : SearchTree := .node []
theorem tree9854 : Closed state9854 := by
  apply closeTree state9854 [] cert9854
  · simp
  · decide
def state9858 := stateFrom [23, 30, 6, 1, 0] 9261154466 1371544656
def cert9858 : SearchTree := .node []
theorem tree9858 : Closed state9858 := by
  apply closeTree state9858 [] cert9858
  · simp
  · decide
def state9861 := stateFrom [25, 30, 6, 1, 0] 9127362594 1392510544
def cert9861 : SearchTree := .node []
theorem tree9861 : Closed state9861 := by
  apply closeTree state9861 [] cert9861
  · simp
  · decide
def state9863 := stateFrom [27, 30, 6, 1, 0] 11276394538 1560282576
def cert9863 : SearchTree := .node []
theorem tree9863 : Closed state9863 := by
  apply closeTree state9863 [] cert9863
  · simp
  · decide
def state9864 := stateFrom [28, 30, 6, 1, 0] 13425971238 1493173456
def cert9864 : SearchTree := .node []
theorem tree9864 : Closed state9864 := by
  apply closeTree state9864 [] cert9864
  · simp
  · decide
def state9865 := stateFrom [31, 30, 6, 1, 0] 9160360482 3506439256
def cert9865 : SearchTree := .node []
theorem tree9865 : Closed state9865 := by
  apply closeTree state9865 [] cert9865
  · simp
  · decide
def state9866 := stateFrom [30, 6, 1, 0] 9126805538 1358955600
def cert9866 : SearchTree := .node [(4, .node []), (7, .node [(18, .node [(22, .node [(10, .node [])]), (33, .node [(10, .node [])])])]), (8, .node []), (9, .hole 0), (11, .hole 1), (13, .hole 2), (18, .hole 3), (21, .hole 4), (23, .hole 5), (25, .hole 6), (27, .hole 7), (28, .hole 8), (31, .hole 9)]
theorem tree9866 : Closed state9866 := by
  apply closeTree state9866 [state9800, state9837, state9842, state9850, state9854, state9858, state9861, state9863, state9864, state9865] cert9866
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree9800
    · exact tree9837
    · exact tree9842
    · exact tree9850
    · exact tree9854
    · exact tree9858
    · exact tree9861
    · exact tree9863
    · exact tree9864
    · exact tree9865
  · decide
def state9914 := stateFrom [32, 31, 6, 1, 0] 10267656498 6744441420
def cert9914 : SearchTree := .node []
theorem tree9914 : Closed state9914 := by
  apply closeTree state9914 [] cert9914
  · simp
  · decide
def state9915 := stateFrom [31, 6, 1, 0] 10200547378 2449474120
def cert9915 : SearchTree := .node [(7, .node []), (10, .node []), (11, .node [(26, .node [])]), (14, .node []), (21, .node []), (26, .node []), (27, .node []), (32, .hole 0)]
theorem tree9915 : Closed state9915 := by
  apply closeTree state9915 [state9914] cert9915
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree9914
  · decide
def state9954 := stateFrom [32, 6, 1, 0] 11274289194 4630511940
def cert9954 : SearchTree := .node [(7, .node []), (9, .node []), (11, .node []), (19, .node []), (27, .node [])]
theorem tree9954 : Closed state9954 := by
  apply closeTree state9954 [] cert9954
  · simp
  · decide
def state9955 := stateFrom [6, 1, 0] 9126805538 268435520
def cert9955 : SearchTree := .node [(8, .node [(9, .node []), (11, .node []), (13, .node [])]), (9, .hole 0), (10, .hole 1), (12, .hole 2), (13, .hole 3), (14, .hole 4), (15, .hole 5), (16, .hole 6), (17, .node [(7, .node []), (22, .node []), (24, .node [])]), (18, .hole 7), (19, .hole 8), (20, .hole 9), (21, .hole 10), (22, .hole 11), (23, .hole 12), (24, .hole 13), (25, .hole 14), (26, .hole 15), (27, .hole 16), (28, .hole 17), (30, .hole 18), (31, .hole 19), (32, .hole 20)]
theorem tree9955 : Closed state9955 := by
  apply closeTree state9955 [state8922, state8974, state9052, state9091, state9117, state9180, state9219, state9310, state9348, state9420, state9475, state9499, state9572, state9613, state9634, state9678, state9716, state9754, state9866, state9915, state9954] cert9955
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree8922
    · exact tree8974
    · exact tree9052
    · exact tree9091
    · exact tree9117
    · exact tree9180
    · exact tree9219
    · exact tree9310
    · exact tree9348
    · exact tree9420
    · exact tree9475
    · exact tree9499
    · exact tree9572
    · exact tree9613
    · exact tree9634
    · exact tree9678
    · exact tree9716
    · exact tree9754
    · exact tree9866
    · exact tree9915
    · exact tree9954
  · decide
def state10016 := stateFrom [10, 7, 1, 0] 8891925058 2298479752
def cert10016 : SearchTree := .node [(8, .node []), (16, .node []), (19, .node []), (32, .node [])]
theorem tree10016 : Closed state10016 := by
  apply closeTree state10016 [] cert10016
  · simp
  · decide
def state10080 := stateFrom [12, 11, 7, 1, 0] 9412019298 1220548752
def cert10080 : SearchTree := .node [(17, .node [(24, .node [(19, .node [])]), (28, .node [(4, .node [])]), (33, .node [(4, .node []), (32, .node [])])])]
theorem tree10080 : Closed state10080 := by
  apply closeTree state10080 [] cert10080
  · simp
  · decide
def state10098 := stateFrom [11, 7, 1, 0] 8875148354 1216350352
def cert10098 : SearchTree := .node [(5, .node [(8, .node [])]), (8, .node []), (9, .node []), (12, .hole 0), (13, .node []), (17, .node []), (31, .node [])]
theorem tree10098 : Closed state10098 := by
  apply closeTree state10098 [state10080] cert10098
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree10080
  · decide
def state10149 := stateFrom [12, 7, 1, 0] 8866760770 675287200
def cert10149 : SearchTree := .node [(8, .node []), (9, .node []), (13, .node [(30, .node [])]), (18, .node []), (30, .node [])]
theorem tree10149 : Closed state10149 := by
  apply closeTree state10149 [] cert10149
  · simp
  · decide
def state10211 := stateFrom [14, 7, 1, 0] 8860475458 135282816
def cert10211 : SearchTree := .node [(8, .node [(20, .node [(12, .node [(24, .node [])])])]), (15, .node []), (20, .node []), (26, .node [])]
theorem tree10211 : Closed state10211 := by
  apply closeTree state10211 [] cert10211
  · simp
  · decide
def state10243 := stateFrom [15, 7, 1, 0] 8859435074 201884032
def cert10243 : SearchTree := .node [(9, .node []), (13, .node []), (16, .node []), (27, .node [])]
theorem tree10243 : Closed state10243 := by
  apply closeTree state10243 [] cert10243
  · simp
  · decide
def state10283 := stateFrom [16, 7, 1, 0] 8858927170 168100480
def cert10283 : SearchTree := .node [(10, .node []), (11, .node []), (13, .node []), (17, .node []), (22, .node []), (26, .node [])]
theorem tree10283 : Closed state10283 := by
  apply closeTree state10283 [] cert10283
  · simp
  · decide
def state10314 := stateFrom [17, 7, 1, 0] 8858697794 151127168
def cert10314 : SearchTree := .node [(8, .node []), (12, .node []), (13, .node []), (23, .node []), (25, .node [])]
theorem tree10314 : Closed state10314 := by
  apply closeTree state10314 [] cert10314
  · simp
  · decide
def state10356 := stateFrom [28, 13, 12, 18, 7, 1, 0] 9395372130 166575232
def cert10356 : SearchTree := .node [(22, .node []), (27, .node [])]
theorem tree10356 : Closed state10356 := by
  apply closeTree state10356 [] cert10356
  · simp
  · decide
def state10372 := stateFrom [33, 13, 12, 18, 7, 1, 0] 9395372130 4512938372
def cert10372 : SearchTree := .node [(4, .node []), (16, .node [(27, .node [(22, .node [])])]), (27, .node []), (32, .node [])]
theorem tree10372 : Closed state10372 := by
  apply closeTree state10372 [] cert10372
  · simp
  · decide
def state10373 := stateFrom [13, 12, 18, 7, 1, 0] 9395372130 149239936
def cert10373 : SearchTree := .node [(5, .node [(4, .node [(22, .node [])]), (10, .node [(22, .node [(16, .node [])])]), (22, .node [])]), (28, .hole 0), (33, .hole 1)]
theorem tree10373 : Closed state10373 := by
  apply closeTree state10373 [state10356, state10372] cert10373
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree10356
    · exact tree10372
  · decide
def state10381 := stateFrom [12, 18, 7, 1, 0] 9395372130 147134592
def cert10381 : SearchTree := .node [(13, .hole 0)]
theorem tree10381 : Closed state10381 := by
  apply closeTree state10381 [state10373] cert10381
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree10373
  · decide
end E34C.Sorted34
