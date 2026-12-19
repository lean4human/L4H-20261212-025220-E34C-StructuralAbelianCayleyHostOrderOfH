import Sorted28Compact4Bundle

namespace E34C.Sorted28
set_option maxRecDepth 10000
def state4475 := stateFrom [10, 5, 2, 0] 101712140 8651808
def cert4475 : SearchTree := .node [(7, .node []), (13, .node [])]
theorem tree4475 : Closed state4475 := by
  apply closeTree state4475 [] cert4475
  · simp
  · decide
def state4510 := stateFrom [13, 5, 2, 0] 100796428 9478432
def cert4510 : SearchTree := .node []
theorem tree4510 : Closed state4510 := by
  apply closeTree state4510 [] cert4510
  · simp
  · decide
def state4518 := stateFrom [14, 5, 2, 0] 100732940 8929824
def cert4518 : SearchTree := .node []
theorem tree4518 : Closed state4518 := by
  apply closeTree state4518 [] cert4518
  · simp
  · decide
def state4532 := stateFrom [16, 5, 2, 0] 100679692 8591392
def cert4532 : SearchTree := .node [(18, .node []), (19, .node [])]
theorem tree4532 : Closed state4532 := by
  apply closeTree state4532 [] cert4532
  · simp
  · decide
def state4543 := stateFrom [17, 5, 2, 0] 100704268 8591392
def cert4543 : SearchTree := .node [(20, .node [])]
theorem tree4543 : Closed state4543 := by
  apply closeTree state4543 [] cert4543
  · simp
  · decide
def state4552 := stateFrom [18, 5, 2, 0] 100732940 8692768
def cert4552 : SearchTree := .node []
theorem tree4552 : Closed state4552 := by
  apply closeTree state4552 [] cert4552
  · simp
  · decide
def state4575 := stateFrom [19, 5, 2, 0] 100796428 8929824
def cert4575 : SearchTree := .node [(8, .node []), (16, .node []), (22, .node [])]
theorem tree4575 : Closed state4575 := by
  apply closeTree state4575 [] cert4575
  · simp
  · decide
def state4587 := stateFrom [20, 5, 2, 0] 100926476 9478432
def cert4587 : SearchTree := .node []
theorem tree4587 : Closed state4587 := by
  apply closeTree state4587 [] cert4587
  · simp
  · decide
def state4599 := stateFrom [21, 5, 2, 0] 101188108 10555552
def cert4599 : SearchTree := .node []
theorem tree4599 : Closed state4599 := by
  apply closeTree state4599 [] cert4599
  · simp
  · decide
def state4612 := stateFrom [22, 5, 2, 0] 101712140 12716128
def cert4612 : SearchTree := .node []
theorem tree4612 : Closed state4612 := by
  apply closeTree state4612 [] cert4612
  · simp
  · decide
def state4625 := stateFrom [23, 5, 2, 0] 102760588 8651808
def cert4625 : SearchTree := .node []
theorem tree4625 : Closed state4625 := by
  apply closeTree state4625 [] cert4625
  · simp
  · decide
def state4633 := stateFrom [24, 5, 2, 0] 104857676 25690672
def cert4633 : SearchTree := .node []
theorem tree4633 : Closed state4633 := by
  apply closeTree state4633 [] cert4633
  · simp
  · decide
def state4668 := stateFrom [27, 5, 2, 0] 100663308 146800738
def cert4668 : SearchTree := .node [(1, .node []), (7, .node []), (24, .node [])]
theorem tree4668 : Closed state4668 := by
  apply closeTree state4668 [] cert4668
  · simp
  · decide
def state4669 := stateFrom [5, 2, 0] 100663308 8388640
def cert4669 : SearchTree := .node [(6, .node [(8, .node []), (9, .node [])]), (9, .node [(6, .node []), (8, .node [])]), (10, .hole 0), (11, .node []), (12, .node []), (13, .hole 1), (14, .hole 2), (16, .hole 3), (17, .hole 4), (18, .hole 5), (19, .hole 6), (20, .hole 7), (21, .hole 8), (22, .hole 9), (23, .hole 10), (24, .hole 11), (27, .hole 12)]
theorem tree4669 : Closed state4669 := by
  apply closeTree state4669 [state4475, state4510, state4518, state4532, state4543, state4552, state4575, state4587, state4599, state4612, state4625, state4633, state4668] cert4669
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree4475
    · exact tree4510
    · exact tree4518
    · exact tree4532
    · exact tree4543
    · exact tree4552
    · exact tree4575
    · exact tree4587
    · exact tree4599
    · exact tree4612
    · exact tree4625
    · exact tree4633
    · exact tree4668
  · decide
def state4733 := stateFrom [12, 6, 2, 0] 84149268 4264000
def cert4733 : SearchTree := .node [(8, .node []), (14, .node [(16, .node [])]), (16, .node [])]
theorem tree4733 : Closed state4733 := by
  apply closeTree state4733 [] cert4733
  · simp
  · decide
def state4747 := stateFrom [13, 6, 2, 0] 84019220 6332608
def cert4747 : SearchTree := .node [(15, .node [])]
theorem tree4747 : Closed state4747 := by
  apply closeTree state4747 [] cert4747
  · simp
  · decide
def state4756 := stateFrom [14, 6, 2, 0] 83955732 5259584
def cert4756 : SearchTree := .node [(10, .node [])]
theorem tree4756 : Closed state4756 := by
  apply closeTree state4756 [] cert4756
  · simp
  · decide
def state4763 := stateFrom [16, 6, 2, 0] 83902484 4527168
def cert4763 : SearchTree := .node [(20, .node [])]
theorem tree4763 : Closed state4763 := by
  apply closeTree state4763 [] cert4763
  · simp
  · decide
def state4773 := stateFrom [20, 6, 2, 0] 84149268 5259584
def cert4773 : SearchTree := .node [(8, .node []), (16, .node []), (22, .node [])]
theorem tree4773 : Closed state4773 := by
  apply closeTree state4773 [] cert4773
  · simp
  · decide
def state4780 := stateFrom [22, 6, 2, 0] 84934932 4264000
def cert4780 : SearchTree := .node [(14, .node [])]
theorem tree4780 : Closed state4780 := by
  apply closeTree state4780 [] cert4780
  · simp
  · decide
def state4781 := stateFrom [6, 2, 0] 83886100 4194368
def cert4781 : SearchTree := .node [(7, .node [(9, .node []), (11, .node [])]), (9, .node [(5, .node []), (13, .node [])]), (11, .node [(15, .node [])]), (12, .hole 0), (13, .hole 1), (14, .hole 2), (16, .hole 3), (20, .hole 4), (22, .hole 5)]
theorem tree4781 : Closed state4781 := by
  apply closeTree state4781 [state4733, state4747, state4756, state4763, state4773, state4780] cert4781
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree4733
    · exact tree4747
    · exact tree4756
    · exact tree4763
    · exact tree4773
    · exact tree4780
  · decide
def state4857 := stateFrom [14, 7, 2, 0] 75567140 2113664
def cert4857 : SearchTree := .node [(9, .node []), (19, .node [])]
theorem tree4857 : Closed state4857 := by
  apply closeTree state4857 [] cert4857
  · simp
  · decide
def state4874 := stateFrom [16, 7, 2, 0] 75513892 2691712
def cert4874 : SearchTree := .node [(21, .node [])]
theorem tree4874 : Closed state4874 := by
  apply closeTree state4874 [] cert4874
  · simp
  · decide
def state4887 := stateFrom [17, 7, 2, 0] 75538468 2493568
def cert4887 : SearchTree := .node [(12, .node []), (22, .node [])]
theorem tree4887 : Closed state4887 := by
  apply closeTree state4887 [] cert4887
  · simp
  · decide
def state4897 := stateFrom [18, 7, 2, 0] 75567140 2493568
def cert4897 : SearchTree := .node []
theorem tree4897 : Closed state4897 := by
  apply closeTree state4897 [] cert4897
  · simp
  · decide
def state4909 := stateFrom [19, 7, 2, 0] 75630628 2691712
def cert4909 : SearchTree := .node []
theorem tree4909 : Closed state4909 := by
  apply closeTree state4909 [] cert4909
  · simp
  · decide
def state4920 := stateFrom [20, 7, 2, 0] 75760676 3187072
def cert4920 : SearchTree := .node [(17, .node [])]
theorem tree4920 : Closed state4920 := by
  apply closeTree state4920 [] cert4920
  · simp
  · decide
def state4946 := stateFrom [21, 7, 2, 0] 76022308 2113664
def cert4946 : SearchTree := .node [(12, .node []), (16, .node [])]
theorem tree4946 : Closed state4946 := by
  apply closeTree state4946 [] cert4946
  · simp
  · decide
def state4955 := stateFrom [22, 7, 2, 0] 76546340 6332608
def cert4955 : SearchTree := .node []
theorem tree4955 : Closed state4955 := by
  apply closeTree state4955 [] cert4955
  · simp
  · decide
def state4963 := stateFrom [24, 7, 2, 0] 79691876 19007632
def cert4963 : SearchTree := .node []
theorem tree4963 : Closed state4963 := by
  apply closeTree state4963 [] cert4963
  · simp
  · decide
def state4989 := stateFrom [25, 7, 2, 0] 75497508 35914888
def cert4989 : SearchTree := .node [(9, .node []), (12, .node []), (16, .node []), (20, .node []), (27, .node [])]
theorem tree4989 : Closed state4989 := by
  apply closeTree state4989 [] cert4989
  · simp
  · decide
def state5002 := stateFrom [27, 7, 2, 0] 109051948 137363842
def cert5002 : SearchTree := .node []
theorem tree5002 : Closed state5002 := by
  apply closeTree state5002 [] cert5002
  · simp
  · decide
def state5003 := stateFrom [7, 2, 0] 75497508 2097280
def cert5003 : SearchTree := .node [(8, .node []), (10, .node [(12, .node []), (15, .node [])]), (11, .node [(16, .node [])]), (13, .node [(24, .node [])]), (14, .hole 0), (16, .hole 1), (17, .hole 2), (18, .hole 3), (19, .hole 4), (20, .hole 5), (21, .hole 6), (22, .hole 7), (24, .hole 8), (25, .hole 9), (27, .hole 10)]
theorem tree5003 : Closed state5003 := by
  apply closeTree state5003 [state4857, state4874, state4887, state4897, state4909, state4920, state4946, state4955, state4963, state4989, state5002] cert5003
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree4857
    · exact tree4874
    · exact tree4887
    · exact tree4897
    · exact tree4909
    · exact tree4920
    · exact tree4946
    · exact tree4955
    · exact tree4963
    · exact tree4989
    · exact tree5002
  · decide
def state5062 := stateFrom [16, 8, 2, 0] 71319620 1118464
def cert5062 : SearchTree := .node [(10, .node [(12, .node [])]), (12, .node [])]
theorem tree5062 : Closed state5062 := by
  apply closeTree state5062 [] cert5062
  · simp
  · decide
def state5076 := stateFrom [20, 8, 2, 0] 71566404 1118464
def cert5076 : SearchTree := .node [(14, .node [])]
theorem tree5076 : Closed state5076 := by
  apply closeTree state5076 [] cert5076
  · simp
  · decide
def state5085 := stateFrom [24, 8, 2, 0] 71303236 17895696
def cert5085 : SearchTree := .node [(10, .node []), (14, .node [])]
theorem tree5085 : Closed state5085 := by
  apply closeTree state5085 [] cert5085
  · simp
  · decide
def state5086 := stateFrom [8, 2, 0] 71303236 1048832
def cert5086 : SearchTree := .node [(9, .node []), (11, .node []), (12, .node [(14, .node [])]), (13, .node []), (16, .hole 0), (18, .node [(20, .node [])]), (20, .hole 1), (24, .hole 2)]
theorem tree5086 : Closed state5086 := by
  apply closeTree state5086 [state5062, state5076, state5085] cert5086
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree5062
    · exact tree5076
    · exact tree5085
  · decide
def state5167 := stateFrom [18, 9, 2, 0] 69275780 787968
def cert5167 : SearchTree := .node [(11, .node [(25, .node [])]), (25, .node [])]
theorem tree5167 : Closed state5167 := by
  apply closeTree state5167 [] cert5167
  · simp
  · decide
def state5199 := stateFrom [22, 9, 2, 0] 70254980 4760128
def cert5199 : SearchTree := .node []
theorem tree5199 : Closed state5199 := by
  apply closeTree state5199 [] cert5199
  · simp
  · decide
def state5230 := stateFrom [23, 9, 2, 0] 69206148 8929824
def cert5230 : SearchTree := .node [(11, .node []), (16, .node []), (25, .node [])]
theorem tree5230 : Closed state5230 := by
  apply closeTree state5230 [] cert5230
  · simp
  · decide
def state5239 := stateFrom [24, 9, 2, 0] 73400516 17342992
def cert5239 : SearchTree := .node []
theorem tree5239 : Closed state5239 := by
  apply closeTree state5239 [] cert5239
  · simp
  · decide
def state5254 := stateFrom [25, 9, 2, 0] 77594788 34148872
def cert5254 : SearchTree := .node [(11, .node [])]
theorem tree5254 : Closed state5254 := by
  apply closeTree state5254 [] cert5254
  · simp
  · decide
def state5266 := stateFrom [27, 9, 2, 0] 102760588 135005698
def cert5266 : SearchTree := .node []
theorem tree5266 : Closed state5266 := by
  apply closeTree state5266 [] cert5266
  · simp
  · decide
end E34C.Sorted28

namespace E34C.Sorted28
set_option maxRecDepth 10000
def state5267 := stateFrom [9, 2, 0] 69206148 524800
def cert5267 : SearchTree := .node [(10, .node []), (12, .node []), (13, .node []), (14, .node []), (17, .node [(24, .node [])]), (18, .hole 0), (19, .node []), (20, .node []), (22, .hole 1), (23, .hole 2), (24, .hole 3), (25, .hole 4), (27, .hole 5)]
theorem tree5267 : Closed state5267 := by
  apply closeTree state5267 [state5167, state5199, state5230, state5239, state5254, state5266] cert5267
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree5167
    · exact tree5199
    · exact tree5230
    · exact tree5239
    · exact tree5254
    · exact tree5266
  · decide
def state5319 := stateFrom [22, 10, 2, 0] 68157700 4527168
def cert5319 : SearchTree := .node [(14, .node [(18, .node [])]), (18, .node []), (24, .node [])]
theorem tree5319 : Closed state5319 := by
  apply closeTree state5319 [] cert5319
  · simp
  · decide
def state5345 := stateFrom [24, 10, 2, 0] 72352068 17056784
def cert5345 : SearchTree := .node [(16, .node [(18, .node [(6, .node [])])]), (18, .node [])]
theorem tree5345 : Closed state5345 := by
  apply closeTree state5345 [] cert5345
  · simp
  · decide
def state5346 := stateFrom [10, 2, 0] 68157700 263168
def cert5346 : SearchTree := .node [(11, .node []), (13, .node []), (14, .node []), (16, .node [(12, .node []), (18, .node []), (24, .node [])]), (22, .hole 0), (24, .hole 1)]
theorem tree5346 : Closed state5346 := by
  apply closeTree state5346 [state5319, state5345] cert5346
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree5319
    · exact tree5345
  · decide
def state5401 := stateFrom [17, 11, 2, 0] 67674628 4327488
def cert5401 : SearchTree := .node []
theorem tree5401 : Closed state5401 := by
  apply closeTree state5401 [] cert5401
  · simp
  · decide
def state5410 := stateFrom [18, 11, 2, 0] 67703300 2493568
def cert5410 : SearchTree := .node [(20, .node [])]
theorem tree5410 : Closed state5410 := by
  apply closeTree state5410 [] cert5410
  · simp
  · decide
def state5442 := stateFrom [21, 11, 2, 0] 67633668 2493568
def cert5442 : SearchTree := .node [(12, .node []), (13, .node []), (16, .node []), (20, .node []), (23, .node [])]
theorem tree5442 : Closed state5442 := by
  apply closeTree state5442 [] cert5442
  · simp
  · decide
def state5465 := stateFrom [22, 11, 2, 0] 68682500 4327488
def cert5465 : SearchTree := .node [(3, .node []), (13, .node [])]
theorem tree5465 : Closed state5465 := by
  apply closeTree state5465 [] cert5465
  · simp
  · decide
def state5478 := stateFrom [23, 11, 2, 0] 69730948 8591392
def cert5478 : SearchTree := .node [(25, .node [])]
theorem tree5478 : Closed state5478 := by
  apply closeTree state5478 [] cert5478
  · simp
  · decide
def state5489 := stateFrom [24, 11, 2, 0] 71828036 16951312
def cert5489 : SearchTree := .node []
theorem tree5489 : Closed state5489 := by
  apply closeTree state5489 [] cert5489
  · simp
  · decide
def state5516 := stateFrom [25, 11, 2, 0] 76022308 33703944
def cert5516 : SearchTree := .node [(6, .node []), (16, .node [(18, .node [])]), (18, .node [])]
theorem tree5516 : Closed state5516 := by
  apply closeTree state5516 [] cert5516
  · simp
  · decide
def state5527 := stateFrom [27, 11, 2, 0] 101188108 134420482
def cert5527 : SearchTree := .node []
theorem tree5527 : Closed state5527 := by
  apply closeTree state5527 [] cert5527
  · simp
  · decide
def state5528 := stateFrom [11, 2, 0] 67633668 133120
def cert5528 : SearchTree := .node [(12, .node [(3, .node [])]), (14, .node [(23, .node [])]), (16, .node [(18, .node [(25, .node [])]), (25, .node [])]), (17, .hole 0), (18, .hole 1), (21, .hole 2), (22, .hole 3), (23, .hole 4), (24, .hole 5), (25, .hole 6), (27, .hole 7)]
theorem tree5528 : Closed state5528 := by
  apply closeTree state5528 [state5401, state5410, state5442, state5465, state5478, state5489, state5516, state5527] cert5528
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree5401
    · exact tree5410
    · exact tree5442
    · exact tree5465
    · exact tree5478
    · exact tree5489
    · exact tree5516
    · exact tree5527
  · decide
def state5573 := stateFrom [20, 12, 2, 0] 67372036 1118464
def cert5573 : SearchTree := .node [(1, .node []), (3, .node []), (14, .node [(16, .node [])]), (16, .node []), (22, .node [])]
theorem tree5573 : Closed state5573 := by
  apply closeTree state5573 [] cert5573
  · simp
  · decide
def state5581 := stateFrom [12, 2, 0] 67372036 69632
def cert5581 : SearchTree := .node [(13, .node []), (16, .node []), (20, .hole 0), (24, .node [(14, .node [])])]
theorem tree5581 : Closed state5581 := by
  apply closeTree state5581 [state5573] cert5581
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5573
  · decide
def state5636 := stateFrom [19, 13, 2, 0] 67241988 4760128
def cert5636 : SearchTree := .node [(15, .node []), (21, .node []), (24, .node [])]
theorem tree5636 : Closed state5636 := by
  apply closeTree state5636 [] cert5636
  · simp
  · decide
def state5670 := stateFrom [22, 13, 2, 0] 68290820 4760128
def cert5670 : SearchTree := .node [(24, .node [])]
theorem tree5670 : Closed state5670 := by
  apply closeTree state5670 [] cert5670
  · simp
  · decide
def state5693 := stateFrom [25, 13, 2, 0] 75630628 33665032
def cert5693 : SearchTree := .node []
theorem tree5693 : Closed state5693 := by
  apply closeTree state5693 [] cert5693
  · simp
  · decide
def state5712 := stateFrom [27, 13, 2, 0] 100796428 134275074
def cert5712 : SearchTree := .node [(16, .node []), (24, .node [])]
theorem tree5712 : Closed state5712 := by
  apply closeTree state5712 [] cert5712
  · simp
  · decide
def state5713 := stateFrom [13, 2, 0] 67241988 40960
def cert5713 : SearchTree := .node [(14, .node []), (16, .node [(15, .node []), (27, .node [])]), (18, .node []), (19, .hole 0), (20, .node []), (21, .node []), (22, .hole 1), (23, .node []), (25, .hole 2), (27, .hole 3)]
theorem tree5713 : Closed state5713 := by
  apply closeTree state5713 [state5636, state5670, state5693, state5712] cert5713
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree5636
    · exact tree5670
    · exact tree5693
    · exact tree5712
  · decide
def state5763 := stateFrom [16, 2, 0] 67125252 69632
def cert5763 : SearchTree := .node [(20, .node [(6, .node [])]), (22, .node [(18, .node []), (24, .node [])]), (24, .node [(10, .node []), (18, .node [])])]
theorem tree5763 : Closed state5763 := by
  apply closeTree state5763 [] cert5763
  · simp
  · decide
def state5773 := stateFrom [18, 2, 0] 67178500 263168
def cert5773 : SearchTree := .node [(22, .node [(6, .node [])])]
theorem tree5773 : Closed state5773 := by
  apply closeTree state5773 [] cert5773
  · simp
  · decide
def state5781 := stateFrom [20, 2, 0] 67372036 1048832
def cert5781 : SearchTree := .node [(24, .node [(14, .node [])])]
theorem tree5781 : Closed state5781 := by
  apply closeTree state5781 [] cert5781
  · simp
  · decide
def state5784 := stateFrom [2, 0] 67108868 0
def cert5784 : SearchTree := .node [(3, .hole 0), (4, .hole 1), (5, .hole 2), (6, .hole 3), (7, .hole 4), (8, .hole 5), (9, .hole 6), (10, .hole 7), (11, .hole 8), (12, .hole 9), (13, .hole 10), (14, .node [(18, .node [(6, .node []), (20, .node [])]), (20, .node []), (24, .node [])]), (16, .hole 11), (18, .hole 12), (20, .hole 13), (22, .node []), (24, .node [])]
theorem tree5784 : Closed state5784 := by
  apply closeTree state5784 [state4159, state4418, state4669, state4781, state5003, state5086, state5267, state5346, state5528, state5581, state5713, state5763, state5773, state5781] cert5784
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree4159
    · exact tree4418
    · exact tree4669
    · exact tree4781
    · exact tree5003
    · exact tree5086
    · exact tree5267
    · exact tree5346
    · exact tree5528
    · exact tree5581
    · exact tree5713
    · exact tree5763
    · exact tree5773
    · exact tree5781
  · decide
def state5861 := stateFrom [8, 1, 4, 0] 50331672 137363842
def cert5861 : SearchTree := .node [(5, .node []), (11, .node []), (12, .node []), (26, .node [])]
theorem tree5861 : Closed state5861 := by
  apply closeTree state5861 [] cert5861
  · simp
  · decide
def state5897 := stateFrom [11, 1, 4, 0] 52428952 134614018
def cert5897 : SearchTree := .node [(15, .node [])]
theorem tree5897 : Closed state5897 := by
  apply closeTree state5897 [] cert5897
  · simp
  · decide
def state5912 := stateFrom [12, 1, 4, 0] 51380504 134420482
def cert5912 : SearchTree := .node [(9, .node [])]
theorem tree5912 : Closed state5912 := by
  apply closeTree state5912 [] cert5912
  · simp
  · decide
def state5923 := stateFrom [13, 1, 4, 0] 50856472 134328322
def cert5923 : SearchTree := .node []
theorem tree5923 : Closed state5923 := by
  apply closeTree state5923 [] cert5923
  · simp
  · decide
def state5935 := stateFrom [14, 1, 4, 0] 50594840 134275074
def cert5935 : SearchTree := .node [(11, .node [])]
theorem tree5935 : Closed state5935 := by
  apply closeTree state5935 [] cert5935
  · simp
  · decide
end E34C.Sorted28
