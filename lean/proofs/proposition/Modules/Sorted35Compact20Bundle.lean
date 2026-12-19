import Sorted35Compact18Bundle

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state11090 := stateFrom [19, 6, 1, 0] 18254004258 541663296
def cert11090 : SearchTree := .node [(4, .node []), (7, .node []), (11, .node []), (14, .node []), (15, .node []), (20, .node []), (23, .hole 0), (24, .node []), (29, .node [])]
theorem tree11090 : Closed state11090 := by
  apply closeTree state11090 [state11082] cert11090
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree11082
  · decide
def state11139 := stateFrom [20, 6, 1, 0] 18254200866 540065856
def cert11139 : SearchTree := .node [(4, .node [(22, .node [(16, .node [(32, .node [])])])]), (11, .node []), (15, .node []), (22, .node []), (25, .node [])]
theorem tree11139 : Closed state11139 := by
  apply closeTree state11139 [] cert11139
  · simp
  · decide
def state11175 := stateFrom [30, 27, 7, 22, 6, 1, 0] 18256805922 5331565512
def cert11175 : SearchTree := .node [(9, .node [(25, .node [])]), (10, .node [(29, .node [])]), (25, .node []), (29, .node [])]
theorem tree11175 : Closed state11175 := by
  apply closeTree state11175 [] cert11175
  · simp
  · decide
def state11186 := stateFrom [27, 7, 22, 6, 1, 0] 18256805922 1011426240
def cert11186 : SearchTree := .node [(10, .node []), (14, .node [(29, .node [])]), (25, .node []), (30, .hole 0), (34, .node [(19, .node []), (33, .node [])])]
theorem tree11186 : Closed state11186 := by
  apply closeTree state11186 [state11175] cert11186
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree11175
  · decide
def state11189 := stateFrom [7, 22, 6, 1, 0] 18256805922 810098880
def cert11189 : SearchTree := .node [(27, .hole 0)]
theorem tree11189 : Closed state11189 := by
  apply closeTree state11189 [state11186] cert11189
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree11186
  · decide
def state11224 := stateFrom [22, 6, 1, 0] 18255724578 541663296
def cert11224 : SearchTree := .node [(4, .node []), (7, .hole 0), (8, .node []), (17, .node []), (20, .node []), (23, .node []), (26, .node []), (27, .node [])]
theorem tree11224 : Closed state11224 := by
  apply closeTree state11224 [state11189] cert11224
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree11189
  · decide
def state11248 := stateFrom [23, 6, 1, 0] 18257813538 545656896
def cert11248 : SearchTree := .node [(10, .node []), (19, .node []), (27, .node []), (28, .node []), (32, .node [])]
theorem tree11248 : Closed state11248 := by
  apply closeTree state11248 [] cert11248
  · simp
  · decide
def state11288 := stateFrom [24, 6, 1, 0] 18262003746 554043456
def cert11288 : SearchTree := .node [(11, .node []), (19, .node []), (25, .node []), (29, .node [])]
theorem tree11288 : Closed state11288 := by
  apply closeTree state11288 [] cert11288
  · simp
  · decide
def state11340 := stateFrom [33, 25, 6, 1, 0] 18404608290 13455918156
def cert11340 : SearchTree := .node []
theorem tree11340 : Closed state11340 := by
  apply closeTree state11340 [] cert11340
  · simp
  · decide
def state11341 := stateFrom [25, 6, 1, 0] 18270390306 571016256
def cert11341 : SearchTree := .node [(7, .node []), (10, .node []), (14, .node []), (17, .node []), (18, .node []), (20, .node []), (26, .node []), (29, .node []), (33, .hole 0)]
theorem tree11341 : Closed state11341 := by
  apply closeTree state11341 [state11340] cert11341
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree11340
  · decide
def state11386 := stateFrom [26, 6, 1, 0] 18287166498 605061696
def cert11386 : SearchTree := .node [(7, .node []), (16, .node [(27, .node [(10, .node [])])]), (22, .node []), (27, .node [])]
theorem tree11386 : Closed state11386 := by
  apply closeTree state11386 [] cert11386
  · simp
  · decide
def state11439 := stateFrom [32, 27, 6, 1, 0] 18320720418 7115653464
def cert11439 : SearchTree := .node []
theorem tree11439 : Closed state11439 := by
  apply closeTree state11439 [] cert11439
  · simp
  · decide
def state11440 := stateFrom [27, 6, 1, 0] 18320720418 673202496
def cert11440 : SearchTree := .node [(7, .node []), (11, .node []), (16, .node [(17, .node [])]), (17, .node []), (18, .node []), (23, .node []), (28, .node []), (32, .hole 0)]
theorem tree11440 : Closed state11440 := by
  apply closeTree state11440 [state11439] cert11440
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree11439
  · decide
def state11486 := stateFrom [28, 6, 1, 0] 18387829026 809509056
def cert11486 : SearchTree := .node [(7, .node []), (10, .node []), (11, .node []), (17, .node []), (20, .node []), (23, .node []), (29, .node []), (33, .node [])]
theorem tree11486 : Closed state11486 := by
  apply closeTree state11486 [] cert11486
  · simp
  · decide
def state11525 := stateFrom [29, 6, 1, 0] 18522046626 545263680
def cert11525 : SearchTree := .node [(11, .node []), (13, .node []), (14, .node []), (22, .node []), (24, .node []), (27, .node []), (33, .node [])]
theorem tree11525 : Closed state11525 := by
  apply closeTree state11525 [] cert11525
  · simp
  · decide
def state11637 := stateFrom [14, 34, 26, 11, 31, 6, 1, 0] 18254692386 16104456156
def cert11637 : SearchTree := .node [(33, .node [(13, .node [])])]
theorem tree11637 : Closed state11637 := by
  apply closeTree state11637 [] cert11637
  · simp
  · decide
def state11643 := stateFrom [19, 34, 26, 11, 31, 6, 1, 0] 18254692386 16102932444
def cert11643 : SearchTree := .node [(29, .node [(24, .node [])]), (33, .node [])]
theorem tree11643 : Closed state11643 := by
  apply closeTree state11643 [] cert11643
  · simp
  · decide
def state11647 := stateFrom [29, 34, 26, 11, 31, 6, 1, 0] 18254692386 16098140124
def cert11647 : SearchTree := .node [(33, .node [])]
theorem tree11647 : Closed state11647 := by
  apply closeTree state11647 [] cert11647
  · simp
  · decide
def state11648 := stateFrom [33, 34, 26, 11, 31, 6, 1, 0] 18254692386 16101949404
def cert11648 : SearchTree := .node []
theorem tree11648 : Closed state11648 := by
  apply closeTree state11648 [] cert11648
  · simp
  · decide
def state11649 := stateFrom [34, 26, 11, 31, 6, 1, 0] 18254692386 16097746908
def cert11649 : SearchTree := .node [(4, .node [(14, .node [(9, .node [])]), (29, .node [(9, .node [(24, .node [])]), (24, .node [])]), (33, .node [])]), (14, .hole 0), (19, .hole 1), (29, .hole 2), (33, .hole 3)]
theorem tree11649 : Closed state11649 := by
  apply closeTree state11649 [state11637, state11643, state11647, state11648] cert11649
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree11637
    · exact tree11643
    · exact tree11647
    · exact tree11648
  · decide
def state11650 := stateFrom [26, 11, 31, 6, 1, 0] 18254692386 2801798736
def cert11650 : SearchTree := .node [(14, .node [(29, .node [])]), (15, .node [(14, .node [])]), (19, .node [(4, .node [])]), (20, .node [(19, .node [])]), (34, .hole 0)]
theorem tree11650 : Closed state11650 := by
  apply closeTree state11650 [state11649] cert11650
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree11649
  · decide
def state11661 := stateFrom [11, 31, 6, 1, 0] 18254692386 2734689360
def cert11661 : SearchTree := .node [(26, .hole 0), (32, .node [])]
theorem tree11661 : Closed state11661 := by
  apply closeTree state11661 [state11650] cert11661
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree11650
  · decide
def state11674 := stateFrom [14, 31, 6, 1, 0] 18388222242 2724226128
def cert11674 : SearchTree := .node []
theorem tree11674 : Closed state11674 := by
  apply closeTree state11674 [] cert11674
  · simp
  · decide
end E34C.Sorted35

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state11681 := stateFrom [15, 31, 6, 1, 0] 18321310242 2721104976
def cert11681 : SearchTree := .node []
theorem tree11681 : Closed state11681 := by
  apply closeTree state11681 [] cert11681
  · simp
  · decide
def state11688 := stateFrom [17, 31, 6, 1, 0] 18272503842 2718893136
def cert11688 : SearchTree := .node []
theorem tree11688 : Closed state11688 := by
  apply closeTree state11688 [] cert11688
  · simp
  · decide
def state11714 := stateFrom [18, 31, 6, 1, 0] 18266206242 2718303312
def cert11714 : SearchTree := .node [(19, .node [(12, .node [(25, .node [])]), (22, .node [(10, .node []), (21, .node []), (27, .node [])])])]
theorem tree11714 : Closed state11714 := by
  apply closeTree state11714 [] cert11714
  · simp
  · decide
def state11719 := stateFrom [19, 31, 6, 1, 0] 18266206242 2718893136
def cert11719 : SearchTree := .node []
theorem tree11719 : Closed state11719 := by
  apply closeTree state11719 [] cert11719
  · simp
  · decide
def state11723 := stateFrom [20, 31, 6, 1, 0] 18272503842 2719581264
def cert11723 : SearchTree := .node []
theorem tree11723 : Closed state11723 := by
  apply closeTree state11723 [] cert11723
  · simp
  · decide
def state11726 := stateFrom [22, 31, 6, 1, 0] 18321310242 2724226128
def cert11726 : SearchTree := .node []
theorem tree11726 : Closed state11726 := by
  apply closeTree state11726 [] cert11726
  · simp
  · decide
def state11730 := stateFrom [23, 31, 6, 1, 0] 18388222242 2730505296
def cert11730 : SearchTree := .node []
theorem tree11730 : Closed state11730 := by
  apply closeTree state11730 [] cert11730
  · simp
  · decide
def state11733 := stateFrom [24, 31, 6, 1, 0] 18522439842 2743082064
def cert11733 : SearchTree := .node []
theorem tree11733 : Closed state11733 := by
  apply closeTree state11733 [] cert11733
  · simp
  · decide
def state11736 := stateFrom [26, 31, 6, 1, 0] 18254692386 2785019472
def cert11736 : SearchTree := .node []
theorem tree11736 : Closed state11736 := by
  apply closeTree state11736 [] cert11736
  · simp
  · decide
def state11738 := stateFrom [28, 31, 6, 1, 0] 22552780842 3120563664
def cert11738 : SearchTree := .node []
theorem tree11738 : Closed state11738 := by
  apply closeTree state11738 [] cert11738
  · simp
  · decide
def state11739 := stateFrom [29, 31, 6, 1, 0] 26851938342 2986345680
def cert11739 : SearchTree := .node []
theorem tree11739 : Closed state11739 := by
  apply closeTree state11739 [] cert11739
  · simp
  · decide
def state11740 := stateFrom [32, 31, 6, 1, 0] 18320720418 7012877400
def cert11740 : SearchTree := .node []
theorem tree11740 : Closed state11740 := by
  apply closeTree state11740 [] cert11740
  · simp
  · decide
def state11741 := stateFrom [31, 6, 1, 0] 18253611042 2717910096
def cert11741 : SearchTree := .node [(4, .node []), (7, .node [(18, .node []), (19, .node []), (26, .node [])]), (8, .node []), (9, .node []), (11, .hole 0), (13, .node []), (14, .hole 1), (15, .hole 2), (17, .hole 3), (18, .hole 4), (19, .hole 5), (20, .hole 6), (22, .hole 7), (23, .hole 8), (24, .hole 9), (26, .hole 10), (28, .hole 11), (29, .hole 12), (32, .hole 13)]
theorem tree11741 : Closed state11741 := by
  apply closeTree state11741 [state11661, state11674, state11681, state11688, state11714, state11719, state11723, state11726, state11730, state11733, state11736, state11738, state11739, state11740] cert11741
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree11661
    · exact tree11674
    · exact tree11681
    · exact tree11688
    · exact tree11714
    · exact tree11719
    · exact tree11723
    · exact tree11726
    · exact tree11730
    · exact tree11733
    · exact tree11736
    · exact tree11738
    · exact tree11739
    · exact tree11740
  · decide
def state11798 := stateFrom [19, 32, 6, 1, 0] 20405297202 4899930696
def cert11798 : SearchTree := .node []
theorem tree11798 : Closed state11798 := by
  apply closeTree state11798 [] cert11798
  · simp
  · decide
def state11804 := stateFrom [27, 32, 6, 1, 0] 20403208242 5033165640
def cert11804 : SearchTree := .node []
theorem tree11804 : Closed state11804 := by
  apply closeTree state11804 [] cert11804
  · simp
  · decide
def state11805 := stateFrom [28, 32, 6, 1, 0] 20405297202 5301601224
def cert11805 : SearchTree := .node []
theorem tree11805 : Closed state11805 := by
  apply closeTree state11805 [] cert11805
  · simp
  · decide
def state11806 := stateFrom [33, 32, 6, 1, 0] 20535312690 13488882252
def cert11806 : SearchTree := .node []
theorem tree11806 : Closed state11806 := by
  apply closeTree state11806 [] cert11806
  · simp
  · decide
def state11807 := stateFrom [32, 6, 1, 0] 20401094706 4898947656
def cert11807 : SearchTree := .node [(7, .node []), (8, .node []), (10, .node [(28, .node [(22, .node [(26, .node [])])])]), (11, .node []), (14, .node []), (19, .hole 0), (27, .hole 1), (28, .hole 2), (33, .hole 3)]
theorem tree11807 : Closed state11807 := by
  apply closeTree state11807 [state11798, state11804, state11805, state11806] cert11807
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree11798
    · exact tree11804
    · exact tree11805
    · exact tree11806
  · decide
def state11856 := stateFrom [33, 6, 1, 0] 22548578346 9261023556
def cert11856 : SearchTree := .node [(7, .node []), (9, .node []), (10, .node []), (11, .node []), (28, .node []), (29, .node [])]
theorem tree11856 : Closed state11856 := by
  apply closeTree state11856 [] cert11856
  · simp
  · decide
def state11857 := stateFrom [6, 1, 0] 18253611042 536870976
def cert11857 : SearchTree := .node [(8, .node [(9, .node [(13, .node [])]), (11, .node []), (13, .node []), (15, .node [])]), (9, .hole 0), (10, .hole 1), (12, .hole 2), (13, .hole 3), (14, .hole 4), (15, .hole 5), (16, .hole 6), (17, .hole 7), (19, .hole 8), (20, .hole 9), (22, .hole 10), (23, .hole 11), (24, .hole 12), (25, .hole 13), (26, .hole 14), (27, .hole 15), (28, .hole 16), (29, .hole 17), (31, .hole 18), (32, .hole 19), (33, .hole 20)]
theorem tree11857 : Closed state11857 := by
  apply closeTree state11857 [state10553, state10637, state10770, state10810, state10854, state10946, state10992, state11024, state11090, state11139, state11224, state11248, state11288, state11341, state11386, state11440, state11486, state11525, state11741, state11807, state11856] cert11857
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree10553
    · exact tree10637
    · exact tree10770
    · exact tree10810
    · exact tree10854
    · exact tree10946
    · exact tree10992
    · exact tree11024
    · exact tree11090
    · exact tree11139
    · exact tree11224
    · exact tree11248
    · exact tree11288
    · exact tree11341
    · exact tree11386
    · exact tree11440
    · exact tree11486
    · exact tree11525
    · exact tree11741
    · exact tree11807
    · exact tree11856
  · decide
def state11902 := stateFrom [9, 7, 1, 0] 17850958146 8925479556
def cert11902 : SearchTree := .node [(3, .node []), (10, .node []), (12, .node []), (13, .node []), (15, .node []), (17, .node []), (25, .node []), (26, .node [])]
theorem tree11902 : Closed state11902 := by
  apply closeTree state11902 [] cert11902
  · simp
  · decide
def state11984 := stateFrom [25, 17, 12, 11, 7, 1, 0] 18824037474 2582608272
def cert11984 : SearchTree := .node [(15, .node [(19, .node [])]), (19, .node []), (20, .node [(24, .node [])]), (24, .node [])]
theorem tree11984 : Closed state11984 := by
  apply closeTree state11984 [] cert11984
  · simp
  · decide
def state11995 := stateFrom [17, 12, 11, 7, 1, 0] 18824037474 2442074256
def cert11995 : SearchTree := .node [(15, .node []), (20, .node []), (25, .hole 0), (29, .node [(24, .node []), (28, .node [])])]
theorem tree11995 : Closed state11995 := by
  apply closeTree state11995 [state11984] cert11995
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree11984
  · decide
def state12001 := stateFrom [12, 11, 7, 1, 0] 18824037474 2441091216
def cert12001 : SearchTree := .node [(17, .hole 0)]
theorem tree12001 : Closed state12001 := by
  apply closeTree state12001 [state11995] cert12001
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree11995
  · decide
def state12023 := stateFrom [32, 11, 7, 1, 0] 17752409154 6727665816
def cert12023 : SearchTree := .node []
theorem tree12023 : Closed state12023 := by
  apply closeTree state12023 [] cert12023
  · simp
  · decide
def state12025 := stateFrom [11, 7, 1, 0] 17750295618 2432698512
def cert12025 : SearchTree := .node [(5, .node [(8, .node [])]), (8, .node [(9, .node [])]), (9, .node []), (12, .hole 0), (13, .node []), (16, .node []), (17, .node []), (32, .hole 1)]
theorem tree12025 : Closed state12025 := by
  apply closeTree state12025 [state12001, state12023] cert12025
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree12001
    · exact tree12023
  · decide
def state12086 := stateFrom [12, 7, 1, 0] 17733519426 1350570144
def cert12086 : SearchTree := .node [(8, .node []), (9, .node []), (13, .node [(31, .node [])]), (18, .node []), (23, .node []), (31, .node [])]
theorem tree12086 : Closed state12086 := by
  apply closeTree state12086 [] cert12086
  · simp
  · decide
def state12121 := stateFrom [22, 20, 8, 14, 7, 1, 0] 17729335362 8996372868
def cert12121 : SearchTree := .node [(10, .node [(28, .node [])]), (16, .node []), (28, .node [])]
theorem tree12121 : Closed state12121 := by
  apply closeTree state12121 [] cert12121
  · simp
  · decide
def state12131 := stateFrom [34, 20, 8, 14, 7, 1, 0] 17729335362 9063482244
def cert12131 : SearchTree := .node [(11, .node []), (28, .node [])]
theorem tree12131 : Closed state12131 := by
  apply closeTree state12131 [] cert12131
  · simp
  · decide
def state12132 := stateFrom [20, 8, 14, 7, 1, 0] 17729335362 406438272
def cert12132 : SearchTree := .node [(12, .node [(11, .node [(18, .node [])]), (18, .node [(25, .node [])]), (25, .node [])]), (22, .hole 0), (34, .hole 1)]
theorem tree12132 : Closed state12132 := by
  apply closeTree state12132 [state12121, state12131] cert12132
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree12121
    · exact tree12131
  · decide
def state12139 := stateFrom [8, 14, 7, 1, 0] 17720942658 404767104
def cert12139 : SearchTree := .node [(20, .hole 0)]
theorem tree12139 : Closed state12139 := by
  apply closeTree state12139 [state12132] cert12139
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree12132
  · decide
def state12175 := stateFrom [14, 7, 1, 0] 17720942658 270549120
def cert12175 : SearchTree := .node [(8, .hole 0), (15, .node []), (19, .node []), (20, .node []), (24, .node []), (27, .node []), (31, .node [])]
theorem tree12175 : Closed state12175 := by
  apply closeTree state12175 [state12139] cert12175
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree12139
  · decide
def state12217 := stateFrom [15, 7, 1, 0] 17718853698 403734912
def cert12217 : SearchTree := .node [(9, .node []), (13, .node []), (16, .node []), (28, .node [])]
theorem tree12217 : Closed state12217 := by
  apply closeTree state12217 [] cert12217
  · simp
  · decide
def state12266 := stateFrom [31, 16, 7, 1, 0] 17734600770 3557360304
def cert12266 : SearchTree := .node []
theorem tree12266 : Closed state12266 := by
  apply closeTree state12266 [] cert12266
  · simp
  · decide
end E34C.Sorted35
