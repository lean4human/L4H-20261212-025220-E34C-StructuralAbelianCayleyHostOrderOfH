import Sorted32Compact18Bundle

namespace E34C.Sorted32
set_option maxRecDepth 10000
def state12596 := stateFrom [30, 20, 18, 19, 3, 2, 0] 3221389318 947747896
def cert12596 : SearchTree := .node [(13, .node [(29, .node [(12, .node [(14, .node [])]), (14, .node [])])]), (28, .node []), (29, .node [])]
theorem tree12596 : Closed state12596 := by
  apply closeTree state12596 [] cert12596
  · simp
  · decide
def state12608 := stateFrom [20, 18, 19, 3, 2, 0] 3221389318 538800136
def cert12608 : SearchTree := .node [(15, .node [(13, .node []), (14, .node [])]), (30, .hole 0), (31, .node [(14, .node []), (29, .node [])])]
theorem tree12608 : Closed state12608 := by
  apply closeTree state12608 [state12596] cert12608
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree12596
  · decide
def state12614 := stateFrom [18, 19, 3, 2, 0] 3221389318 537747464
def cert12614 : SearchTree := .node [(20, .hole 0)]
theorem tree12614 : Closed state12614 := by
  apply closeTree state12614 [state12608] cert12614
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree12608
  · decide
def state12635 := stateFrom [19, 3, 2, 0] 3221389318 537468936
def cert12635 : SearchTree := .node [(5, .node []), (11, .node []), (18, .hole 0), (20, .node []), (21, .node []), (27, .node [])]
theorem tree12635 : Closed state12635 := by
  apply closeTree state12635 [state12614] cert12635
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree12614
  · decide
def state12662 := stateFrom [30, 21, 19, 20, 3, 2, 0] 3221569542 955956792
def cert12662 : SearchTree := .node [(12, .node []), (28, .node []), (29, .node [])]
theorem tree12662 : Closed state12662 := by
  apply closeTree state12662 [] cert12662
  · simp
  · decide
def state12669 := stateFrom [31, 21, 19, 20, 3, 2, 0] 3221569542 813349912
def cert12669 : SearchTree := .node [(13, .node []), (15, .node []), (29, .node [])]
theorem tree12669 : Closed state12669 := by
  apply closeTree state12669 [] cert12669
  · simp
  · decide
def state12670 := stateFrom [21, 19, 20, 3, 2, 0] 3221569542 540719112
def cert12670 : SearchTree := .node [(14, .node [(12, .node [(15, .node [])]), (13, .node []), (15, .node [(28, .node [])]), (28, .node [])]), (30, .hole 0), (31, .hole 1)]
theorem tree12670 : Closed state12670 := by
  apply closeTree state12670 [state12662, state12669] cert12670
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree12662
    · exact tree12669
  · decide
def state12675 := stateFrom [19, 20, 3, 2, 0] 3221569542 538619912
def cert12675 : SearchTree := .node [(21, .hole 0)]
theorem tree12675 : Closed state12675 := by
  apply closeTree state12675 [state12670] cert12675
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree12670
  · decide
def state12687 := stateFrom [20, 3, 2, 0] 3221504006 538087432
def cert12687 : SearchTree := .node [(19, .hole 0), (21, .node []), (22, .node [])]
theorem tree12687 : Closed state12687 := by
  apply closeTree state12687 [state12675] cert12687
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree12675
  · decide
def state12734 := stateFrom [20, 21, 3, 2, 0] 3221921798 540301320
def cert12734 : SearchTree := .node [(22, .node [(31, .node [(14, .node [])])])]
theorem tree12734 : Closed state12734 := by
  apply closeTree state12734 [] cert12734
  · simp
  · decide
def state12742 := stateFrom [23, 21, 3, 2, 0] 3222810630 547637768
def cert12742 : SearchTree := .node []
theorem tree12742 : Closed state12742 := by
  apply closeTree state12742 [] cert12742
  · simp
  · decide
def state12748 := stateFrom [21, 3, 2, 0] 3221757958 539248648
def cert12748 : SearchTree := .node [(5, .node [(20, .node [(31, .node [(14, .node [])])]), (22, .node [(31, .node [(14, .node [])])])]), (20, .hole 0), (22, .node []), (23, .hole 1)]
theorem tree12748 : Closed state12748 := by
  apply closeTree state12748 [state12734, state12742] cert12748
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree12734
    · exact tree12742
  · decide
def state12771 := stateFrom [22, 3, 2, 0] 3222278150 541598728
def cert12771 : SearchTree := .node [(5, .node []), (21, .node []), (23, .node []), (24, .node [])]
theorem tree12771 : Closed state12771 := by
  apply closeTree state12771 [] cert12771
  · simp
  · decide
def state12799 := stateFrom [23, 3, 2, 0] 3223324678 546312712
def cert12799 : SearchTree := .node [(22, .node [(24, .node [(31, .node [])])]), (24, .node []), (25, .node [])]
theorem tree12799 : Closed state12799 := by
  apply closeTree state12799 [] cert12799
  · simp
  · decide
def state12830 := stateFrom [25, 23, 24, 3, 2, 0] 3226473478 597691272
def cert12830 : SearchTree := .node [(10, .node [(8, .node []), (9, .node [])]), (20, .node []), (31, .node [(9, .node []), (19, .node []), (29, .node [])])]
theorem tree12830 : Closed state12830 := by
  apply closeTree state12830 [] cert12830
  · simp
  · decide
def state12831 := stateFrom [23, 24, 3, 2, 0] 3226473478 564136712
def cert12831 : SearchTree := .node [(25, .hole 0)]
theorem tree12831 : Closed state12831 := by
  apply closeTree state12831 [state12830] cert12831
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree12830
  · decide
def state12834 := stateFrom [24, 3, 2, 0] 3225420806 555747592
def cert12834 : SearchTree := .node [(23, .hole 0), (25, .node []), (26, .node [])]
theorem tree12834 : Closed state12834 := by
  apply closeTree state12834 [state12831] cert12834
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree12831
  · decide
def state12863 := stateFrom [25, 3, 2, 0] 3229614598 574620808
def cert12863 : SearchTree := .node [(14, .node []), (24, .node [(26, .node [])]), (26, .node []), (27, .node [])]
theorem tree12863 : Closed state12863 := by
  apply closeTree state12863 [] cert12863
  · simp
  · decide
def state12885 := stateFrom [26, 3, 2, 0] 3238002950 612368968
def cert12885 : SearchTree := .node [(11, .node []), (18, .node []), (25, .node []), (27, .node []), (28, .node [])]
theorem tree12885 : Closed state12885 := by
  apply closeTree state12885 [] cert12885
  · simp
  · decide
def state12919 := stateFrom [27, 3, 2, 0] 3254780038 687866152
def cert12919 : SearchTree := .node [(5, .node []), (10, .node []), (26, .node []), (28, .node []), (29, .node [])]
theorem tree12919 : Closed state12919 := by
  apply closeTree state12919 [] cert12919
  · simp
  · decide
def state12962 := stateFrom [28, 3, 2, 0] 3288334406 838860952
def cert12962 : SearchTree := .node [(5, .node []), (9, .node []), (22, .node []), (27, .node [(29, .node [(24, .node [(18, .node [])])])]), (29, .node [])]
theorem tree12962 : Closed state12962 := by
  apply closeTree state12962 [] cert12962
  · simp
  · decide
def state12990 := stateFrom [29, 3, 2, 0] 3355443238 603979848
def cert12990 : SearchTree := .node [(8, .node []), (24, .node []), (28, .node [])]
theorem tree12990 : Closed state12990 := by
  apply closeTree state12990 [] cert12990
  · simp
  · decide
def state12991 := stateFrom [3, 2, 0] 3221225478 536870920
def cert12991 : SearchTree := .node [(6, .hole 0), (7, .node [(8, .node []), (9, .node [])]), (8, .node [(7, .node [(9, .node [])]), (9, .node []), (10, .node [])]), (9, .hole 1), (10, .hole 2), (11, .hole 3), (12, .hole 4), (13, .hole 5), (14, .hole 6), (15, .hole 7), (16, .hole 8), (18, .hole 9), (19, .hole 10), (20, .hole 11), (21, .hole 12), (22, .hole 13), (23, .hole 14), (24, .hole 15), (25, .hole 16), (26, .hole 17), (27, .hole 18), (28, .hole 19), (29, .hole 20)]
theorem tree12991 : Closed state12991 := by
  apply closeTree state12991 [state12090, state12217, state12249, state12297, state12348, state12407, state12443, state12469, state12510, state12538, state12635, state12687, state12748, state12771, state12799, state12834, state12863, state12885, state12919, state12962, state12990] cert12991
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree12090
    · exact tree12217
    · exact tree12249
    · exact tree12297
    · exact tree12348
    · exact tree12407
    · exact tree12443
    · exact tree12469
    · exact tree12510
    · exact tree12538
    · exact tree12635
    · exact tree12687
    · exact tree12748
    · exact tree12771
    · exact tree12799
    · exact tree12834
    · exact tree12863
    · exact tree12885
    · exact tree12919
    · exact tree12962
    · exact tree12990
  · decide
end E34C.Sorted32

namespace E34C.Sorted32
set_option maxRecDepth 10000
def state13085 := stateFrom [7, 4, 2, 0] 1207959588 838860952
def cert13085 : SearchTree := .node [(6, .node []), (9, .node [(24, .node [])]), (12, .node []), (17, .node []), (22, .node []), (24, .node []), (31, .node [])]
theorem tree13085 : Closed state13085 := by
  apply closeTree state13085 [] cert13085
  · simp
  · decide
def state13140 := stateFrom [10, 8, 4, 2, 0] 1140850756 289408272
def cert13140 : SearchTree := .node [(24, .node [])]
theorem tree13140 : Closed state13140 := by
  apply closeTree state13140 [] cert13140
  · simp
  · decide
def state13147 := stateFrom [14, 8, 4, 2, 0] 1145046084 286544144
def cert13147 : SearchTree := .node []
theorem tree13147 : Closed state13147 := by
  apply closeTree state13147 [] cert13147
  · simp
  · decide
def state13149 := stateFrom [22, 8, 4, 2, 0] 1141129284 290460944
def cert13149 : SearchTree := .node []
theorem tree13149 : Closed state13149 := by
  apply closeTree state13149 [] cert13149
  · simp
  · decide
def state13150 := stateFrom [24, 8, 4, 2, 0] 1141968964 289408272
def cert13150 : SearchTree := .node []
theorem tree13150 : Closed state13150 := by
  apply closeTree state13150 [] cert13150
  · simp
  · decide
def state13151 := stateFrom [8, 4, 2, 0] 1140850756 285212944
def cert13151 : SearchTree := .node [(1, .node []), (7, .node [(10, .node [(29, .node [(27, .node [])])])]), (9, .node [(10, .node [])]), (10, .hole 0), (11, .node []), (14, .hole 1), (22, .hole 2), (24, .hole 3)]
theorem tree13151 : Closed state13151 := by
  apply closeTree state13151 [state13140, state13147, state13149, state13150] cert13151
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree13140
    · exact tree13147
    · exact tree13149
    · exact tree13150
  · decide
def state13208 := stateFrom [29, 9, 4, 2, 0] 1108349060 947913272
def cert13208 : SearchTree := .node []
theorem tree13208 : Closed state13208 := by
  apply closeTree state13208 [] cert13208
  · simp
  · decide
def state13209 := stateFrom [9, 4, 2, 0] 1107296388 411042352
def cert13209 : SearchTree := .node [(1, .node []), (6, .node []), (10, .node []), (11, .node [(29, .node [])]), (16, .node []), (20, .node []), (24, .node []), (29, .hole 0)]
theorem tree13209 : Closed state13209 := by
  apply closeTree state13209 [state13208] cert13209
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree13208
  · decide
def state13241 := stateFrom [10, 4, 2, 0] 1090519300 339739728
def cert13241 : SearchTree := .node [(7, .node []), (9, .node []), (12, .node [(28, .node [])]), (28, .node [])]
theorem tree13241 : Closed state13241 := by
  apply closeTree state13241 [] cert13241
  · simp
  · decide
def state13300 := stateFrom [30, 27, 13, 11, 4, 2, 0] 1082475012 1042983160
def cert13300 : SearchTree := .node [(7, .node [(12, .node []), (28, .node [])]), (12, .node []), (21, .node []), (28, .node [])]
theorem tree13300 : Closed state13300 := by
  apply closeTree state13300 [] cert13300
  · simp
  · decide
def state13301 := stateFrom [27, 13, 11, 4, 2, 0] 1082475012 438839472
def cert13301 : SearchTree := .node [(14, .node [(5, .node []), (12, .node []), (28, .node [])]), (23, .node [(5, .node []), (7, .node []), (21, .node [])]), (30, .hole 0)]
theorem tree13301 : Closed state13301 := by
  apply closeTree state13301 [state13300] cert13301
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree13300
  · decide
def state13304 := stateFrom [13, 11, 4, 2, 0] 1082130948 304621712
def cert13304 : SearchTree := .node [(27, .hole 0)]
theorem tree13304 : Closed state13304 := by
  apply closeTree state13304 [state13301] cert13304
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree13301
  · decide
def state13326 := stateFrom [11, 4, 2, 0] 1082130948 304089232
def cert13326 : SearchTree := .node [(5, .node []), (6, .node []), (10, .node []), (13, .hole 0), (16, .node []), (17, .node []), (20, .node []), (27, .node []), (28, .node [])]
theorem tree13326 : Closed state13326 := by
  apply closeTree state13326 [state13304] cert13326
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree13304
  · decide
def state13363 := stateFrom [26, 12, 4, 2, 0] 1078215684 353374544
def cert13363 : SearchTree := .node []
theorem tree13363 : Closed state13363 := by
  apply closeTree state13363 [] cert13363
  · simp
  · decide
def state13364 := stateFrom [12, 4, 2, 0] 1077937156 286265616
def cert13364 : SearchTree := .node [(1, .node []), (5, .node []), (9, .node [(14, .node [(27, .node [])])]), (13, .node [(14, .node [])]), (14, .node []), (26, .hole 0)]
theorem tree13364 : Closed state13364 := by
  apply closeTree state13364 [state13363] cert13364
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree13363
  · decide
def state13407 := stateFrom [14, 13, 4, 2, 0] 3227520006 278688272
def cert13407 : SearchTree := .node [(15, .node [(10, .node [(9, .node [])]), (21, .node [(20, .node [])]), (22, .node [(20, .node [])]), (31, .node [])])]
theorem tree13407 : Closed state13407 := by
  apply closeTree state13407 [] cert13407
  · simp
  · decide
def state13438 := stateFrom [24, 13, 4, 2, 0] 1076893700 298329872
def cert13438 : SearchTree := .node [(25, .node [(21, .node [(10, .node [])]), (31, .node [])])]
theorem tree13438 : Closed state13438 := by
  apply closeTree state13438 [] cert13438
  · simp
  · decide
def state13444 := stateFrom [29, 13, 4, 2, 0] 1109461124 948445752
def cert13444 : SearchTree := .node []
theorem tree13444 : Closed state13444 := by
  apply closeTree state13444 [] cert13444
  · simp
  · decide
def state13446 := stateFrom [13, 4, 2, 0] 1075841028 277357072
def cert13446 : SearchTree := .node [(1, .node []), (6, .node []), (12, .node []), (14, .hole 0), (15, .node [(25, .node [])]), (20, .node []), (24, .hole 1), (25, .node []), (28, .node []), (29, .hole 2)]
theorem tree13446 : Closed state13446 := by
  apply closeTree state13446 [state13407, state13438, state13444] cert13446
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree13407
    · exact tree13438
    · exact tree13444
  · decide
def state13466 := stateFrom [14, 4, 2, 0] 1074794500 272909328
def cert13466 : SearchTree := .node [(6, .node []), (9, .node []), (13, .node []), (15, .node []), (16, .node [])]
theorem tree13466 : Closed state13466 := by
  apply closeTree state13466 [] cert13466
  · simp
  · decide
def state13515 := stateFrom [15, 4, 2, 0] 1074274308 270698512
def cert13515 : SearchTree := .node [(6, .node []), (10, .node []), (17, .node [(23, .node [])]), (23, .node []), (28, .node [])]
theorem tree13515 : Closed state13515 := by
  apply closeTree state13515 [] cert13515
  · simp
  · decide
def state13546 := stateFrom [16, 4, 2, 0] 1074020356 269553680
def cert13546 : SearchTree := .node [(1, .node []), (6, .node []), (10, .node []), (11, .node []), (15, .node []), (22, .node []), (26, .node [])]
theorem tree13546 : Closed state13546 := by
  apply closeTree state13546 [] cert13546
  · simp
  · decide
def state13606 := stateFrom [7, 18, 4, 2, 0] 1612777484 436486320
def cert13606 : SearchTree := .node []
theorem tree13606 : Closed state13606 := by
  apply closeTree state13606 [] cert13606
  · simp
  · decide
def state13614 := stateFrom [11, 18, 4, 2, 0] 1107361924 279202320
def cert13614 : SearchTree := .node []
theorem tree13614 : Closed state13614 := by
  apply closeTree state13614 [] cert13614
  · simp
  · decide
def state13630 := stateFrom [12, 18, 4, 2, 0] 1157693764 273962000
def cert13630 : SearchTree := .node [(20, .node [])]
theorem tree13630 : Closed state13630 := by
  apply closeTree state13630 [] cert13630
  · simp
  · decide
def state13643 := stateFrom [13, 18, 4, 2, 0] 1216414244 271345680
def cert13643 : SearchTree := .node [(20, .node [(30, .node [(14, .node [])])])]
theorem tree13643 : Closed state13643 := by
  apply closeTree state13643 [] cert13643
  · simp
  · decide
end E34C.Sorted32
