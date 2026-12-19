import Sorted32Compact20Bundle

namespace E34C.Sorted32
set_option maxRecDepth 10000
def state13647 := stateFrom [15, 18, 4, 2, 0] 1612777484 269410320
def cert13647 : SearchTree := .node []
theorem tree13647 : Closed state13647 := by
  apply closeTree state13647 [] cert13647
  · simp
  · decide
def state13661 := stateFrom [20, 18, 4, 2, 0] 1073807364 269766672
def cert13661 : SearchTree := .node [(28, .node [])]
theorem tree13661 : Closed state13661 := by
  apply closeTree state13661 [] cert13661
  · simp
  · decide
def state13662 := stateFrom [24, 18, 4, 2, 0] 1141968964 289686800
def cert13662 : SearchTree := .node []
theorem tree13662 : Closed state13662 := by
  apply closeTree state13662 [] cert13662
  · simp
  · decide
def state13663 := stateFrom [28, 18, 4, 2, 0] 1094780164 335822928
def cert13663 : SearchTree := .node []
theorem tree13663 : Closed state13663 := by
  apply closeTree state13663 [] cert13663
  · simp
  · decide
def state13664 := stateFrom [18, 4, 2, 0] 1073807364 268714000
def cert13664 : SearchTree := .node [(1, .node [(20, .node [])]), (5, .node [(20, .node [(30, .node [(14, .node [])])])]), (6, .node [(28, .node [])]), (7, .hole 0), (11, .hole 1), (12, .hole 2), (13, .hole 3), (15, .hole 4), (20, .hole 5), (24, .hole 6), (28, .hole 7)]
theorem tree13664 : Closed state13664 := by
  apply closeTree state13664 [state13606, state13614, state13630, state13643, state13647, state13661, state13662, state13663] cert13664
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree13606
    · exact tree13614
    · exact tree13630
    · exact tree13643
    · exact tree13647
    · exact tree13661
    · exact tree13662
    · exact tree13663
  · decide
def state13724 := stateFrom [22, 5, 20, 4, 2, 0] 3221667846 944837688
def cert13724 : SearchTree := .node [(14, .node []), (15, .node []), (30, .node []), (31, .node [])]
theorem tree13724 : Closed state13724 := by
  apply closeTree state13724 [] cert13724
  · simp
  · decide
def state13727 := stateFrom [5, 20, 4, 2, 0] 3221667846 940642360
def cert13727 : SearchTree := .node [(6, .node [(14, .node []), (15, .node []), (30, .node []), (31, .node [])]), (22, .hole 0)]
theorem tree13727 : Closed state13727 := by
  apply closeTree state13727 [state13724] cert13727
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree13724
  · decide
def state13774 := stateFrom [9, 20, 4, 2, 0] 1210337316 311497360
def cert13774 : SearchTree := .node []
theorem tree13774 : Closed state13774 := by
  apply closeTree state13774 [] cert13774
  · simp
  · decide
def state13777 := stateFrom [12, 20, 4, 2, 0] 1090797828 273749008
def cert13777 : SearchTree := .node []
theorem tree13777 : Closed state13777 := by
  apply closeTree state13777 [] cert13777
  · simp
  · decide
def state13803 := stateFrom [13, 20, 4, 2, 0] 1115964036 272185360
def cert13803 : SearchTree := .node [(22, .node [(7, .node []), (14, .node []), (23, .node []), (30, .node [])])]
theorem tree13803 : Closed state13803 := by
  apply closeTree state13803 [] cert13803
  · simp
  · decide
def state13805 := stateFrom [22, 20, 4, 2, 0] 1074020356 273749008
def cert13805 : SearchTree := .node []
theorem tree13805 : Closed state13805 := by
  apply closeTree state13805 [] cert13805
  · simp
  · decide
def state13806 := stateFrom [28, 20, 4, 2, 0] 1090797828 336662608
def cert13806 : SearchTree := .node []
theorem tree13806 : Closed state13806 := by
  apply closeTree state13806 [] cert13806
  · simp
  · decide
def state13807 := stateFrom [20, 4, 2, 0] 1074020356 269553680
def cert13807 : SearchTree := .node [(1, .node []), (5, .hole 0), (6, .node [(13, .node [(7, .node []), (14, .node []), (23, .node []), (30, .node [])]), (28, .node [])]), (9, .hole 1), (12, .hole 2), (13, .hole 3), (22, .hole 4), (28, .hole 5)]
theorem tree13807 : Closed state13807 := by
  apply closeTree state13807 [state13727, state13774, state13777, state13803, state13805, state13806] cert13807
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree13727
    · exact tree13774
    · exact tree13777
    · exact tree13803
    · exact tree13805
    · exact tree13806
  · decide
def state13855 := stateFrom [22, 4, 2, 0] 1074794500 272909328
def cert13855 : SearchTree := .node [(5, .node []), (6, .node []), (10, .node [(16, .node [(26, .node [])])]), (13, .node []), (16, .node []), (24, .node [])]
theorem tree13855 : Closed state13855 := by
  apply closeTree state13855 [] cert13855
  · simp
  · decide
def state13901 := stateFrom [26, 9, 24, 4, 2, 0] 1212318756 395318224
def cert13901 : SearchTree := .node [(5, .node []), (27, .node [])]
theorem tree13901 : Closed state13901 := by
  apply closeTree state13901 [] cert13901
  · simp
  · decide
def state13902 := stateFrom [9, 24, 4, 2, 0] 1212318756 328209296
def cert13902 : SearchTree := .node [(14, .node [(5, .node [(20, .node [])]), (10, .node []), (15, .node [(20, .node [])]), (27, .node [])]), (26, .hole 0)]
theorem tree13902 : Closed state13902 := by
  apply closeTree state13902 [state13901] cert13902
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree13901
  · decide
def state13910 := stateFrom [24, 4, 2, 0] 1077937156 286265616
def cert13910 : SearchTree := .node [(6, .node []), (7, .node []), (9, .hole 0), (14, .node []), (15, .node []), (26, .node [])]
theorem tree13910 : Closed state13910 := by
  apply closeTree state13910 [state13902] cert13910
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree13902
  · decide
def state13940 := stateFrom [26, 4, 2, 0] 1090519300 339739728
def cert13940 : SearchTree := .node [(6, .node []), (12, .node [(28, .node [])]), (15, .node []), (28, .node [])]
theorem tree13940 : Closed state13940 := by
  apply closeTree state13940 [] cert13940
  · simp
  · decide
def state13973 := stateFrom [28, 4, 2, 0] 1140850756 285212944
def cert13973 : SearchTree := .node [(1, .node []), (5, .node []), (10, .node []), (11, .node []), (13, .node []), (16, .node []), (22, .node [])]
theorem tree13973 : Closed state13973 := by
  apply closeTree state13973 [] cert13973
  · simp
  · decide
def state13974 := stateFrom [4, 2, 0] 1073741828 268435472
def cert13974 : SearchTree := .node [(5, .node [(7, .node []), (11, .node []), (20, .node []), (21, .node []), (22, .node [])]), (7, .hole 0), (8, .hole 1), (9, .hole 2), (10, .hole 3), (11, .hole 4), (12, .hole 5), (13, .hole 6), (14, .hole 7), (15, .hole 8), (16, .hole 9), (18, .hole 10), (20, .hole 11), (22, .hole 12), (24, .hole 13), (26, .hole 14), (28, .hole 15)]
theorem tree13974 : Closed state13974 := by
  apply closeTree state13974 [state13085, state13151, state13209, state13241, state13326, state13364, state13446, state13466, state13515, state13546, state13664, state13807, state13855, state13910, state13940, state13973] cert13974
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree13085
    · exact tree13151
    · exact tree13209
    · exact tree13241
    · exact tree13326
    · exact tree13364
    · exact tree13446
    · exact tree13466
    · exact tree13515
    · exact tree13546
    · exact tree13664
    · exact tree13807
    · exact tree13855
    · exact tree13910
    · exact tree13940
    · exact tree13973
  · decide
def state14051 := stateFrom [23, 9, 5, 2, 0] 1644445836 413141552
def cert14051 : SearchTree := .node []
theorem tree14051 : Closed state14051 := by
  apply closeTree state14051 [] cert14051
  · simp
  · decide
def state14054 := stateFrom [9, 5, 2, 0] 1644167308 411042352
def cert14054 : SearchTree := .node [(6, .node [(8, .node [(29, .node [(26, .node []), (28, .node [])])])]), (8, .node []), (11, .node []), (12, .node []), (23, .hole 0)]
theorem tree14054 : Closed state14054 := by
  apply closeTree state14054 [state14051] cert14054
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree14051
  · decide
def state14098 := stateFrom [10, 5, 2, 0] 1627390220 138413088
def cert14098 : SearchTree := .node [(7, .node [(9, .node [])]), (9, .node []), (12, .node []), (13, .node []), (18, .node [])]
theorem tree14098 : Closed state14098 := by
  apply closeTree state14098 [] cert14098
  · simp
  · decide
def state14133 := stateFrom [11, 5, 2, 0] 1619001868 203425888
def cert14133 : SearchTree := .node [(7, .node []), (8, .node []), (14, .node []), (20, .node []), (28, .node [])]
theorem tree14133 : Closed state14133 := by
  apply closeTree state14133 [] cert14133
  · simp
  · decide
def state14175 := stateFrom [13, 5, 2, 0] 1612711948 151527712
def cert14175 : SearchTree := .node [(16, .node [])]
theorem tree14175 : Closed state14175 := by
  apply closeTree state14175 [] cert14175
  · simp
  · decide
def state14200 := stateFrom [14, 5, 2, 0] 1611665420 142885408
def cert14200 : SearchTree := .node [(11, .node []), (17, .node []), (25, .node [])]
theorem tree14200 : Closed state14200 := by
  apply closeTree state14200 [] cert14200
  · simp
  · decide
def state14224 := stateFrom [15, 5, 2, 0] 1611145228 138576928
def cert14224 : SearchTree := .node [(7, .node []), (18, .node []), (26, .node [])]
theorem tree14224 : Closed state14224 := by
  apply closeTree state14224 [] cert14224
  · simp
  · decide
def state14243 := stateFrom [16, 5, 2, 0] 1610891276 136382496
def cert14243 : SearchTree := .node [(7, .node []), (19, .node []), (23, .node [])]
theorem tree14243 : Closed state14243 := by
  apply closeTree state14243 [] cert14243
  · simp
  · decide
end E34C.Sorted32

namespace E34C.Sorted32
set_option maxRecDepth 10000
def state14289 := stateFrom [18, 5, 2, 0] 1610678284 135028768
def cert14289 : SearchTree := .node [(1, .node []), (7, .node []), (8, .node []), (15, .node []), (17, .node []), (20, .node [(21, .node [])]), (21, .node [])]
theorem tree14289 : Closed state14289 := by
  apply closeTree state14289 [] cert14289
  · simp
  · decide
def state14339 := stateFrom [21, 19, 5, 2, 0] 1610842124 137127968
def cert14339 : SearchTree := .node [(22, .node [(15, .node [(14, .node [])])])]
theorem tree14339 : Closed state14339 := by
  apply closeTree state14339 [] cert14339
  · simp
  · decide
def state14341 := stateFrom [22, 19, 5, 2, 0] 1610776588 140276768
def cert14341 : SearchTree := .node []
theorem tree14341 : Closed state14341 := by
  apply closeTree state14341 [] cert14341
  · simp
  · decide
def state14346 := stateFrom [19, 5, 2, 0] 1610776588 135028768
def cert14346 : SearchTree := .node [(7, .node []), (20, .node [(21, .node [(15, .node [(14, .node [])])]), (22, .node [(15, .node [(14, .node [])])])]), (21, .hole 0), (22, .hole 1)]
theorem tree14346 : Closed state14346 := by
  apply closeTree state14346 [state14339, state14341] cert14346
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree14339
    · exact tree14341
  · decide
def state14376 := stateFrom [20, 5, 2, 0] 1610891276 135434272
def cert14376 : SearchTree := .node [(6, .node []), (19, .node [(21, .node [(30, .node [])])]), (21, .node []), (23, .node [])]
theorem tree14376 : Closed state14376 := by
  apply closeTree state14376 [] cert14376
  · simp
  · decide
def state14433 := stateFrom [23, 21, 5, 2, 0] 1611423756 144771616
def cert14433 : SearchTree := .node []
theorem tree14433 : Closed state14433 := by
  apply closeTree state14433 [] cert14433
  · simp
  · decide
def state14435 := stateFrom [24, 21, 5, 2, 0] 1611145228 157355296
def cert14435 : SearchTree := .node []
theorem tree14435 : Closed state14435 := by
  apply closeTree state14435 [] cert14435
  · simp
  · decide
def state14439 := stateFrom [21, 5, 2, 0] 1611145228 136382496
def cert14439 : SearchTree := .node [(6, .node []), (7, .node []), (8, .node []), (18, .node [(20, .node [])]), (20, .node [(22, .node [])]), (22, .node []), (23, .hole 0), (24, .hole 1)]
theorem tree14439 : Closed state14439 := by
  apply closeTree state14439 [state14433, state14435] cert14439
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree14433
    · exact tree14435
  · decide
def state14458 := stateFrom [22, 5, 2, 0] 1611665420 138576928
def cert14458 : SearchTree := .node [(19, .node []), (25, .node [])]
theorem tree14458 : Closed state14458 := by
  apply closeTree state14458 [] cert14458
  · simp
  · decide
def state14488 := stateFrom [23, 5, 2, 0] 1612711948 142885408
def cert14488 : SearchTree := .node [(7, .node []), (16, .node []), (25, .node []), (26, .node [])]
theorem tree14488 : Closed state14488 := by
  apply closeTree state14488 [] cert14488
  · simp
  · decide
def state14519 := stateFrom [24, 5, 2, 0] 1614808076 151527712
def cert14519 : SearchTree := .node [(7, .node []), (8, .node []), (21, .node []), (26, .node []), (27, .node [])]
theorem tree14519 : Closed state14519 := by
  apply closeTree state14519 [] cert14519
  · simp
  · decide
def state14548 := stateFrom [25, 5, 2, 0] 1619001868 168824992
def cert14548 : SearchTree := .node [(7, .node []), (14, .node []), (16, .node []), (28, .node [])]
theorem tree14548 : Closed state14548 := by
  apply closeTree state14548 [] cert14548
  · simp
  · decide
def state14571 := stateFrom [26, 5, 2, 0] 1627390220 203425888
def cert14571 : SearchTree := .node [(7, .node []), (18, .node [])]
theorem tree14571 : Closed state14571 := by
  apply closeTree state14571 [] cert14571
  · simp
  · decide
def state14596 := stateFrom [27, 5, 2, 0] 1644167308 138413088
def cert14596 : SearchTree := .node [(12, .node [])]
theorem tree14596 : Closed state14596 := by
  apply closeTree state14596 [] cert14596
  · simp
  · decide
def state14615 := stateFrom [28, 5, 2, 0] 1677721676 411042352
def cert14615 : SearchTree := .node [(11, .node []), (22, .node [])]
theorem tree14615 : Closed state14615 := by
  apply closeTree state14615 [] cert14615
  · simp
  · decide
def state14687 := stateFrom [31, 5, 2, 0] 1610612748 2348810338
def cert14687 : SearchTree := .node [(1, .node []), (7, .node []), (8, .node []), (9, .node []), (14, .node []), (18, .node []), (27, .node []), (28, .node [])]
theorem tree14687 : Closed state14687 := by
  apply closeTree state14687 [] cert14687
  · simp
  · decide
def state14688 := stateFrom [5, 2, 0] 1610612748 134217760
def cert14688 : SearchTree := .node [(6, .node [(8, .node []), (9, .node [])]), (9, .hole 0), (10, .hole 1), (11, .hole 2), (12, .node [(8, .node []), (15, .node []), (27, .node [])]), (13, .hole 3), (14, .hole 4), (15, .hole 5), (16, .hole 6), (18, .hole 7), (19, .hole 8), (20, .hole 9), (21, .hole 10), (22, .hole 11), (23, .hole 12), (24, .hole 13), (25, .hole 14), (26, .hole 15), (27, .hole 16), (28, .hole 17), (31, .hole 18)]
theorem tree14688 : Closed state14688 := by
  apply closeTree state14688 [state14054, state14098, state14133, state14175, state14200, state14224, state14243, state14289, state14346, state14376, state14439, state14458, state14488, state14519, state14548, state14571, state14596, state14615, state14687] cert14688
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree14054
    · exact tree14098
    · exact tree14133
    · exact tree14175
    · exact tree14200
    · exact tree14224
    · exact tree14243
    · exact tree14289
    · exact tree14346
    · exact tree14376
    · exact tree14439
    · exact tree14458
    · exact tree14488
    · exact tree14519
    · exact tree14548
    · exact tree14571
    · exact tree14596
    · exact tree14615
    · exact tree14687
  · decide
def state14782 := stateFrom [13, 9, 6, 2, 0] 1375731860 615000648
def cert14782 : SearchTree := .node []
theorem tree14782 : Closed state14782 := by
  apply closeTree state14782 [] cert14782
  · simp
  · decide
def state14792 := stateFrom [9, 6, 2, 0] 1375731860 612368968
def cert14792 : SearchTree := .node [(5, .node []), (8, .node [(10, .node [])]), (10, .node []), (11, .node [(13, .node [(25, .node [(23, .node [])])])]), (13, .hole 0)]
theorem tree14792 : Closed state14792 := by
  apply closeTree state14792 [state14782] cert14792
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree14782
  · decide
def state14835 := stateFrom [11, 6, 2, 0] 1350566420 203425888
def cert14835 : SearchTree := .node [(7, .node []), (8, .node []), (10, .node []), (13, .node [(15, .node [])]), (15, .node []), (29, .node [])]
theorem tree14835 : Closed state14835 := by
  apply closeTree state14835 [] cert14835
  · simp
  · decide
def state14866 := stateFrom [12, 6, 2, 0] 1346372628 68161600
def cert14866 : SearchTree := .node [(8, .node []), (9, .node []), (14, .node [(16, .node [])]), (16, .node [])]
theorem tree14866 : Closed state14866 := by
  apply closeTree state14866 [] cert14866
  · simp
  · decide
def state14899 := stateFrom [13, 6, 2, 0] 1344276500 101195968
def cert14899 : SearchTree := .node [(15, .node [(17, .node [])]), (17, .node []), (27, .node [])]
theorem tree14899 : Closed state14899 := by
  apply closeTree state14899 [] cert14899
  · simp
  · decide
def state14945 := stateFrom [14, 6, 2, 0] 1343229972 84164928
def cert14945 : SearchTree := .node [(10, .node [(26, .node [(20, .node [])])]), (16, .node [(18, .node []), (26, .node [])]), (18, .node []), (26, .node [])]
theorem tree14945 : Closed state14945 := by
  apply closeTree state14945 [] cert14945
  · simp
  · decide
def state14976 := stateFrom [15, 6, 2, 0] 1342709780 75661888
def cert14976 : SearchTree := .node [(8, .node []), (11, .node []), (17, .node [])]
theorem tree14976 : Closed state14976 := by
  apply closeTree state14976 [] cert14976
  · simp
  · decide
def state14983 := stateFrom [16, 6, 2, 0] 1342455828 71369792
def cert14983 : SearchTree := .node []
theorem tree14983 : Closed state14983 := by
  apply closeTree state14983 [] cert14983
  · simp
  · decide
end E34C.Sorted32
