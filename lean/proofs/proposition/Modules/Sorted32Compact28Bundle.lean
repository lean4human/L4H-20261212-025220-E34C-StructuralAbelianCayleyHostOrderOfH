import Sorted32Compact26Bundle

namespace E34C.Sorted32
set_option maxRecDepth 10000
def state17752 := stateFrom [27, 13, 2, 0] 1109395588 135028768
def cert17752 : SearchTree := .node [(6, .node [(29, .node [(7, .node [])])]), (20, .node [(29, .node [(7, .node [(14, .node [])])])]), (29, .node [])]
theorem tree17752 : Closed state17752 := by
  apply closeTree state17752 [] cert17752
  · simp
  · decide
def state17777 := stateFrom [28, 13, 2, 0] 1142949956 269131792
def cert17777 : SearchTree := .node [(7, .node []), (19, .node [])]
theorem tree17777 : Closed state17777 := by
  apply closeTree state17777 [] cert17777
  · simp
  · decide
def state17832 := stateFrom [24, 29, 13, 2, 0] 1210058788 558441736
def cert17832 : SearchTree := .node []
theorem tree17832 : Closed state17832 := by
  apply closeTree state17832 [] cert17832
  · simp
  · decide
def state17835 := stateFrom [31, 29, 13, 2, 0] 1210337316 2684952586
def cert17835 : SearchTree := .node []
theorem tree17835 : Closed state17835 := by
  apply closeTree state17835 [] cert17835
  · simp
  · decide
def state17836 := stateFrom [29, 13, 2, 0] 1210058788 537468936
def cert17836 : SearchTree := .node [(6, .node []), (8, .node []), (15, .node []), (18, .node [(20, .node [])]), (20, .node [(22, .node [])]), (22, .node []), (24, .hole 0), (31, .hole 1)]
theorem tree17836 : Closed state17836 := by
  apply closeTree state17836 [state17832, state17835] cert17836
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree17832
    · exact tree17835
  · decide
def state17864 := stateFrom [31, 13, 2, 0] 1612711948 2148294658
def cert17864 : SearchTree := .node [(10, .node []), (15, .node []), (16, .node []), (22, .node [])]
theorem tree17864 : Closed state17864 := by
  apply closeTree state17864 [] cert17864
  · simp
  · decide
def state17865 := stateFrom [13, 2, 0] 1075841028 532480
def cert17865 : SearchTree := .node [(14, .hole 0), (16, .node [(15, .node []), (27, .node []), (31, .node [])]), (18, .hole 1), (19, .node [(8, .node []), (24, .node []), (28, .node [])]), (20, .hole 2), (22, .hole 3), (23, .hole 4), (25, .hole 5), (26, .hole 6), (27, .hole 7), (28, .hole 8), (29, .hole 9), (31, .hole 10)]
theorem tree17865 : Closed state17865 := by
  apply closeTree state17865 [state17419, state17468, state17518, state17545, state17641, state17679, state17713, state17752, state17777, state17836, state17864] cert17865
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree17419
    · exact tree17468
    · exact tree17518
    · exact tree17545
    · exact tree17641
    · exact tree17679
    · exact tree17713
    · exact tree17752
    · exact tree17777
    · exact tree17836
    · exact tree17864
  · decide
def state17953 := stateFrom [18, 22, 14, 2, 0] 1343229972 21316864
def cert17953 : SearchTree := .node []
theorem tree17953 : Closed state17953 := by
  apply closeTree state17953 [] cert17953
  · simp
  · decide
def state17954 := stateFrom [26, 22, 14, 2, 0] 1343229972 88360256
def cert17954 : SearchTree := .node []
theorem tree17954 : Closed state17954 := by
  apply closeTree state17954 [] cert17954
  · simp
  · decide
def state17955 := stateFrom [22, 14, 2, 0] 1074794500 21251328
def cert17955 : SearchTree := .node [(1, .node []), (3, .node []), (10, .node [(16, .node []), (26, .node [])]), (13, .node []), (16, .node [(18, .node [])]), (18, .hole 0), (26, .hole 1)]
theorem tree17955 : Closed state17955 := by
  apply closeTree state17955 [state17953, state17954] cert17955
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree17953
    · exact tree17954
  · decide
def state17969 := stateFrom [14, 2, 0] 1074794500 278528
def cert17969 : SearchTree := .node [(15, .node [(3, .node []), (27, .node [])]), (18, .node [(6, .node [])]), (22, .hole 0), (28, .node [(5, .node []), (16, .node [])])]
theorem tree17969 : Closed state17969 := by
  apply closeTree state17969 [state17955] cert17969
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree17955
  · decide
def state18030 := stateFrom [18, 15, 2, 0] 1074339844 537313288
def cert18030 : SearchTree := .node [(5, .node []), (7, .node []), (17, .node []), (20, .node []), (23, .node []), (28, .node []), (31, .node [])]
theorem tree18030 : Closed state18030 := by
  apply closeTree state18030 [] cert18030
  · simp
  · decide
def state18107 := stateFrom [21, 15, 2, 0] 1074274308 69371968
def cert18107 : SearchTree := .node [(8, .node []), (11, .node []), (14, .node []), (17, .node []), (18, .node []), (23, .node []), (25, .node []), (28, .node [])]
theorem tree18107 : Closed state18107 := by
  apply closeTree state18107 [] cert18107
  · simp
  · decide
def state18129 := stateFrom [22, 15, 2, 0] 1075326980 37913728
def cert18129 : SearchTree := .node [(3, .node []), (17, .node [])]
theorem tree18129 : Closed state18129 := by
  apply closeTree state18129 [] cert18129
  · simp
  · decide
def state18162 := stateFrom [23, 15, 2, 0] 1076373508 25330432
def cert18162 : SearchTree := .node [(10, .node []), (17, .node []), (25, .node []), (26, .node []), (28, .node [])]
theorem tree18162 : Closed state18162 := by
  apply closeTree state18162 [] cert18162
  · simp
  · decide
def state18182 := stateFrom [24, 15, 2, 0] 1078469636 25330432
def cert18182 : SearchTree := .node [(5, .node []), (26, .node [])]
theorem tree18182 : Closed state18182 := by
  apply closeTree state18182 [] cert18182
  · simp
  · decide
def state18234 := stateFrom [26, 15, 2, 0] 1091051780 69371968
def cert18234 : SearchTree := .node [(7, .node []), (17, .node []), (18, .node []), (23, .node []), (28, .node [])]
theorem tree18234 : Closed state18234 := by
  apply closeTree state18234 [] cert18234
  · simp
  · decide
def state18258 := stateFrom [27, 15, 2, 0] 1107828868 135434272
def cert18258 : SearchTree := .node [(8, .node []), (28, .node [])]
theorem tree18258 : Closed state18258 := by
  apply closeTree state18258 [] cert18258
  · simp
  · decide
def state18284 := stateFrom [29, 15, 2, 0] 1208492068 537313288
def cert18284 : SearchTree := .node [(10, .node []), (16, .node []), (22, .node []), (31, .node [])]
theorem tree18284 : Closed state18284 := by
  apply closeTree state18284 [] cert18284
  · simp
  · decide
def state18334 := stateFrom [31, 15, 2, 0] 1611145228 2147713026
def cert18334 : SearchTree := .node [(1, .node []), (12, .node []), (17, .node []), (18, .node []), (28, .node [])]
theorem tree18334 : Closed state18334 := by
  apply closeTree state18334 [] cert18334
  · simp
  · decide
def state18335 := stateFrom [15, 2, 0] 1074274308 163840
def cert18335 : SearchTree := .node [(16, .node [(3, .node []), (28, .node []), (29, .node [])]), (18, .hole 0), (20, .node [(1, .node [])]), (21, .hole 1), (22, .hole 2), (23, .hole 3), (24, .hole 4), (25, .node [(6, .node [])]), (26, .hole 5), (27, .hole 6), (29, .hole 7), (31, .hole 8)]
theorem tree18335 : Closed state18335 := by
  apply closeTree state18335 [state18030, state18107, state18129, state18162, state18182, state18234, state18258, state18284, state18334] cert18335
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree18030
    · exact tree18107
    · exact tree18129
    · exact tree18162
    · exact tree18182
    · exact tree18234
    · exact tree18258
    · exact tree18284
    · exact tree18334
  · decide
def state18370 := stateFrom [20, 16, 2, 0] 1074020356 269553680
def cert18370 : SearchTree := .node [(1, .node [(3, .node [(13, .node [(28, .node [])])])]), (3, .node []), (6, .node []), (7, .node []), (22, .node [])]
theorem tree18370 : Closed state18370 := by
  apply closeTree state18370 [] cert18370
  · simp
  · decide
def state18421 := stateFrom [28, 16, 2, 0] 1141129284 269553680
def cert18421 : SearchTree := .node [(10, .node []), (22, .node [])]
theorem tree18421 : Closed state18421 := by
  apply closeTree state18421 [] cert18421
  · simp
  · decide
end E34C.Sorted32

namespace E34C.Sorted32
set_option maxRecDepth 10000
def state18422 := stateFrom [16, 2, 0] 1074020356 65536
def cert18422 : SearchTree := .node [(20, .hole 0), (22, .node []), (24, .node [(6, .node [(26, .node [])]), (26, .node [])]), (26, .node [(12, .node []), (28, .node [])]), (28, .hole 1)]
theorem tree18422 : Closed state18422 := by
  apply closeTree state18422 [state18370, state18421] cert18422
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree18370
    · exact tree18421
  · decide
def state18473 := stateFrom [28, 18, 2, 0] 1140916292 272909328
def cert18473 : SearchTree := .node [(7, .node []), (12, .node [(20, .node [])]), (20, .node [])]
theorem tree18473 : Closed state18473 := by
  apply closeTree state18473 [] cert18473
  · simp
  · decide
def state18474 := stateFrom [18, 2, 0] 1073807364 278528
def cert18474 : SearchTree := .node [(22, .node [(6, .node []), (24, .node [])]), (24, .node [(8, .node []), (14, .node []), (20, .node [])]), (28, .hole 0)]
theorem tree18474 : Closed state18474 := by
  apply closeTree state18474 [state18473] cert18474
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree18473
  · decide
def state18517 := stateFrom [28, 20, 2, 0] 1141129284 286265616
def cert18517 : SearchTree := .node [(22, .node [])]
theorem tree18517 : Closed state18517 := by
  apply closeTree state18517 [] cert18517
  · simp
  · decide
def state18518 := stateFrom [20, 2, 0] 1074020356 1052672
def cert18518 : SearchTree := .node [(24, .node [(6, .node [])]), (26, .node [(12, .node [(28, .node [])]), (22, .node []), (28, .node [])]), (28, .hole 0)]
theorem tree18518 : Closed state18518 := by
  apply closeTree state18518 [state18517] cert18518
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree18517
  · decide
def state18542 := stateFrom [2, 0] 1073741828 0
def cert18542 : SearchTree := .node [(3, .hole 0), (4, .hole 1), (5, .hole 2), (6, .hole 3), (7, .hole 4), (8, .hole 5), (9, .hole 6), (10, .hole 7), (11, .hole 8), (12, .hole 9), (13, .hole 10), (14, .hole 11), (15, .hole 12), (16, .hole 13), (18, .hole 14), (20, .hole 15), (22, .node [(26, .node [(6, .node [])])]), (24, .node [(28, .node [(18, .node [])])]), (26, .node []), (28, .node [])]
theorem tree18542 : Closed state18542 := by
  apply closeTree state18542 [state12991, state13974, state14688, state15086, state15740, state15993, state16474, state16655, state17170, state17382, state17865, state17969, state18335, state18422, state18474, state18518] cert18542
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree12991
    · exact tree13974
    · exact tree14688
    · exact tree15086
    · exact tree15740
    · exact tree15993
    · exact tree16474
    · exact tree16655
    · exact tree17170
    · exact tree17382
    · exact tree17865
    · exact tree17969
    · exact tree18335
    · exact tree18422
    · exact tree18474
    · exact tree18518
  · decide
def state18653 := stateFrom [20, 7, 1, 4, 0] 805838872 2249265346
def cert18653 : SearchTree := .node []
theorem tree18653 : Closed state18653 := by
  apply closeTree state18653 [] cert18653
  · simp
  · decide
def state18658 := stateFrom [22, 7, 1, 4, 0] 807569432 2252620994
def cert18658 : SearchTree := .node []
theorem tree18658 : Closed state18658 := by
  apply closeTree state18658 [] cert18658
  · simp
  · decide
def state18661 := stateFrom [23, 7, 1, 4, 0] 809567256 2257068738
def cert18661 : SearchTree := .node []
theorem tree18661 : Closed state18661 := by
  apply closeTree state18661 [] cert18661
  · simp
  · decide
def state18664 := stateFrom [25, 7, 1, 4, 0] 822362392 2250246338
def cert18664 : SearchTree := .node []
theorem tree18664 : Closed state18664 := by
  apply closeTree state18664 [] cert18664
  · simp
  · decide
def state18665 := stateFrom [30, 7, 1, 4, 0] 813695512 3321888966
def cert18665 : SearchTree := .node []
theorem tree18665 : Closed state18665 := by
  apply closeTree state18665 [] cert18665
  · simp
  · decide
def state18666 := stateFrom [31, 7, 1, 4, 0] 1895825692 2382364898
def cert18666 : SearchTree := .node []
theorem tree18666 : Closed state18666 := by
  apply closeTree state18666 [] cert18666
  · simp
  · decide
def state18667 := stateFrom [7, 1, 4, 0] 805306392 2248147138
def cert18667 : SearchTree := .node [(5, .node [(9, .node [])]), (9, .node []), (10, .node []), (11, .node []), (15, .node []), (17, .node []), (18, .node []), (20, .hole 0), (22, .hole 1), (23, .hole 2), (25, .hole 3), (30, .hole 4), (31, .hole 5)]
theorem tree18667 : Closed state18667 := by
  apply closeTree state18667 [state18653, state18658, state18661, state18664, state18665, state18666] cert18667
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree18653
    · exact tree18658
    · exact tree18661
    · exact tree18664
    · exact tree18665
    · exact tree18666
  · decide
def state18723 := stateFrom [24, 8, 1, 4, 0] 813761048 2198868354
def cert18723 : SearchTree := .node []
theorem tree18723 : Closed state18723 := by
  apply closeTree state18723 [] cert18723
  · simp
  · decide
def state18725 := stateFrom [30, 8, 1, 4, 0] 809501720 3338666438
def cert18725 : SearchTree := .node []
theorem tree18725 : Closed state18725 := by
  apply closeTree state18725 [] cert18725
  · simp
  · decide
def state18726 := stateFrom [31, 8, 1, 4, 0] 1887437340 2332033442
def cert18726 : SearchTree := .node []
theorem tree18726 : Closed state18726 := by
  apply closeTree state18726 [] cert18726
  · simp
  · decide
def state18727 := stateFrom [8, 1, 4, 0] 805306392 2197815682
def cert18727 : SearchTree := .node [(5, .node [(19, .node [(14, .node [])])]), (10, .node []), (11, .node []), (12, .node []), (18, .node []), (19, .node []), (24, .hole 0), (30, .hole 1), (31, .hole 2)]
theorem tree18727 : Closed state18727 := by
  apply closeTree state18727 [state18723, state18725, state18726] cert18727
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree18723
    · exact tree18725
    · exact tree18726
  · decide
def state18767 := stateFrom [10, 1, 4, 0] 872415320 2160068098
def cert18767 : SearchTree := .node [(14, .node []), (17, .node [])]
theorem tree18767 : Closed state18767 := by
  apply closeTree state18767 [] cert18767
  · simp
  · decide
def state18812 := stateFrom [11, 1, 4, 0] 838860952 2153778178
def cert18812 : SearchTree := .node [(5, .node []), (6, .node []), (15, .node []), (18, .node []), (26, .node []), (30, .node [])]
theorem tree18812 : Closed state18812 := by
  apply closeTree state18812 [] cert18812
  · simp
  · decide
def state18861 := stateFrom [12, 1, 4, 0] 822083864 2150635522
def cert18861 : SearchTree := .node [(5, .node [(9, .node [])]), (9, .node []), (15, .node []), (16, .node []), (20, .node [])]
theorem tree18861 : Closed state18861 := by
  apply closeTree state18861 [] cert18861
  · simp
  · decide
def state18891 := stateFrom [13, 1, 4, 0] 813695512 2149068802
def cert18891 : SearchTree := .node [(5, .node []), (10, .node []), (17, .node [])]
theorem tree18891 : Closed state18891 := by
  apply closeTree state18891 [] cert18891
  · simp
  · decide
def state18915 := stateFrom [14, 1, 4, 0] 809501720 2148294658
def cert18915 : SearchTree := .node [(5, .node []), (11, .node []), (17, .node []), (30, .node [])]
theorem tree18915 : Closed state18915 := by
  apply closeTree state18915 [] cert18915
  · simp
  · decide
def state18953 := stateFrom [28, 26, 22, 15, 1, 4, 0] 840960152 3444499814
def cert18953 : SearchTree := .node [(24, .node [])]
theorem tree18953 : Closed state18953 := by
  apply closeTree state18953 [] cert18953
  · simp
  · decide
def state18954 := stateFrom [26, 22, 15, 1, 4, 0] 840960152 2219230274
def cert18954 : SearchTree := .node [(3, .node [(10, .node []), (14, .node []), (31, .node [])]), (21, .node [(10, .node []), (14, .node []), (17, .node [])]), (28, .hole 0)]
theorem tree18954 : Closed state18954 := by
  apply closeTree state18954 [state18953] cert18954
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree18953
  · decide
def state18956 := stateFrom [22, 15, 1, 4, 0] 840960152 2152121346
def cert18956 : SearchTree := .node [(26, .hole 0)]
theorem tree18956 : Closed state18956 := by
  apply closeTree state18956 [state18954] cert18956
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree18954
  · decide
def state18962 := stateFrom [15, 1, 4, 0] 807405592 2147926018
def cert18962 : SearchTree := .node [(12, .node []), (22, .hole 0), (26, .node [])]
theorem tree18962 : Closed state18962 := by
  apply closeTree state18962 [state18956] cert18962
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree18956
  · decide
def state18985 := stateFrom [16, 1, 4, 0] 806359064 2147713026
def cert18985 : SearchTree := .node [(13, .node []), (19, .node [])]
theorem tree18985 : Closed state18985 := by
  apply closeTree state18985 [] cert18985
  · simp
  · decide
def state19037 := stateFrom [17, 1, 4, 0] 805838872 2147713026
def cert19037 : SearchTree := .node [(5, .node []), (9, .node []), (14, .node []), (20, .node []), (21, .node []), (25, .node []), (30, .node [])]
theorem tree19037 : Closed state19037 := by
  apply closeTree state19037 [] cert19037
  · simp
  · decide
def state19066 := stateFrom [19, 1, 4, 0] 805470232 2148294658
def cert19066 : SearchTree := .node [(16, .node []), (22, .node [(26, .node [])]), (26, .node [])]
theorem tree19066 : Closed state19066 := by
  apply closeTree state19066 [] cert19066
  · simp
  · decide
end E34C.Sorted32
