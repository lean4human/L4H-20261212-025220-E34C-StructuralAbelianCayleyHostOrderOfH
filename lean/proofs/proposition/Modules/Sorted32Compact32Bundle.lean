import Sorted32Compact30Bundle

namespace E34C.Sorted32
set_option maxRecDepth 10000
def state20519 := stateFrom [15, 5, 4, 0] 2418018322 138576928
def cert20519 : SearchTree := .node [(9, .node []), (14, .node []), (16, .node []), (19, .node []), (26, .node [])]
theorem tree20519 : Closed state20519 := by
  apply closeTree state20519 [] cert20519
  · simp
  · decide
def state20544 := stateFrom [16, 5, 4, 0] 2416971794 136382496
def cert20544 : SearchTree := .node [(15, .node []), (17, .node [])]
theorem tree20544 : Closed state20544 := by
  apply closeTree state20544 [] cert20544
  · simp
  · decide
def state20569 := stateFrom [17, 5, 4, 0] 2416451602 135434272
def cert20569 : SearchTree := .node [(9, .node []), (18, .node []), (21, .node [])]
theorem tree20569 : Closed state20569 := by
  apply closeTree state20569 [] cert20569
  · simp
  · decide
def state20600 := stateFrom [19, 5, 4, 0] 2416082962 135028768
def cert20600 : SearchTree := .node [(2, .node []), (20, .node []), (22, .node [])]
theorem tree20600 : Closed state20600 := by
  apply closeTree state20600 [] cert20600
  · simp
  · decide
def state20650 := stateFrom [20, 5, 4, 0] 2415984658 135434272
def cert20650 : SearchTree := .node [(2, .node []), (6, .node []), (9, .node []), (18, .node []), (19, .node []), (21, .node []), (24, .node []), (29, .node [])]
theorem tree20650 : Closed state20650 := by
  apply closeTree state20650 [] cert20650
  · simp
  · decide
def state20698 := stateFrom [21, 5, 4, 0] 2416082962 136382496
def cert20698 : SearchTree := .node [(6, .node []), (9, .node []), (13, .node []), (20, .node []), (22, .node []), (25, .node []), (29, .node [])]
theorem tree20698 : Closed state20698 := by
  apply closeTree state20698 [] cert20698
  · simp
  · decide
def state20731 := stateFrom [22, 5, 4, 0] 2416197650 138576928
def cert20731 : SearchTree := .node [(6, .node []), (9, .node []), (19, .node []), (21, .node []), (23, .node []), (26, .node [])]
theorem tree20731 : Closed state20731 := by
  apply closeTree state20731 [] cert20731
  · simp
  · decide
def state20756 := stateFrom [23, 5, 4, 0] 2416451602 142885408
def cert20756 : SearchTree := .node [(22, .node []), (24, .node []), (27, .node [])]
theorem tree20756 : Closed state20756 := by
  apply closeTree state20756 [] cert20756
  · simp
  · decide
def state20776 := stateFrom [24, 5, 4, 0] 2416971794 151527712
def cert20776 : SearchTree := .node [(21, .node []), (23, .node []), (25, .node [])]
theorem tree20776 : Closed state20776 := by
  apply closeTree state20776 [] cert20776
  · simp
  · decide
def state20796 := stateFrom [25, 5, 4, 0] 2418018322 168824992
def cert20796 : SearchTree := .node [(9, .node []), (26, .node []), (29, .node [])]
theorem tree20796 : Closed state20796 := by
  apply closeTree state20796 [] cert20796
  · simp
  · decide
def state20811 := stateFrom [26, 5, 4, 0] 2420114450 203425888
def cert20811 : SearchTree := .node [(27, .node [])]
theorem tree20811 : Closed state20811 := by
  apply closeTree state20811 [] cert20811
  · simp
  · decide
def state20849 := stateFrom [27, 5, 4, 0] 2424308242 138413088
def cert20849 : SearchTree := .node [(14, .node [(18, .node [])]), (18, .node []), (26, .node [])]
theorem tree20849 : Closed state20849 := by
  apply closeTree state20849 [] cert20849
  · simp
  · decide
def state20864 := stateFrom [29, 5, 4, 0] 2449473682 687866152
def cert20864 : SearchTree := .node [(30, .node [])]
theorem tree20864 : Closed state20864 := by
  apply closeTree state20864 [] cert20864
  · simp
  · decide
def state20896 := stateFrom [30, 5, 4, 0] 2483028050 1241514148
def cert20896 : SearchTree := .node [(2, .node []), (9, .node []), (24, .node [])]
theorem tree20896 : Closed state20896 := by
  apply closeTree state20896 [] cert20896
  · simp
  · decide
def state20897 := stateFrom [5, 4, 0] 2415919122 134217760
def cert20897 : SearchTree := .node [(7, .node [(6, .node []), (11, .node [])]), (8, .hole 0), (10, .hole 1), (11, .node [(9, .node [(12, .node [(31, .node [])])]), (12, .node [])]), (12, .hole 2), (13, .hole 3), (14, .hole 4), (15, .hole 5), (16, .hole 6), (17, .hole 7), (19, .hole 8), (20, .hole 9), (21, .hole 10), (22, .hole 11), (23, .hole 12), (24, .hole 13), (25, .hole 14), (26, .hole 15), (27, .hole 16), (29, .hole 17), (30, .hole 18)]
theorem tree20897 : Closed state20897 := by
  apply closeTree state20897 [state20321, state20370, state20441, state20460, state20487, state20519, state20544, state20569, state20600, state20650, state20698, state20731, state20756, state20776, state20796, state20811, state20849, state20864, state20896] cert20897
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree20321
    · exact tree20370
    · exact tree20441
    · exact tree20460
    · exact tree20487
    · exact tree20519
    · exact tree20544
    · exact tree20569
    · exact tree20600
    · exact tree20650
    · exact tree20698
    · exact tree20731
    · exact tree20756
    · exact tree20776
    · exact tree20796
    · exact tree20811
    · exact tree20849
    · exact tree20864
    · exact tree20896
  · decide
def state20968 := stateFrom [11, 7, 9, 6, 4, 0] 3623878710 648022728
def cert20968 : SearchTree := .node [(27, .node [(29, .node [])]), (28, .node [(29, .node [])]), (30, .node [(26, .node [(29, .node [])]), (29, .node [])])]
theorem tree20968 : Closed state20968 := by
  apply closeTree state20968 [] cert20968
  · simp
  · decide
def state20976 := stateFrom [7, 9, 6, 4, 0] 3623878710 645923528
def cert20976 : SearchTree := .node [(11, .hole 0)]
theorem tree20976 : Closed state20976 := by
  apply closeTree state20976 [state20968] cert20976
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree20968
  · decide
def state20997 := stateFrom [11, 10, 9, 6, 4, 0] 3623878710 652218056
def cert20997 : SearchTree := .node [(27, .node [(29, .node [])]), (28, .node [(29, .node [])]), (30, .node [(26, .node [(29, .node [])]), (29, .node [])])]
theorem tree20997 : Closed state20997 := by
  apply closeTree state20997 [] cert20997
  · simp
  · decide
def state21004 := stateFrom [10, 9, 6, 4, 0] 3623878710 616564296
def cert21004 : SearchTree := .node [(11, .hole 0)]
theorem tree21004 : Closed state21004 := by
  apply closeTree state21004 [state20997] cert21004
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree20997
  · decide
def state21027 := stateFrom [9, 6, 4, 0] 1476395060 612368968
def cert21027 : SearchTree := .node [(1, .node []), (7, .hole 0), (10, .hole 1), (11, .node []), (13, .node []), (14, .node [])]
theorem tree21027 : Closed state21027 := by
  apply closeTree state21027 [state20976, state21004] cert21027
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree20976
    · exact tree21004
  · decide
def state21062 := stateFrom [11, 6, 4, 0] 1375731860 203425888
def cert21062 : SearchTree := .node [(9, .node [(10, .node [])]), (10, .node []), (13, .node []), (15, .node []), (20, .node [])]
theorem tree21062 : Closed state21062 := by
  apply closeTree state21062 [] cert21062
  · simp
  · decide
def state21117 := stateFrom [10, 12, 6, 4, 0] 1358954772 72356928
def cert21117 : SearchTree := .node [(14, .node [(1, .node [(29, .node [])]), (17, .node [(13, .node [])]), (24, .node [(26, .node [])])])]
theorem tree21117 : Closed state21117 := by
  apply closeTree state21117 [] cert21117
  · simp
  · decide
def state21140 := stateFrom [12, 6, 4, 0] 1358954772 68161600
def cert21140 : SearchTree := .node [(7, .node []), (9, .node []), (10, .hole 0), (14, .node []), (16, .node [(20, .node [])]), (20, .node [])]
theorem tree21140 : Closed state21140 := by
  apply closeTree state21140 [state21117] cert21140
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree21117
  · decide
end E34C.Sorted32

namespace E34C.Sorted32
set_option maxRecDepth 10000
def state21168 := stateFrom [13, 6, 4, 0] 1350566420 101195968
def cert21168 : SearchTree := .node [(10, .node []), (11, .node []), (15, .node []), (17, .node []), (22, .node []), (29, .node [])]
theorem tree21168 : Closed state21168 := by
  apply closeTree state21168 [] cert21168
  · simp
  · decide
def state21220 := stateFrom [15, 6, 4, 0] 1344276500 75661888
def cert21220 : SearchTree := .node [(10, .node []), (13, .node [(17, .node [(30, .node [(23, .node [])])])]), (17, .node [])]
theorem tree21220 : Closed state21220 := by
  apply closeTree state21220 [] cert21220
  · simp
  · decide
def state21241 := stateFrom [16, 6, 4, 0] 1343229972 71369792
def cert21241 : SearchTree := .node [(14, .node [(18, .node [])]), (18, .node [])]
theorem tree21241 : Closed state21241 := by
  apply closeTree state21241 [] cert21241
  · simp
  · decide
def state21251 := stateFrom [20, 6, 4, 0] 1342242836 68440128
def cert21251 : SearchTree := .node [(13, .node []), (22, .node [])]
theorem tree21251 : Closed state21251 := by
  apply closeTree state21251 [] cert21251
  · simp
  · decide
def state21289 := stateFrom [25, 24, 20, 22, 6, 4, 0] 1376010388 2910403946
def cert21289 : SearchTree := .node [(21, .node [])]
theorem tree21289 : Closed state21289 := by
  apply closeTree state21289 [] cert21289
  · simp
  · decide
def state21304 := stateFrom [30, 24, 20, 22, 6, 4, 0] 1342455828 89199936
def cert21304 : SearchTree := .node [(12, .node [])]
theorem tree21304 : Closed state21304 := by
  apply closeTree state21304 [] cert21304
  · simp
  · decide
def state21306 := stateFrom [24, 20, 22, 6, 4, 0] 1342455828 89199936
def cert21306 : SearchTree := .node [(1, .node [(29, .node [])]), (9, .node [(5, .node [])]), (14, .node [(12, .node [])]), (17, .node [(13, .node [])]), (25, .hole 0), (30, .hole 1)]
theorem tree21306 : Closed state21306 := by
  apply closeTree state21306 [state21289, state21304] cert21306
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree21289
    · exact tree21304
  · decide
def state21307 := stateFrom [20, 22, 6, 4, 0] 1342455828 72422464
def cert21307 : SearchTree := .node [(24, .hole 0)]
theorem tree21307 : Closed state21307 := by
  apply closeTree state21307 [state21306] cert21307
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree21306
  · decide
def state21310 := stateFrom [22, 6, 4, 0] 1342455828 71369792
def cert21310 : SearchTree := .node [(10, .node []), (20, .hole 0), (24, .node []), (26, .node [])]
theorem tree21310 : Closed state21310 := by
  apply closeTree state21310 [state21307] cert21310
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree21307
  · decide
def state21330 := stateFrom [24, 6, 4, 0] 1343229972 84164928
def cert21330 : SearchTree := .node [(22, .node [(26, .node [])]), (26, .node [])]
theorem tree21330 : Closed state21330 := by
  apply closeTree state21330 [] cert21330
  · simp
  · decide
def state21337 := stateFrom [26, 6, 4, 0] 1346372628 68161600
def cert21337 : SearchTree := .node [(16, .node []), (24, .node [])]
theorem tree21337 : Closed state21337 := by
  apply closeTree state21337 [] cert21337
  · simp
  · decide
def state21338 := stateFrom [6, 4, 0] 1342177300 67108928
def cert21338 : SearchTree := .node [(7, .node [(9, .node []), (10, .node []), (11, .node [])]), (9, .hole 0), (11, .hole 1), (12, .hole 2), (13, .hole 3), (14, .node [(16, .node []), (18, .node [])]), (15, .hole 4), (16, .hole 5), (20, .hole 6), (22, .hole 7), (24, .hole 8), (26, .hole 9)]
theorem tree21338 : Closed state21338 := by
  apply closeTree state21338 [state21027, state21062, state21140, state21168, state21220, state21241, state21251, state21310, state21330, state21337] cert21338
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree21027
    · exact tree21062
    · exact tree21140
    · exact tree21168
    · exact tree21220
    · exact tree21241
    · exact tree21251
    · exact tree21310
    · exact tree21330
    · exact tree21337
  · decide
def state21391 := stateFrom [10, 8, 7, 4, 0] 1879048220 2269119938
def cert21391 : SearchTree := .node [(12, .node [(29, .node []), (30, .node [])])]
theorem tree21391 : Closed state21391 := by
  apply closeTree state21391 [] cert21391
  · simp
  · decide
def state21408 := stateFrom [11, 8, 7, 4, 0] 805306392 2199914882
def cert21408 : SearchTree := .node [(25, .node [])]
theorem tree21408 : Closed state21408 := by
  apply closeTree state21408 [] cert21408
  · simp
  · decide
def state21422 := stateFrom [18, 8, 7, 4, 0] 811600920 2198094210
def cert21422 : SearchTree := .node []
theorem tree21422 : Closed state21422 := by
  apply closeTree state21422 [] cert21422
  · simp
  · decide
def state21427 := stateFrom [24, 8, 7, 4, 0] 805535768 2198868354
def cert21427 : SearchTree := .node []
theorem tree21427 : Closed state21427 := by
  apply closeTree state21427 [] cert21427
  · simp
  · decide
def state21430 := stateFrom [25, 8, 7, 4, 0] 805748760 2199914882
def cert21430 : SearchTree := .node []
theorem tree21430 : Closed state21430 := by
  apply closeTree state21430 [] cert21430
  · simp
  · decide
def state21434 := stateFrom [8, 7, 4, 0] 805306392 2197815682
def cert21434 : SearchTree := .node [(2, .node []), (5, .node [(11, .node [(28, .node []), (29, .node [(23, .node []), (27, .node [])])])]), (10, .hole 0), (11, .hole 1), (12, .node []), (18, .hole 2), (24, .hole 3), (25, .hole 4)]
theorem tree21434 : Closed state21434 := by
  apply closeTree state21434 [state21391, state21408, state21422, state21427, state21430] cert21434
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree21391
    · exact tree21408
    · exact tree21422
    · exact tree21427
    · exact tree21430
  · decide
def state21456 := stateFrom [29, 10, 6, 9, 7, 4, 0] 3087007802 1188574916
def cert21456 : SearchTree := .node [(25, .node []), (26, .node []), (30, .node [])]
theorem tree21456 : Closed state21456 := by
  apply closeTree state21456 [] cert21456
  · simp
  · decide
def state21457 := stateFrom [10, 6, 9, 7, 4, 0] 3087007802 1186989764
def cert21457 : SearchTree := .node [(27, .node [(23, .node []), (26, .node []), (30, .node [])]), (28, .node [(24, .node [])]), (29, .hole 0)]
theorem tree21457 : Closed state21457 := by
  apply closeTree state21457 [state21456] cert21457
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree21456
  · decide
def state21465 := stateFrom [6, 9, 7, 4, 0] 3087007802 1182794436
def cert21465 : SearchTree := .node [(10, .hole 0)]
theorem tree21465 : Closed state21465 := by
  apply closeTree state21465 [state21457] cert21465
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree21457
  · decide
def state21487 := stateFrom [9, 7, 4, 0] 939524152 1115685508
def cert21487 : SearchTree := .node [(6, .hole 0), (10, .node []), (12, .node [])]
theorem tree21487 : Closed state21487 := by
  apply closeTree state21487 [state21465] cert21487
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree21465
  · decide
def state21578 := stateFrom [13, 7, 4, 0] 813695512 101195968
def cert21578 : SearchTree := .node [(10, .node []), (11, .node []), (16, .node []), (17, .node []), (30, .node [])]
theorem tree21578 : Closed state21578 := by
  apply closeTree state21578 [] cert21578
  · simp
  · decide
def state21615 := stateFrom [14, 7, 4, 0] 809501720 33833088
def cert21615 : SearchTree := .node [(11, .node []), (17, .node []), (18, .node []), (20, .node [])]
theorem tree21615 : Closed state21615 := by
  apply closeTree state21615 [] cert21615
  · simp
  · decide
def state21632 := stateFrom [15, 7, 4, 0] 807405592 50495872
def cert21632 : SearchTree := .node [(18, .node [])]
theorem tree21632 : Closed state21632 := by
  apply closeTree state21632 [] cert21632
  · simp
  · decide
def state21655 := stateFrom [16, 7, 4, 0] 806359064 42009216
def cert21655 : SearchTree := .node [(13, .node []), (19, .node [])]
theorem tree21655 : Closed state21655 := by
  apply closeTree state21655 [] cert21655
  · simp
  · decide
def state21691 := stateFrom [17, 7, 4, 0] 805838872 37913728
def cert21691 : SearchTree := .node [(11, .node []), (20, .node []), (26, .node [(30, .node [(19, .node [(6, .node [])])])]), (30, .node [])]
theorem tree21691 : Closed state21691 := by
  apply closeTree state21691 [] cert21691
  · simp
  · decide
def state21713 := stateFrom [19, 7, 4, 0] 805470232 35139712
def cert21713 : SearchTree := .node [(11, .node []), (22, .node []), (23, .node [])]
theorem tree21713 : Closed state21713 := by
  apply closeTree state21713 [] cert21713
  · simp
  · decide
def state21747 := stateFrom [20, 7, 4, 0] 805371928 35139712
def cert21747 : SearchTree := .node [(11, .node []), (17, .node [(23, .node [])]), (23, .node []), (24, .node []), (30, .node []), (31, .node [])]
theorem tree21747 : Closed state21747 := by
  apply closeTree state21747 [] cert21747
  · simp
  · decide
def state21778 := stateFrom [21, 7, 4, 0] 805470232 35932288
def cert21778 : SearchTree := .node [(11, .node []), (22, .node []), (24, .node [])]
theorem tree21778 : Closed state21778 := by
  apply closeTree state21778 [] cert21778
  · simp
  · decide
end E34C.Sorted32
