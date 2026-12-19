import Sorted32Compact28Bundle

namespace E34C.Sorted32
set_option maxRecDepth 10000
def state19100 := stateFrom [20, 1, 4, 0] 805371928 2149068802
def cert19100 : SearchTree := .node [(5, .node []), (17, .node []), (23, .node []), (24, .node []), (25, .node []), (30, .node [])]
theorem tree19100 : Closed state19100 := by
  apply closeTree state19100 [] cert19100
  · simp
  · decide
def state19129 := stateFrom [21, 1, 4, 0] 805470232 2150635522
def cert19129 : SearchTree := .node [(5, .node []), (18, .node []), (25, .node [])]
theorem tree19129 : Closed state19129 := by
  apply closeTree state19129 [] cert19129
  · simp
  · decide
def state19165 := stateFrom [19, 15, 22, 1, 4, 0] 839139480 2154474498
def cert19165 : SearchTree := .node [(3, .node [(21, .node [])]), (14, .node [(10, .node [(21, .node [])]), (21, .node [])]), (28, .node [(21, .node [])])]
theorem tree19165 : Closed state19165 := by
  apply closeTree state19165 [] cert19165
  · simp
  · decide
def state19169 := stateFrom [15, 22, 1, 4, 0] 839139480 2153942018
def cert19169 : SearchTree := .node [(19, .hole 0)]
theorem tree19169 : Closed state19169 := by
  apply closeTree state19169 [state19165] cert19169
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree19165
  · decide
def state19196 := stateFrom [26, 19, 22, 1, 4, 0] 839139480 2221583426
def cert19196 : SearchTree := .node [(3, .node [(21, .node [])]), (14, .node [(10, .node [(21, .node [])]), (21, .node [])]), (28, .node [(21, .node [])])]
theorem tree19196 : Closed state19196 := by
  apply closeTree state19196 [] cert19196
  · simp
  · decide
def state19198 := stateFrom [19, 22, 1, 4, 0] 805584920 2154474498
def cert19198 : SearchTree := .node [(26, .hole 0)]
theorem tree19198 : Closed state19198 := by
  apply closeTree state19198 [state19196] cert19198
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree19196
  · decide
def state19208 := stateFrom [22, 1, 4, 0] 805584920 2153778178
def cert19208 : SearchTree := .node [(5, .node []), (15, .hole 0), (19, .hole 1), (25, .node []), (26, .node []), (30, .node [])]
theorem tree19208 : Closed state19208 := by
  apply closeTree state19208 [state19169, state19198] cert19208
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree19169
    · exact tree19198
  · decide
def state19240 := stateFrom [23, 1, 4, 0] 805838872 2160068098
def cert19240 : SearchTree := .node [(20, .node []), (26, .node [(30, .node [(3, .node [(6, .node [])])])]), (27, .node []), (30, .node [])]
theorem tree19240 : Closed state19240 := by
  apply closeTree state19240 [] cert19240
  · simp
  · decide
def state19262 := stateFrom [24, 1, 4, 0] 806359064 2172650242
def cert19262 : SearchTree := .node [(17, .node []), (21, .node []), (27, .node [])]
theorem tree19262 : Closed state19262 := by
  apply closeTree state19262 [] cert19262
  · simp
  · decide
def state19302 := stateFrom [26, 1, 4, 0] 809501720 2248147138
def cert19302 : SearchTree := .node [(5, .node []), (11, .node []), (17, .node []), (23, .node []), (30, .node [])]
theorem tree19302 : Closed state19302 := by
  apply closeTree state19302 [] cert19302
  · simp
  · decide
def state19323 := stateFrom [27, 1, 4, 0] 813695512 2348810338
def cert19323 : SearchTree := .node [(14, .node []), (24, .node []), (30, .node []), (31, .node [])]
theorem tree19323 : Closed state19323 := by
  apply closeTree state19323 [] cert19323
  · simp
  · decide
def state19354 := stateFrom [31, 1, 4, 0] 939524152 3221225478
def cert19354 : SearchTree := .node [(6, .node []), (26, .node [])]
theorem tree19354 : Closed state19354 := by
  apply closeTree state19354 [] cert19354
  · simp
  · decide
def state19355 := stateFrom [1, 4, 0] 805306392 2147483650
def cert19355 : SearchTree := .node [(6, .node [(9, .node []), (10, .node []), (31, .node [])]), (7, .hole 0), (8, .hole 1), (9, .node [(6, .node [])]), (10, .hole 2), (11, .hole 3), (12, .hole 4), (13, .hole 5), (14, .hole 6), (15, .hole 7), (16, .hole 8), (17, .hole 9), (19, .hole 10), (20, .hole 11), (21, .hole 12), (22, .hole 13), (23, .hole 14), (24, .hole 15), (25, .node [(22, .node [])]), (26, .hole 16), (27, .hole 17), (31, .hole 18)]
theorem tree19355 : Closed state19355 := by
  apply closeTree state19355 [state18667, state18727, state18767, state18812, state18861, state18891, state18915, state18962, state18985, state19037, state19066, state19100, state19129, state19208, state19240, state19262, state19302, state19323, state19354] cert19355
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree18667
    · exact tree18727
    · exact tree18767
    · exact tree18812
    · exact tree18861
    · exact tree18891
    · exact tree18915
    · exact tree18962
    · exact tree18985
    · exact tree19037
    · exact tree19066
    · exact tree19100
    · exact tree19129
    · exact tree19208
    · exact tree19240
    · exact tree19262
    · exact tree19302
    · exact tree19323
    · exact tree19354
  · decide
def state19413 := stateFrom [5, 3, 4, 0] 2415919122 1744830508
def cert19413 : SearchTree := .node [(9, .node []), (11, .node []), (18, .node []), (19, .node []), (20, .node []), (21, .node []), (22, .node []), (29, .node [])]
theorem tree19413 : Closed state19413 := by
  apply closeTree state19413 [] cert19413
  · simp
  · decide
def state19522 := stateFrom [12, 8, 3, 4, 0] 2424308242 688918824
def cert19522 : SearchTree := .node []
theorem tree19522 : Closed state19522 := by
  apply closeTree state19522 [] cert19522
  · simp
  · decide
def state19538 := stateFrom [17, 8, 3, 4, 0] 2424586770 688562472
def cert19538 : SearchTree := .node [(26, .node [(14, .node []), (23, .node [])])]
theorem tree19538 : Closed state19538 := by
  apply closeTree state19538 [] cert19538
  · simp
  · decide
def state19544 := stateFrom [24, 8, 3, 4, 0] 2418083858 688918824
def cert19544 : SearchTree := .node []
theorem tree19544 : Closed state19544 := by
  apply closeTree state19544 [] cert19544
  · simp
  · decide
def state19546 := stateFrom [26, 8, 3, 4, 0] 2424586770 759170408
def cert19546 : SearchTree := .node []
theorem tree19546 : Closed state19546 := by
  apply closeTree state19546 [] cert19546
  · simp
  · decide
def state19548 := stateFrom [8, 3, 4, 0] 2415919122 687866152
def cert19548 : SearchTree := .node [(2, .node [(9, .node [])]), (7, .node [(9, .node [(28, .node [(27, .node [])])])]), (9, .node []), (10, .node []), (12, .hole 0), (17, .hole 1), (24, .hole 2), (26, .hole 3)]
theorem tree19548 : Closed state19548 := by
  apply closeTree state19548 [state19522, state19538, state19544, state19546] cert19548
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree19522
    · exact tree19538
    · exact tree19544
    · exact tree19546
  · decide
def state19601 := stateFrom [9, 3, 4, 0] 2550136882 612368968
def cert19601 : SearchTree := .node [(2, .node []), (7, .node []), (10, .node []), (13, .node []), (14, .node []), (22, .node [])]
theorem tree19601 : Closed state19601 := by
  apply closeTree state19601 [] cert19601
  · simp
  · decide
def state19627 := stateFrom [10, 3, 4, 0] 2483028050 574620808
def cert19627 : SearchTree := .node [(2, .node []), (9, .node [])]
theorem tree19627 : Closed state19627 := by
  apply closeTree state19627 [] cert19627
  · simp
  · decide
def state19650 := stateFrom [11, 3, 4, 0] 2449473682 555747592
def cert19650 : SearchTree := .node [(9, .node []), (10, .node [])]
theorem tree19650 : Closed state19650 := by
  apply closeTree state19650 [] cert19650
  · simp
  · decide
def state19695 := stateFrom [12, 3, 4, 0] 2432696594 546312712
def cert19695 : SearchTree := .node [(7, .node [(11, .node [(1, .node [(29, .node [])])])]), (11, .node []), (16, .node []), (20, .node [])]
theorem tree19695 : Closed state19695 := by
  apply closeTree state19695 [] cert19695
  · simp
  · decide
def state19727 := stateFrom [13, 3, 4, 0] 2424308242 541598728
def cert19727 : SearchTree := .node [(12, .node [(17, .node [(23, .node [])])]), (17, .node [])]
theorem tree19727 : Closed state19727 := by
  apply closeTree state19727 [] cert19727
  · simp
  · decide
def state19771 := stateFrom [15, 3, 4, 0] 2418018322 538087432
def cert19771 : SearchTree := .node [(7, .node []), (14, .node []), (19, .node [])]
theorem tree19771 : Closed state19771 := by
  apply closeTree state19771 [] cert19771
  · simp
  · decide
end E34C.Sorted32

namespace E34C.Sorted32
set_option maxRecDepth 10000
def state19793 := stateFrom [16, 3, 4, 0] 2416971794 537468936
def cert19793 : SearchTree := .node [(15, .node []), (17, .node [])]
theorem tree19793 : Closed state19793 := by
  apply closeTree state19793 [] cert19793
  · simp
  · decide
def state19820 := stateFrom [17, 3, 4, 0] 2416451602 537313288
def cert19820 : SearchTree := .node [(16, .node []), (22, .node [(26, .node [])]), (26, .node [])]
theorem tree19820 : Closed state19820 := by
  apply closeTree state19820 [] cert19820
  · simp
  · decide
def state19889 := stateFrom [27, 19, 3, 4, 0] 2432860434 680075816
def cert19889 : SearchTree := .node []
theorem tree19889 : Closed state19889 := by
  apply closeTree state19889 [] cert19889
  · simp
  · decide
def state19892 := stateFrom [19, 3, 4, 0] 2416082962 537468936
def cert19892 : SearchTree := .node [(2, .node [(20, .node [])]), (7, .node []), (11, .node []), (18, .node [(20, .node [])]), (20, .node []), (23, .node []), (27, .hole 0)]
theorem tree19892 : Closed state19892 := by
  apply closeTree state19892 [state19889] cert19892
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree19889
  · decide
def state19940 := stateFrom [20, 3, 4, 0] 2415984658 538087432
def cert19940 : SearchTree := .node [(2, .node []), (7, .node []), (19, .node [(21, .node [])]), (21, .node []), (22, .node []), (24, .node []), (27, .node [])]
theorem tree19940 : Closed state19940 := by
  apply closeTree state19940 [] cert19940
  · simp
  · decide
def state19971 := stateFrom [21, 3, 4, 0] 2416082962 539248648
def cert19971 : SearchTree := .node [(2, .node []), (20, .node []), (22, .node [])]
theorem tree19971 : Closed state19971 := by
  apply closeTree state19971 [] cert19971
  · simp
  · decide
def state20000 := stateFrom [22, 3, 4, 0] 2416197650 541598728
def cert20000 : SearchTree := .node [(7, .node []), (17, .node [(26, .node [])]), (20, .node []), (21, .node []), (26, .node [])]
theorem tree20000 : Closed state20000 := by
  apply closeTree state20000 [] cert20000
  · simp
  · decide
def state20024 := stateFrom [23, 3, 4, 0] 2416451602 546312712
def cert20024 : SearchTree := .node [(7, .node []), (22, .node []), (27, .node [])]
theorem tree20024 : Closed state20024 := by
  apply closeTree state20024 [] cert20024
  · simp
  · decide
def state20045 := stateFrom [24, 3, 4, 0] 2416971794 555747592
def cert20045 : SearchTree := .node [(19, .node []), (23, .node []), (25, .node [])]
theorem tree20045 : Closed state20045 := by
  apply closeTree state20045 [] cert20045
  · simp
  · decide
def state20080 := stateFrom [25, 3, 4, 0] 2418018322 574620808
def cert20080 : SearchTree := .node [(7, .node []), (14, .node []), (24, .node []), (30, .node [])]
theorem tree20080 : Closed state20080 := by
  apply closeTree state20080 [] cert20080
  · simp
  · decide
def state20094 := stateFrom [26, 3, 4, 0] 2420114450 612368968
def cert20094 : SearchTree := .node [(25, .node []), (30, .node [])]
theorem tree20094 : Closed state20094 := by
  apply closeTree state20094 [] cert20094
  · simp
  · decide
def state20111 := stateFrom [27, 3, 4, 0] 2424308242 687866152
def cert20111 : SearchTree := .node [(17, .node []), (26, .node [])]
theorem tree20111 : Closed state20111 := by
  apply closeTree state20111 [] cert20111
  · simp
  · decide
def state20155 := stateFrom [29, 3, 4, 0] 2449473682 603979848
def cert20155 : SearchTree := .node [(2, .node [(30, .node [])]), (10, .node []), (30, .node [])]
theorem tree20155 : Closed state20155 := by
  apply closeTree state20155 [] cert20155
  · simp
  · decide
def state20193 := stateFrom [30, 3, 4, 0] 2483028050 1744830508
def cert20193 : SearchTree := .node [(2, .node []), (7, .node []), (29, .node [])]
theorem tree20193 : Closed state20193 := by
  apply closeTree state20193 [] cert20193
  · simp
  · decide
def state20194 := stateFrom [3, 4, 0] 2415919122 536870920
def cert20194 : SearchTree := .node [(5, .hole 0), (6, .node [(7, .node [(11, .node [])]), (10, .node []), (11, .node []), (20, .node [])]), (8, .hole 1), (9, .hole 2), (10, .hole 3), (11, .hole 4), (12, .hole 5), (13, .hole 6), (14, .node [(13, .node [])]), (15, .hole 7), (16, .hole 8), (17, .hole 9), (19, .hole 10), (20, .hole 11), (21, .hole 12), (22, .hole 13), (23, .hole 14), (24, .hole 15), (25, .hole 16), (26, .hole 17), (27, .hole 18), (29, .hole 19), (30, .hole 20)]
theorem tree20194 : Closed state20194 := by
  apply closeTree state20194 [state19413, state19548, state19601, state19627, state19650, state19695, state19727, state19771, state19793, state19820, state19892, state19940, state19971, state20000, state20024, state20045, state20080, state20094, state20111, state20155, state20193] cert20194
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree19413
    · exact tree19548
    · exact tree19601
    · exact tree19627
    · exact tree19650
    · exact tree19695
    · exact tree19727
    · exact tree19771
    · exact tree19793
    · exact tree19820
    · exact tree19892
    · exact tree19940
    · exact tree19971
    · exact tree20000
    · exact tree20024
    · exact tree20045
    · exact tree20080
    · exact tree20094
    · exact tree20111
    · exact tree20155
    · exact tree20193
  · decide
def state20257 := stateFrom [26, 28, 9, 7, 8, 5, 4, 0] 3489660950 805240808
def cert20257 : SearchTree := .node [(29, .node [(25, .node [])])]
theorem tree20257 : Closed state20257 := by
  apply closeTree state20257 [] cert20257
  · simp
  · decide
def state20259 := stateFrom [29, 28, 9, 7, 8, 5, 4, 0] 3489660950 737689512
def cert20259 : SearchTree := .node []
theorem tree20259 : Closed state20259 := by
  apply closeTree state20259 [] cert20259
  · simp
  · decide
def state20260 := stateFrom [28, 9, 7, 8, 5, 4, 0] 3489660950 733494184
def cert20260 : SearchTree := .node [(24, .node [(27, .node [(23, .node [(25, .node [])]), (25, .node [])]), (29, .node [(25, .node [])])]), (26, .hole 0), (27, .node []), (29, .hole 1)]
theorem tree20260 : Closed state20260 := by
  apply closeTree state20260 [state20257, state20259] cert20260
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree20257
    · exact tree20259
  · decide
def state20270 := stateFrom [30, 9, 7, 8, 5, 4, 0] 3489660950 803213288
def cert20270 : SearchTree := .node [(26, .node [(29, .node [(25, .node [(27, .node [])]), (27, .node [])])]), (29, .node [])]
theorem tree20270 : Closed state20270 := by
  apply closeTree state20270 [] cert20270
  · simp
  · decide
def state20278 := stateFrom [9, 7, 8, 5, 4, 0] 3489660950 729809832
def cert20278 : SearchTree := .node [(26, .node [(24, .node [])]), (28, .hole 0), (30, .hole 1), (31, .node [(27, .node []), (29, .node [])])]
theorem tree20278 : Closed state20278 := by
  apply closeTree state20278 [state20260, state20270] cert20278
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree20260
    · exact tree20270
  · decide
def state20288 := stateFrom [7, 8, 5, 4, 0] 3489660950 721420712
def cert20288 : SearchTree := .node [(9, .hole 0)]
theorem tree20288 : Closed state20288 := by
  apply closeTree state20288 [state20278] cert20288
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree20278
  · decide
def state20321 := stateFrom [8, 5, 4, 0] 2415919122 687866152
def cert20321 : SearchTree := .node [(7, .hole 0), (9, .node []), (12, .node []), (24, .node [])]
theorem tree20321 : Closed state20321 := by
  apply closeTree state20321 [state20288] cert20321
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree20288
  · decide
def state20370 := stateFrom [10, 5, 4, 0] 2483028050 138413088
def cert20370 : SearchTree := .node [(2, .node []), (9, .node [(11, .node [])]), (11, .node []), (14, .node [])]
theorem tree20370 : Closed state20370 := by
  apply closeTree state20370 [] cert20370
  · simp
  · decide
def state20441 := stateFrom [12, 5, 4, 0] 2432696594 168824992
def cert20441 : SearchTree := .node [(9, .node [(13, .node [])]), (13, .node []), (16, .node []), (20, .node [])]
theorem tree20441 : Closed state20441 := by
  apply closeTree state20441 [] cert20441
  · simp
  · decide
def state20460 := stateFrom [13, 5, 4, 0] 2424308242 151527712
def cert20460 : SearchTree := .node [(14, .node [])]
theorem tree20460 : Closed state20460 := by
  apply closeTree state20460 [] cert20460
  · simp
  · decide
def state20487 := stateFrom [14, 5, 4, 0] 2420114450 142885408
def cert20487 : SearchTree := .node [(15, .node []), (18, .node []), (27, .node [])]
theorem tree20487 : Closed state20487 := by
  apply closeTree state20487 [] cert20487
  · simp
  · decide
end E34C.Sorted32
