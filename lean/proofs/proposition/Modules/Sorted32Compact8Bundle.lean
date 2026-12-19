import Sorted32Compact6Bundle

namespace E34C.Sorted32
set_option maxRecDepth 10000
def state4942 := stateFrom [18, 6, 1, 0] 2281865250 68440128
def cert4942 : SearchTree := .node [(7, .node [(23, .node [])]), (23, .node [])]
theorem tree4942 : Closed state4942 := by
  apply closeTree state4942 [] cert4942
  · simp
  · decide
def state4980 := stateFrom [19, 6, 1, 0] 2281979938 67641408
def cert4980 : SearchTree := .node [(7, .node []), (20, .node [(24, .node [])]), (24, .node []), (29, .node [])]
theorem tree4980 : Closed state4980 := by
  apply closeTree state4980 [] cert4980
  · simp
  · decide
def state5008 := stateFrom [20, 6, 1, 0] 2282233890 68440128
def cert5008 : SearchTree := .node [(7, .node []), (15, .node []), (25, .node []), (29, .node [])]
theorem tree5008 : Closed state5008 := by
  apply closeTree state5008 [] cert5008
  · simp
  · decide
def state5032 := stateFrom [21, 6, 1, 0] 2282754082 69371968
def cert5032 : SearchTree := .node [(16, .node []), (22, .node []), (26, .node [])]
theorem tree5032 : Closed state5032 := by
  apply closeTree state5032 [] cert5032
  · simp
  · decide
def state5067 := stateFrom [22, 6, 1, 0] 2283800610 71369792
def cert5067 : SearchTree := .node [(7, .node []), (17, .node []), (23, .node []), (30, .node [])]
theorem tree5067 : Closed state5067 := by
  apply closeTree state5067 [] cert5067
  · simp
  · decide
def state5104 := stateFrom [24, 6, 1, 0] 2290090530 84164928
def cert5104 : SearchTree := .node [(11, .node []), (15, .node []), (29, .node [])]
theorem tree5104 : Closed state5104 := by
  apply closeTree state5104 [] cert5104
  · simp
  · decide
def state5132 := stateFrom [25, 6, 1, 0] 2298478882 101195968
def cert5132 : SearchTree := .node [(7, .node []), (20, .node []), (26, .node []), (30, .node [])]
theorem tree5132 : Closed state5132 := by
  apply closeTree state5132 [] cert5132
  · simp
  · decide
def state5147 := stateFrom [26, 6, 1, 0] 2315255970 68161600
def cert5147 : SearchTree := .node [(16, .node [])]
theorem tree5147 : Closed state5147 := by
  apply closeTree state5147 [] cert5147
  · simp
  · decide
def state5192 := stateFrom [28, 6, 1, 0] 2281701410 339739728
def cert5192 : SearchTree := .node [(4, .node []), (7, .node [(23, .node [])]), (11, .node []), (15, .node []), (17, .node []), (23, .node []), (29, .node [])]
theorem tree5192 : Closed state5192 := by
  apply closeTree state5192 [] cert5192
  · simp
  · decide
def state5225 := stateFrom [29, 6, 1, 0] 2550136882 612368968
def cert5225 : SearchTree := .node [(7, .node []), (10, .node []), (11, .node []), (24, .node []), (25, .node []), (30, .node [])]
theorem tree5225 : Closed state5225 := by
  apply closeTree state5225 [] cert5225
  · simp
  · decide
def state5239 := stateFrom [30, 6, 1, 0] 2818572330 1157628228
def cert5239 : SearchTree := .node []
theorem tree5239 : Closed state5239 := by
  apply closeTree state5239 [] cert5239
  · simp
  · decide
def state5240 := stateFrom [6, 1, 0] 2281701410 67108928
def cert5240 : SearchTree := .node [(8, .node [(9, .node []), (13, .node [])]), (9, .hole 0), (10, .hole 1), (12, .hole 2), (13, .node [(18, .node [])]), (14, .hole 3), (15, .hole 4), (16, .hole 5), (17, .hole 6), (18, .hole 7), (19, .hole 8), (20, .hole 9), (21, .hole 10), (22, .hole 11), (23, .node [(7, .node []), (24, .node [])]), (24, .hole 12), (25, .hole 13), (26, .hole 14), (28, .hole 15), (29, .hole 16), (30, .hole 17)]
theorem tree5240 : Closed state5240 := by
  apply closeTree state5240 [state4706, state4741, state4801, state4840, state4871, state4896, state4923, state4942, state4980, state5008, state5032, state5067, state5104, state5132, state5147, state5192, state5225, state5239] cert5240
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree4706
    · exact tree4741
    · exact tree4801
    · exact tree4840
    · exact tree4871
    · exact tree4896
    · exact tree4923
    · exact tree4942
    · exact tree4980
    · exact tree5008
    · exact tree5032
    · exact tree5067
    · exact tree5104
    · exact tree5132
    · exact tree5147
    · exact tree5192
    · exact tree5225
    · exact tree5239
  · decide
def state5333 := stateFrom [11, 7, 1, 0] 2218787906 304089232
def cert5333 : SearchTree := .node [(5, .node []), (9, .node []), (12, .node [(17, .node [(26, .node [])])]), (17, .node [])]
theorem tree5333 : Closed state5333 := by
  apply closeTree state5333 [] cert5333
  · simp
  · decide
def state5365 := stateFrom [28, 12, 7, 1, 0] 2216757314 437260464
def cert5365 : SearchTree := .node []
theorem tree5365 : Closed state5365 := by
  apply closeTree state5365 [] cert5365
  · simp
  · decide
def state5368 := stateFrom [12, 7, 1, 0] 2216691778 168824992
def cert5368 : SearchTree := .node [(13, .node []), (18, .node [(28, .node [(16, .node [(5, .node [])]), (21, .node [(5, .node [])])])]), (23, .node []), (28, .hole 0)]
theorem tree5368 : Closed state5368 := by
  apply closeTree state5368 [state5365] cert5368
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5365
  · decide
def state5396 := stateFrom [14, 7, 1, 0] 2215125058 33833088
def cert5396 : SearchTree := .node [(8, .node []), (15, .node [])]
theorem tree5396 : Closed state5396 := by
  apply closeTree state5396 [] cert5396
  · simp
  · decide
def state5411 := stateFrom [15, 7, 1, 0] 2214871106 50495872
def cert5411 : SearchTree := .node [(21, .node [])]
theorem tree5411 : Closed state5411 := by
  apply closeTree state5411 [] cert5411
  · simp
  · decide
def state5423 := stateFrom [16, 7, 1, 0] 2214756418 42009216
def cert5423 : SearchTree := .node [(22, .node [])]
theorem tree5423 : Closed state5423 := by
  apply closeTree state5423 [] cert5423
  · simp
  · decide
def state5466 := stateFrom [23, 17, 7, 1, 0] 2214658114 46302848
def cert5466 : SearchTree := .node []
theorem tree5466 : Closed state5466 := by
  apply closeTree state5466 [] cert5466
  · simp
  · decide
def state5467 := stateFrom [28, 17, 7, 1, 0] 2216757314 440566960
def cert5467 : SearchTree := .node []
theorem tree5467 : Closed state5467 := by
  apply closeTree state5467 [] cert5467
  · simp
  · decide
def state5469 := stateFrom [17, 7, 1, 0] 2214658114 37913728
def cert5469 : SearchTree := .node [(8, .node []), (11, .node []), (12, .node []), (18, .node [(23, .node [(5, .node [(10, .node [])]), (21, .node [])])]), (23, .hole 0), (28, .hole 1)]
theorem tree5469 : Closed state5469 := by
  apply closeTree state5469 [state5466, state5467] cert5469
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree5466
    · exact tree5467
  · decide
def state5487 := stateFrom [18, 7, 1, 0] 2214756418 35932288
def cert5487 : SearchTree := .node [(12, .node []), (13, .node []), (19, .node []), (23, .node []), (24, .node [])]
theorem tree5487 : Closed state5487 := by
  apply closeTree state5487 [] cert5487
  · simp
  · decide
def state5519 := stateFrom [19, 7, 1, 0] 2214871106 35139712
def cert5519 : SearchTree := .node [(13, .node []), (21, .node []), (25, .node [])]
theorem tree5519 : Closed state5519 := by
  apply closeTree state5519 [] cert5519
  · simp
  · decide
def state5548 := stateFrom [21, 7, 1, 0] 2215645250 35932288
def cert5548 : SearchTree := .node [(8, .node []), (9, .node []), (15, .node []), (19, .node [])]
theorem tree5548 : Closed state5548 := by
  apply closeTree state5548 [] cert5548
  · simp
  · decide
def state5562 := stateFrom [22, 7, 1, 0] 2216691778 37913728
def cert5562 : SearchTree := .node [(23, .node []), (28, .node [])]
theorem tree5562 : Closed state5562 := by
  apply closeTree state5562 [] cert5562
  · simp
  · decide
def state5608 := stateFrom [24, 23, 7, 1, 0] 2218951746 58786688
def cert5608 : SearchTree := .node []
theorem tree5608 : Closed state5608 := by
  apply closeTree state5608 [] cert5608
  · simp
  · decide
def state5610 := stateFrom [29, 23, 7, 1, 0] 2218787906 847315608
def cert5610 : SearchTree := .node []
theorem tree5610 : Closed state5610 := by
  apply closeTree state5610 [] cert5610
  · simp
  · decide
def state5611 := stateFrom [23, 7, 1, 0] 2218787906 42009216
def cert5611 : SearchTree := .node [(8, .node []), (13, .node []), (15, .node []), (17, .node [(18, .node [(5, .node []), (21, .node [])])]), (18, .node []), (24, .hole 0), (29, .hole 1)]
theorem tree5611 : Closed state5611 := by
  apply closeTree state5611 [state5608, state5610] cert5611
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree5608
    · exact tree5610
  · decide
end E34C.Sorted32

namespace E34C.Sorted32
set_option maxRecDepth 10000
def state5631 := stateFrom [24, 7, 1, 0] 2222981698 50495872
def cert5631 : SearchTree := .node [(8, .node []), (25, .node []), (30, .node [])]
theorem tree5631 : Closed state5631 := by
  apply closeTree state5631 [] cert5631
  · simp
  · decide
def state5654 := stateFrom [25, 7, 1, 0] 2231370050 33833088
def cert5654 : SearchTree := .node [(16, .node []), (17, .node []), (19, .node []), (23, .node [])]
theorem tree5654 : Closed state5654 := by
  apply closeTree state5654 [] cert5654
  · simp
  · decide
def state5712 := stateFrom [17, 27, 7, 1, 0] 2218787906 169054368
def cert5712 : SearchTree := .node [(28, .node [(10, .node [])])]
theorem tree5712 : Closed state5712 := by
  apply closeTree state5712 [] cert5712
  · simp
  · decide
def state5721 := stateFrom [23, 27, 7, 1, 0] 2483093586 181409440
def cert5721 : SearchTree := .node []
theorem tree5721 : Closed state5721 := by
  apply closeTree state5721 [] cert5721
  · simp
  · decide
def state5725 := stateFrom [28, 27, 7, 1, 0] 2216691778 437260464
def cert5725 : SearchTree := .node []
theorem tree5725 : Closed state5725 := by
  apply closeTree state5725 [] cert5725
  · simp
  · decide
def state5726 := stateFrom [29, 27, 7, 1, 0] 3292529734 974131384
def cert5726 : SearchTree := .node []
theorem tree5726 : Closed state5726 := by
  apply closeTree state5726 [] cert5726
  · simp
  · decide
def state5727 := stateFrom [27, 7, 1, 0] 2214592578 168824992
def cert5727 : SearchTree := .node [(3, .node []), (8, .node [(21, .node [(31, .node [(12, .node [])])])]), (11, .node []), (13, .node []), (17, .hole 0), (21, .node []), (23, .hole 1), (28, .hole 2), (29, .hole 3)]
theorem tree5727 : Closed state5727 := by
  apply closeTree state5727 [state5712, state5721, state5725, state5726] cert5727
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree5712
    · exact tree5721
    · exact tree5725
    · exact tree5726
  · decide
def state5758 := stateFrom [28, 7, 1, 0] 2348810338 304089232
def cert5758 : SearchTree := .node [(8, .node []), (12, .node []), (22, .node [(23, .node [])]), (23, .node []), (29, .node [])]
theorem tree5758 : Closed state5758 := by
  apply closeTree state5758 [] cert5758
  · simp
  · decide
def state5782 := stateFrom [29, 7, 1, 0] 2483028050 574620808
def cert5782 : SearchTree := .node [(3, .node []), (23, .node [])]
theorem tree5782 : Closed state5782 := by
  apply closeTree state5782 [] cert5782
  · simp
  · decide
def state5794 := stateFrom [30, 7, 1, 0] 2751463498 1115685508
def cert5794 : SearchTree := .node []
theorem tree5794 : Closed state5794 := by
  apply closeTree state5794 [] cert5794
  · simp
  · decide
def state5795 := stateFrom [7, 1, 0] 2214592578 33554560
def cert5795 : SearchTree := .node [(9, .node [(3, .node []), (10, .node []), (15, .node []), (17, .node [])]), (10, .node [(8, .node []), (16, .node [])]), (11, .hole 0), (12, .hole 1), (14, .hole 2), (15, .hole 3), (16, .hole 4), (17, .hole 5), (18, .hole 6), (19, .hole 7), (21, .hole 8), (22, .hole 9), (23, .hole 10), (24, .hole 11), (25, .hole 12), (27, .hole 13), (28, .hole 14), (29, .hole 15), (30, .hole 16)]
theorem tree5795 : Closed state5795 := by
  apply closeTree state5795 [state5333, state5368, state5396, state5411, state5423, state5469, state5487, state5519, state5548, state5562, state5611, state5631, state5654, state5727, state5758, state5782, state5794] cert5795
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree5333
    · exact tree5368
    · exact tree5396
    · exact tree5411
    · exact tree5423
    · exact tree5469
    · exact tree5487
    · exact tree5519
    · exact tree5548
    · exact tree5562
    · exact tree5611
    · exact tree5631
    · exact tree5654
    · exact tree5727
    · exact tree5758
    · exact tree5782
    · exact tree5794
  · decide
def state5876 := stateFrom [13, 8, 1, 0] 2182090882 151527712
def cert5876 : SearchTree := .node [(9, .node []), (14, .node [])]
theorem tree5876 : Closed state5876 := by
  apply closeTree state5876 [] cert5876
  · simp
  · decide
def state5919 := stateFrom [31, 27, 15, 14, 8, 1, 0] 2182623362 1569178484
def cert5919 : SearchTree := .node [(6, .node [])]
theorem tree5919 : Closed state5919 := by
  apply closeTree state5919 [] cert5919
  · simp
  · decide
def state5920 := stateFrom [27, 15, 14, 8, 1, 0] 2182623362 218546528
def cert5920 : SearchTree := .node [(12, .node [(24, .node [])]), (19, .node [(6, .node []), (18, .node [])]), (25, .node [(5, .node []), (6, .node [])]), (31, .hole 0)]
theorem tree5920 : Closed state5920 := by
  apply closeTree state5920 [state5919] cert5920
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5919
  · decide
def state5921 := stateFrom [15, 14, 8, 1, 0] 2181570690 84328768
def cert5921 : SearchTree := .node [(27, .hole 0)]
theorem tree5921 : Closed state5921 := by
  apply closeTree state5921 [state5920] cert5921
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5920
  · decide
def state5932 := stateFrom [14, 8, 1, 0] 2181570690 84164928
def cert5932 : SearchTree := .node [(9, .node []), (15, .hole 0), (21, .node []), (27, .node [])]
theorem tree5932 : Closed state5932 := by
  apply closeTree state5932 [state5921] cert5932
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5921
  · decide
def state5972 := stateFrom [16, 8, 1, 0] 2181202050 16843008
def cert5972 : SearchTree := .node [(9, .node [(23, .node [])]), (23, .node [])]
theorem tree5972 : Closed state5972 := by
  apply closeTree state5972 [] cert5972
  · simp
  · decide
def state6014 := stateFrom [17, 8, 1, 0] 2181103746 25330432
def cert6014 : SearchTree := .node [(10, .node []), (15, .node []), (18, .node []), (24, .node [])]
theorem tree6014 : Closed state6014 := by
  apply closeTree state6014 [] cert6014
  · simp
  · decide
def state6031 := stateFrom [18, 8, 1, 0] 2181202050 21251328
def cert6031 : SearchTree := .node [(19, .node []), (24, .node [])]
theorem tree6031 : Closed state6031 := by
  apply closeTree state6031 [] cert6031
  · simp
  · decide
def state6045 := stateFrom [19, 8, 1, 0] 2181316738 19409152
def cert6045 : SearchTree := .node [(9, .node [])]
theorem tree6045 : Closed state6045 := by
  apply closeTree state6045 [] cert6045
  · simp
  · decide
def state6079 := stateFrom [20, 8, 1, 0] 2181570690 17830144
def cert6079 : SearchTree := .node [(9, .node []), (15, .node [(21, .node [])]), (21, .node []), (27, .node [])]
theorem tree6079 : Closed state6079 := by
  apply closeTree state6079 [] cert6079
  · simp
  · decide
def state6127 := stateFrom [31, 15, 14, 21, 8, 1, 0] 2249199810 1106243332
def cert6127 : SearchTree := .node [(19, .node [])]
theorem tree6127 : Closed state6127 := by
  apply closeTree state6127 [] cert6127
  · simp
  · decide
def state6128 := stateFrom [15, 14, 21, 8, 1, 0] 2249199810 19851520
def cert6128 : SearchTree := .node [(6, .node [(5, .node [])]), (12, .node [(18, .node []), (19, .node [])]), (25, .node [(19, .node [])]), (31, .hole 0)]
theorem tree6128 : Closed state6128 := by
  apply closeTree state6128 [state6127] cert6128
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6127
  · decide
def state6133 := stateFrom [14, 21, 8, 1, 0] 2249199810 19687680
def cert6133 : SearchTree := .node [(15, .hole 0)]
theorem tree6133 : Closed state6133 := by
  apply closeTree state6133 [state6128] cert6133
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6128
  · decide
def state6147 := stateFrom [21, 8, 1, 0] 2182090882 19409152
def cert6147 : SearchTree := .node [(9, .node [(15, .node [(6, .node [])])]), (14, .hole 0), (15, .node []), (22, .node []), (28, .node [])]
theorem tree6147 : Closed state6147 := by
  apply closeTree state6147 [state6133] cert6147
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6133
  · decide
def state6169 := stateFrom [22, 8, 1, 0] 2183137410 21251328
def cert6169 : SearchTree := .node [(15, .node []), (19, .node []), (23, .node []), (29, .node [])]
theorem tree6169 : Closed state6169 := by
  apply closeTree state6169 [] cert6169
  · simp
  · decide
def state6188 := stateFrom [23, 8, 1, 0] 2185233538 25330432
def cert6188 : SearchTree := .node [(9, .node []), (24, .node []), (30, .node [])]
theorem tree6188 : Closed state6188 := by
  apply closeTree state6188 [] cert6188
  · simp
  · decide
def state6226 := stateFrom [24, 8, 1, 0] 2189427330 16843008
def cert6226 : SearchTree := .node [(15, .node [(17, .node [])]), (17, .node []), (18, .node [])]
theorem tree6226 : Closed state6226 := by
  apply closeTree state6226 [] cert6226
  · simp
  · decide
def state6273 := stateFrom [27, 26, 8, 1, 0] 2181570690 218382688
def cert6273 : SearchTree := .node []
theorem tree6273 : Closed state6273 := by
  apply closeTree state6273 [] cert6273
  · simp
  · decide
def state6276 := stateFrom [26, 8, 1, 0] 2181038210 84164928
def cert6276 : SearchTree := .node [(5, .node []), (9, .node []), (10, .node []), (15, .node []), (17, .node []), (19, .node []), (21, .node []), (24, .node []), (27, .hole 0)]
theorem tree6276 : Closed state6276 := by
  apply closeTree state6276 [state6273] cert6276
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6273
  · decide
end E34C.Sorted32
