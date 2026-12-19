import Sorted30Compact20Bundle

namespace E34C.Sorted30
set_option maxRecDepth 10000
def state15892 := stateFrom [25, 10, 3, 0] 146801032 34636832
def cert15892 : SearchTree := .node [(2, .node []), (17, .node []), (18, .node [])]
theorem tree15892 : Closed state15892 := by
  apply closeTree state15892 [] cert15892
  · simp
  · decide
def state15915 := stateFrom [26, 10, 3, 0] 142606472 68240400
def cert15915 : SearchTree := .node [(17, .node []), (18, .node [(29, .node [])]), (19, .node []), (29, .node [])]
theorem tree15915 : Closed state15915 := by
  apply closeTree state15915 [] cert15915
  · simp
  · decide
def state15931 := stateFrom [28, 10, 3, 0] 176160936 269751300
def cert15931 : SearchTree := .node [(13, .node [])]
theorem tree15931 : Closed state15931 := by
  apply closeTree state15931 [] cert15931
  · simp
  · decide
def state15946 := stateFrom [29, 10, 3, 0] 209715352 538446850
def cert15946 : SearchTree := .node [(13, .node []), (14, .node []), (25, .node [])]
theorem tree15946 : Closed state15946 := by
  apply closeTree state15946 [] cert15946
  · simp
  · decide
def state15947 := stateFrom [10, 3, 0] 142606472 1049600
def cert15947 : SearchTree := .node [(11, .node [(14, .node [(18, .node [])]), (18, .node [])]), (12, .node [(19, .node [])]), (14, .hole 0), (15, .hole 1), (16, .node []), (18, .hole 2), (19, .hole 3), (20, .node []), (21, .hole 4), (22, .hole 5), (24, .hole 6), (25, .hole 7), (26, .hole 8), (28, .hole 9), (29, .hole 10)]
theorem tree15947 : Closed state15947 := by
  apply closeTree state15947 [state15739, state15759, state15794, state15807, state15836, state15848, state15867, state15892, state15915, state15931, state15946] cert15947
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree15739
    · exact tree15759
    · exact tree15794
    · exact tree15807
    · exact tree15836
    · exact tree15848
    · exact tree15867
    · exact tree15892
    · exact tree15915
    · exact tree15931
    · exact tree15946
  · decide
def state16010 := stateFrom [24, 12, 3, 0] 136315400 17043520
def cert16010 : SearchTree := .node [(15, .node [])]
theorem tree16010 : Closed state16010 := by
  apply closeTree state16010 [] cert16010
  · simp
  · decide
def state16011 := stateFrom [12, 3, 0] 136315400 266240
def cert16011 : SearchTree := .node [(13, .node [(22, .node [])]), (16, .node [(25, .node []), (29, .node [])]), (18, .node []), (19, .node [(28, .node [])]), (24, .hole 0)]
theorem tree16011 : Closed state16011 := by
  apply closeTree state16011 [state16010] cert16011
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree16010
  · decide
def state16074 := stateFrom [18, 13, 3, 0] 135300104 33959968
def cert16074 : SearchTree := .node [(16, .node []), (21, .node []), (28, .node [])]
theorem tree16074 : Closed state16074 := by
  apply closeTree state16074 [] cert16074
  · simp
  · decide
def state16090 := stateFrom [19, 13, 3, 0] 135349256 17442880
def cert16090 : SearchTree := .node [(5, .node []), (9, .node []), (29, .node [])]
theorem tree16090 : Closed state16090 := by
  apply closeTree state16090 [] cert16090
  · simp
  · decide
def state16108 := stateFrom [21, 13, 3, 0] 135533576 6431488
def cert16108 : SearchTree := .node [(1, .node [])]
theorem tree16108 : Closed state16108 := by
  apply closeTree state16108 [] cert16108
  · simp
  · decide
def state16126 := stateFrom [22, 13, 3, 0] 135793672 6431488
def cert16126 : SearchTree := .node [(2, .node [])]
theorem tree16126 : Closed state16126 := by
  apply closeTree state16126 [] cert16126
  · simp
  · decide
def state16140 := stateFrom [24, 13, 3, 0] 137365000 17442880
def cert16140 : SearchTree := .node [(4, .node [])]
theorem tree16140 : Closed state16140 := by
  apply closeTree state16140 [] cert16140
  · simp
  · decide
def state16157 := stateFrom [25, 13, 3, 0] 139461896 33959968
def cert16157 : SearchTree := .node [(5, .node []), (28, .node [])]
theorem tree16157 : Closed state16157 := by
  apply closeTree state16157 [] cert16157
  · simp
  · decide
def state16186 := stateFrom [26, 13, 3, 0] 143656072 67248144
def cert16186 : SearchTree := .node [(16, .node [(19, .node [])]), (19, .node []), (29, .node [])]
theorem tree16186 : Closed state16186 := by
  apply closeTree state16186 [] cert16186
  · simp
  · decide
def state16213 := stateFrom [28, 13, 3, 0] 168821800 268607492
def cert16213 : SearchTree := .node [(1, .node []), (16, .node []), (18, .node [])]
theorem tree16213 : Closed state16213 := by
  apply closeTree state16213 [] cert16213
  · simp
  · decide
def state16231 := stateFrom [29, 13, 3, 0] 202376216 537092098
def cert16231 : SearchTree := .node [(9, .node []), (19, .node [])]
theorem tree16231 : Closed state16231 := by
  apply closeTree state16231 [] cert16231
  · simp
  · decide
def state16232 := stateFrom [13, 3, 0] 135267336 139264
def cert16232 : SearchTree := .node [(14, .node [(24, .node [])]), (15, .node [(5, .node []), (25, .node [])]), (17, .node [(7, .node [])]), (18, .hole 0), (19, .hole 1), (21, .hole 2), (22, .hole 3), (24, .hole 4), (25, .hole 5), (26, .hole 6), (28, .hole 7), (29, .hole 8)]
theorem tree16232 : Closed state16232 := by
  apply closeTree state16232 [state16074, state16090, state16108, state16126, state16140, state16157, state16186, state16213, state16231] cert16232
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree16074
    · exact tree16090
    · exact tree16108
    · exact tree16126
    · exact tree16140
    · exact tree16157
    · exact tree16186
    · exact tree16213
    · exact tree16231
  · decide
def state16334 := stateFrom [20, 16, 3, 0] 134357000 68240400
def cert16334 : SearchTree := .node [(7, .node []), (18, .node [(19, .node [])]), (19, .node []), (29, .node [])]
theorem tree16334 : Closed state16334 := by
  apply closeTree state16334 [] cert16334
  · simp
  · decide
def state16393 := stateFrom [23, 16, 3, 0] 135406600 8470656
def cert16393 : SearchTree := .node [(19, .node []), (26, .node [(29, .node [])]), (29, .node [])]
theorem tree16393 : Closed state16393 := by
  apply closeTree state16393 [] cert16393
  · simp
  · decide
def state16409 := stateFrom [24, 16, 3, 0] 136454664 21053760
def cert16409 : SearchTree := .node [(7, .node [])]
theorem tree16409 : Closed state16409 := by
  apply closeTree state16409 [] cert16409
  · simp
  · decide
def state16420 := stateFrom [25, 16, 3, 0] 138551560 35734048
def cert16420 : SearchTree := .node []
theorem tree16420 : Closed state16420 := by
  apply closeTree state16420 [] cert16420
  · simp
  · decide
def state16440 := stateFrom [26, 16, 3, 0] 142745736 68240400
def cert16440 : SearchTree := .node [(9, .node []), (19, .node []), (29, .node [])]
theorem tree16440 : Closed state16440 := by
  apply closeTree state16440 [] cert16440
  · simp
  · decide
def state16452 := stateFrom [28, 16, 3, 0] 167911464 268783620
def cert16452 : SearchTree := .node [(11, .node [])]
theorem tree16452 : Closed state16452 := by
  apply closeTree state16452 [] cert16452
  · simp
  · decide
def state16453 := stateFrom [16, 3, 0] 134357000 81920
def cert16453 : SearchTree := .node [(18, .node [(1, .node []), (5, .node []), (19, .node [])]), (20, .hole 0), (21, .node [(4, .node [])]), (22, .node [(5, .node [])]), (23, .hole 1), (24, .hole 2), (25, .hole 3), (26, .hole 4), (28, .hole 5)]
theorem tree16453 : Closed state16453 := by
  apply closeTree state16453 [state16334, state16393, state16409, state16420, state16440, state16452] cert16453
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree16334
    · exact tree16393
    · exact tree16409
    · exact tree16420
    · exact tree16440
    · exact tree16452
  · decide
def state16492 := stateFrom [21, 19, 18, 3, 0] 402767884 539761154
def cert16492 : SearchTree := .node []
theorem tree16492 : Closed state16492 := by
  apply closeTree state16492 [] cert16492
  · simp
  · decide
def state16495 := stateFrom [22, 19, 18, 3, 0] 201441304 541858050
def cert16495 : SearchTree := .node []
theorem tree16495 : Closed state16495 := by
  apply closeTree state16495 [] cert16495
  · simp
  · decide
def state16499 := stateFrom [19, 18, 3, 0] 134332424 537663490
def cert16499 : SearchTree := .node [(2, .node [(5, .node [(13, .node []), (14, .node [(11, .node []), (28, .node [])])])]), (4, .node []), (5, .node []), (21, .hole 0), (22, .hole 1)]
theorem tree16499 : Closed state16499 := by
  apply closeTree state16499 [state16492, state16495] cert16499
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree16492
    · exact tree16495
  · decide
def state16511 := stateFrom [18, 3, 0] 134250504 266240
def cert16511 : SearchTree := .node [(19, .hole 0), (24, .node [])]
theorem tree16511 : Closed state16511 := by
  apply closeTree state16511 [state16499] cert16511
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree16499
  · decide
def state16565 := stateFrom [23, 19, 3, 0] 135349256 76023952
def cert16565 : SearchTree := .node [(9, .node []), (29, .node [])]
theorem tree16565 : Closed state16565 := by
  apply closeTree state16565 [] cert16565
  · simp
  · decide
def state16579 := stateFrom [24, 19, 3, 0] 136397320 50858080
def cert16579 : SearchTree := .node [(10, .node [])]
theorem tree16579 : Closed state16579 := by
  apply closeTree state16579 [] cert16579
  · simp
  · decide
def state16605 := stateFrom [28, 19, 3, 0] 167854120 271059460
def cert16605 : SearchTree := .node [(22, .node [])]
theorem tree16605 : Closed state16605 := by
  apply closeTree state16605 [] cert16605
  · simp
  · decide
def state16621 := stateFrom [29, 19, 3, 0] 201408536 538446850
def cert16621 : SearchTree := .node [(13, .node []), (23, .node [])]
theorem tree16621 : Closed state16621 := by
  apply closeTree state16621 [] cert16621
  · simp
  · decide
end E34C.Sorted30

namespace E34C.Sorted30
set_option maxRecDepth 10000
def state16622 := stateFrom [19, 3, 0] 134299656 526336
def cert16622 : SearchTree := .node [(20, .node [(4, .node []), (5, .node []), (23, .node [])]), (21, .node [(5, .node []), (7, .node [])]), (23, .hole 0), (24, .hole 1), (25, .node []), (28, .hole 2), (29, .hole 3)]
theorem tree16622 : Closed state16622 := by
  apply closeTree state16622 [state16565, state16579, state16605, state16621] cert16622
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree16565
    · exact tree16579
    · exact tree16605
    · exact tree16621
  · decide
def state16624 := stateFrom [24, 3, 0] 136315400 16777280
def cert16624 : SearchTree := .node []
theorem tree16624 : Closed state16624 := by
  apply closeTree state16624 [] cert16624
  · simp
  · decide
def state16625 := stateFrom [3, 0] 134217736 0
def cert16625 : SearchTree := .node [(1, .hole 0), (2, .hole 1), (4, .hole 2), (5, .hole 3), (6, .hole 4), (7, .hole 5), (8, .hole 6), (9, .hole 7), (10, .hole 8), (12, .hole 9), (13, .hole 10), (15, .node [(16, .node [(28, .node [])]), (19, .node [(1, .node []), (2, .node [])]), (21, .node [])]), (16, .hole 11), (18, .hole 12), (19, .hole 13), (21, .node []), (24, .hole 14)]
theorem tree16625 : Closed state16625 := by
  apply closeTree state16625 [state13185, state13719, state14200, state14576, state14934, state15280, state15584, state15692, state15947, state16011, state16232, state16453, state16511, state16622, state16624] cert16625
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree13185
    · exact tree13719
    · exact tree14200
    · exact tree14576
    · exact tree14934
    · exact tree15280
    · exact tree15584
    · exact tree15692
    · exact tree15947
    · exact tree16011
    · exact tree16232
    · exact tree16453
    · exact tree16511
    · exact tree16622
    · exact tree16624
  · decide
def state16736 := stateFrom [9, 1, 5, 0] 100663344 543163138
def cert16736 : SearchTree := .node [(6, .node []), (13, .node []), (14, .node [(27, .node [])]), (20, .node []), (27, .node [])]
theorem tree16736 : Closed state16736 := by
  apply closeTree state16736 [] cert16736
  · simp
  · decide
def state16788 := stateFrom [17, 27, 14, 10, 1, 5, 0] 100802608 687167370
def cert16788 : SearchTree := .node [(12, .node [(21, .node [])]), (21, .node [])]
theorem tree16788 : Closed state16788 := by
  apply closeTree state16788 [] cert16788
  · simp
  · decide
def state16802 := stateFrom [25, 27, 14, 10, 1, 5, 0] 100802608 964284238
def cert16802 : SearchTree := .node [(8, .node []), (12, .node [(21, .node [])]), (21, .node [])]
theorem tree16802 : Closed state16802 := by
  apply closeTree state16802 [] cert16802
  · simp
  · decide
def state16804 := stateFrom [27, 14, 10, 1, 5, 0] 100802608 678512394
def cert16804 : SearchTree := .node [(4, .node [(8, .node []), (21, .node [(29, .node [])]), (29, .node [])]), (13, .node [(8, .node [])]), (17, .hole 0), (25, .hole 1)]
theorem tree16804 : Closed state16804 := by
  apply closeTree state16804 [state16788, state16802] cert16804
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree16788
    · exact tree16802
  · decide
def state16806 := stateFrom [14, 10, 1, 5, 0] 100802608 540100098
def cert16806 : SearchTree := .node [(27, .hole 0)]
theorem tree16806 : Closed state16806 := by
  apply closeTree state16806 [state16804] cert16806
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree16804
  · decide
def state16819 := stateFrom [27, 10, 1, 5, 0] 100802608 678430474
def cert16819 : SearchTree := .node []
theorem tree16819 : Closed state16819 := by
  apply closeTree state16819 [] cert16819
  · simp
  · decide
def state16822 := stateFrom [10, 1, 5, 0] 100663344 540018178
def cert16822 : SearchTree := .node [(6, .node [(14, .node [(17, .node [])]), (23, .node [(17, .node [])])]), (14, .hole 0), (15, .node []), (16, .node []), (23, .node []), (27, .hole 1)]
theorem tree16822 : Closed state16822 := by
  apply closeTree state16822 [state16806, state16819] cert16822
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree16806
    · exact tree16819
  · decide
def state16841 := stateFrom [11, 1, 5, 0] 117440624 538446850
def cert16841 : SearchTree := .node [(7, .node []), (15, .node []), (16, .node [])]
theorem tree16841 : Closed state16841 := by
  apply closeTree state16841 [] cert16841
  · simp
  · decide
def state16854 := stateFrom [12, 1, 5, 0] 109052080 537663490
def cert16854 : SearchTree := .node [(8, .node [])]
theorem tree16854 : Closed state16854 := by
  apply closeTree state16854 [] cert16854
  · simp
  · decide
def state16881 := stateFrom [14, 1, 5, 0] 102761008 537092098
def cert16881 : SearchTree := .node [(6, .node []), (23, .node [])]
theorem tree16881 : Closed state16881 := by
  apply closeTree state16881 [] cert16881
  · simp
  · decide
def state16916 := stateFrom [15, 1, 5, 0] 101712944 536985602
def cert16916 : SearchTree := .node [(6, .node [(11, .node [])]), (11, .node []), (21, .node [])]
theorem tree16916 : Closed state16916 := by
  apply closeTree state16916 [] cert16916
  · simp
  · decide
def state16944 := stateFrom [16, 1, 5, 0] 101189680 536985602
def cert16944 : SearchTree := .node [(6, .node []), (12, .node []), (20, .node []), (21, .node []), (27, .node [])]
theorem tree16944 : Closed state16944 := by
  apply closeTree state16944 [] cert16944
  · simp
  · decide
def state16965 := stateFrom [17, 1, 5, 0] 100929584 537092098
def cert16965 : SearchTree := .node [(13, .node []), (22, .node [])]
theorem tree16965 : Closed state16965 := by
  apply closeTree state16965 [] cert16965
  · simp
  · decide
def state16980 := stateFrom [19, 1, 5, 0] 100745264 537663490
def cert16980 : SearchTree := .node [(15, .node [])]
theorem tree16980 : Closed state16980 := by
  apply closeTree state16980 [] cert16980
  · simp
  · decide
def state17006 := stateFrom [20, 1, 5, 0] 100696112 538446850
def cert17006 : SearchTree := .node [(6, .node []), (16, .node [])]
theorem tree17006 : Closed state17006 := by
  apply closeTree state17006 [] cert17006
  · simp
  · decide
def state17026 := stateFrom [21, 1, 5, 0] 100745264 540018178
def cert17026 : SearchTree := .node [(6, .node []), (15, .node []), (17, .node [])]
theorem tree17026 : Closed state17026 := by
  apply closeTree state17026 [] cert17026
  · simp
  · decide
def state17040 := stateFrom [22, 1, 5, 0] 100802608 543163138
def cert17040 : SearchTree := .node [(27, .node [])]
theorem tree17040 : Closed state17040 := by
  apply closeTree state17040 [] cert17040
  · simp
  · decide
def state17057 := stateFrom [23, 1, 5, 0] 100929584 549454210
def cert17057 : SearchTree := .node [(6, .node []), (19, .node []), (27, .node [])]
theorem tree17057 : Closed state17057 := by
  apply closeTree state17057 [] cert17057
  · simp
  · decide
def state17070 := stateFrom [24, 1, 5, 0] 101189680 562036930
def cert17070 : SearchTree := .node [(20, .node [])]
theorem tree17070 : Closed state17070 := by
  apply closeTree state17070 [] cert17070
  · simp
  · decide
def state17083 := stateFrom [28, 1, 5, 0] 109052080 939524110
def cert17083 : SearchTree := .node []
theorem tree17083 : Closed state17083 := by
  apply closeTree state17083 [] cert17083
  · simp
  · decide
def state17096 := stateFrom [29, 1, 5, 0] 117440624 805306374
def cert17096 : SearchTree := .node []
theorem tree17096 : Closed state17096 := by
  apply closeTree state17096 [] cert17096
  · simp
  · decide
def state17097 := stateFrom [1, 5, 0] 100663344 536870914
def cert17097 : SearchTree := .node [(2, .node [(6, .node []), (7, .node []), (28, .node [])]), (7, .node []), (8, .node [(6, .node [])]), (9, .hole 0), (10, .hole 1), (11, .hole 2), (12, .hole 3), (13, .node []), (14, .hole 4), (15, .hole 5), (16, .hole 6), (17, .hole 7), (19, .hole 8), (20, .hole 9), (21, .hole 10), (22, .hole 11), (23, .hole 12), (24, .hole 13), (28, .hole 14), (29, .hole 15)]
theorem tree17097 : Closed state17097 := by
  apply closeTree state17097 [state16736, state16822, state16841, state16854, state16881, state16916, state16944, state16965, state16980, state17006, state17026, state17040, state17057, state17070, state17083, state17096] cert17097
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree16736
    · exact tree16822
    · exact tree16841
    · exact tree16854
    · exact tree16881
    · exact tree16916
    · exact tree16944
    · exact tree16965
    · exact tree16980
    · exact tree17006
    · exact tree17026
    · exact tree17040
    · exact tree17057
    · exact tree17070
    · exact tree17083
    · exact tree17096
  · decide
def state17199 := stateFrom [8, 2, 5, 0] 167772200 289407300
def cert17199 : SearchTree := .node [(7, .node []), (11, .node []), (13, .node []), (17, .node []), (20, .node []), (23, .node []), (29, .node [])]
theorem tree17199 : Closed state17199 := by
  apply closeTree state17199 [] cert17199
  · simp
  · decide
def state17261 := stateFrom [21, 10, 2, 5, 0] 168298536 275859204
def cert17261 : SearchTree := .node []
theorem tree17261 : Closed state17261 := by
  apply closeTree state17261 [] cert17261
  · simp
  · decide
def state17265 := stateFrom [29, 10, 2, 5, 0] 168298536 827327814
def cert17265 : SearchTree := .node []
theorem tree17265 : Closed state17265 := by
  apply closeTree state17265 [] cert17265
  · simp
  · decide
def state17266 := stateFrom [10, 2, 5, 0] 167772200 273679620
def cert17266 : SearchTree := .node [(6, .node []), (7, .node []), (13, .node [(29, .node [(11, .node [(22, .node [])])])]), (15, .node []), (17, .node []), (21, .hole 0), (29, .hole 1)]
theorem tree17266 : Closed state17266 := by
  apply closeTree state17266 [state17261, state17265] cert17266
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree17261
    · exact tree17265
  · decide
def state17277 := stateFrom [11, 2, 5, 0] 184549480 271059460
def cert17277 : SearchTree := .node [(17, .node []), (26, .node [])]
theorem tree17277 : Closed state17277 := by
  apply closeTree state17277 [] cert17277
  · simp
  · decide
end E34C.Sorted30
