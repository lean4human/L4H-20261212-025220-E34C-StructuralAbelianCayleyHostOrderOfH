import Sorted33Compact24Bundle

namespace E34C.Sorted33
set_option maxRecDepth 10000
def state15699 := stateFrom [23, 1, 3, 0] 3222282252 4307553282
def cert15699 : SearchTree := .node [(14, .node []), (21, .node []), (25, .node []), (27, .node [])]
theorem tree15699 : Closed state15699 := by
  apply closeTree state15699 [] cert15699
  · simp
  · decide
def state15728 := stateFrom [24, 1, 3, 0] 3223326732 4320134658
def cert15728 : SearchTree := .node [(13, .node []), (22, .node []), (27, .node []), (29, .node [])]
theorem tree15728 : Closed state15728 := by
  apply closeTree state15728 [] cert15728
  · simp
  · decide
def state15762 := stateFrom [25, 1, 3, 0] 3225421836 4345299714
def cert15762 : SearchTree := .node [(4, .node []), (12, .node []), (13, .node []), (23, .node []), (28, .node []), (32, .node [])]
theorem tree15762 : Closed state15762 := by
  apply closeTree state15762 [] cert15762
  · simp
  · decide
def state15790 := stateFrom [26, 1, 3, 0] 3229615116 4395630978
def cert15790 : SearchTree := .node [(16, .node []), (21, .node []), (24, .node [(29, .node [])]), (29, .node []), (32, .node [])]
theorem tree15790 : Closed state15790 := by
  apply closeTree state15790 [] cert15790
  · simp
  · decide
def state15823 := stateFrom [29, 27, 1, 3, 0] 3506438700 5033165010
def cert15823 : SearchTree := .node [(32, .node [(9, .node [(7, .node [(11, .node [])]), (11, .node [])]), (28, .node [(19, .node [])])])]
theorem tree15823 : Closed state15823 := by
  apply closeTree state15823 [] cert15823
  · simp
  · decide
def state15825 := stateFrom [27, 1, 3, 0] 3238003212 4496294082
def cert15825 : SearchTree := .node [(25, .node []), (29, .hole 0), (32, .node [])]
theorem tree15825 : Closed state15825 := by
  apply closeTree state15825 [state15823] cert15825
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree15823
  · decide
def state15853 := stateFrom [28, 1, 3, 0] 3254780172 4697620578
def cert15853 : SearchTree := .node [(4, .node []), (9, .node []), (20, .node []), (26, .node [])]
theorem tree15853 : Closed state15853 := by
  apply closeTree state15853 [] cert15853
  · simp
  · decide
def state15892 := stateFrom [29, 1, 3, 0] 3288334476 5100273714
def cert15892 : SearchTree := .node [(4, .node []), (8, .node []), (15, .node []), (27, .node []), (32, .node [])]
theorem tree15892 : Closed state15892 := by
  apply closeTree state15892 [] cert15892
  · simp
  · decide
def state15893 := stateFrom [1, 3, 0] 3221225484 4294967298
def cert15893 : SearchTree := .node [(5, .hole 0), (6, .hole 1), (7, .node [(9, .node []), (10, .node []), (11, .node [])]), (8, .hole 2), (9, .hole 3), (10, .node [(4, .node []), (8, .node []), (32, .node [])]), (11, .hole 4), (12, .hole 5), (13, .hole 6), (14, .hole 7), (15, .hole 8), (16, .hole 9), (17, .hole 10), (19, .hole 11), (20, .hole 12), (21, .hole 13), (22, .hole 14), (23, .hole 15), (24, .hole 16), (25, .hole 17), (26, .hole 18), (27, .hole 19), (28, .hole 20), (29, .hole 21)]
theorem tree15893 : Closed state15893 := by
  apply closeTree state15893 [state15078, state15166, state15235, state15286, state15334, state15366, state15402, state15434, state15456, state15477, state15537, state15563, state15603, state15642, state15673, state15699, state15728, state15762, state15790, state15825, state15853, state15892] cert15893
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree15078
    · exact tree15166
    · exact tree15235
    · exact tree15286
    · exact tree15334
    · exact tree15366
    · exact tree15402
    · exact tree15434
    · exact tree15456
    · exact tree15477
    · exact tree15537
    · exact tree15563
    · exact tree15603
    · exact tree15642
    · exact tree15673
    · exact tree15699
    · exact tree15728
    · exact tree15762
    · exact tree15790
    · exact tree15825
    · exact tree15853
    · exact tree15892
  · decide
def state15947 := stateFrom [5, 4, 2, 3, 0] 5368709130 2952790068
def cert15947 : SearchTree := .node [(18, .node []), (21, .node [(14, .node [(15, .node []), (31, .node [])]), (30, .node [(13, .node [])])]), (22, .node [])]
theorem tree15947 : Closed state15947 := by
  apply closeTree state15947 [] cert15947
  · simp
  · decide
def state16022 := stateFrom [16, 4, 2, 3, 0] 5371351050 2685607956
def cert16022 : SearchTree := .node []
theorem tree16022 : Closed state16022 := by
  apply closeTree state16022 [] cert16022
  · simp
  · decide
def state16029 := stateFrom [17, 4, 2, 3, 0] 5370060810 2685091860
def cert16029 : SearchTree := .node []
theorem tree16029 : Closed state16029 := by
  apply closeTree state16029 [] cert16029
  · simp
  · decide
def state16059 := stateFrom [18, 4, 2, 3, 0] 5369446410 2684649492
def cert16059 : SearchTree := .node [(21, .node [(14, .node [(31, .node [])]), (30, .node [(13, .node []), (31, .node [])])])]
theorem tree16059 : Closed state16059 := by
  apply closeTree state16059 [] cert16059
  · simp
  · decide
def state16064 := stateFrom [21, 4, 2, 3, 0] 5369446410 2686750740
def cert16064 : SearchTree := .node []
theorem tree16064 : Closed state16064 := by
  apply closeTree state16064 [] cert16064
  · simp
  · decide
def state16068 := stateFrom [22, 4, 2, 3, 0] 5370060810 2689091604
def cert16068 : SearchTree := .node []
theorem tree16068 : Closed state16068 := by
  apply closeTree state16068 [] cert16068
  · simp
  · decide
def state16072 := stateFrom [24, 4, 2, 3, 0] 5373962250 2703233556
def cert16072 : SearchTree := .node []
theorem tree16072 : Closed state16072 := by
  apply closeTree state16072 [] cert16072
  · simp
  · decide
def state16074 := stateFrom [25, 4, 2, 3, 0] 5379200010 2722105620
def cert16074 : SearchTree := .node []
theorem tree16074 : Closed state16074 := by
  apply closeTree state16074 [] cert16074
  · simp
  · decide
def state16076 := stateFrom [26, 4, 2, 3, 0] 5389683210 2759853204
def cert16076 : SearchTree := .node []
theorem tree16076 : Closed state16076 := by
  apply closeTree state16076 [] cert16076
  · simp
  · decide
def state16077 := stateFrom [27, 4, 2, 3, 0] 5410653450 2835350100
def cert16077 : SearchTree := .node []
theorem tree16077 : Closed state16077 := by
  apply closeTree state16077 [] cert16077
  · simp
  · decide
def state16078 := stateFrom [28, 4, 2, 3, 0] 5452595850 2986344756
def cert16078 : SearchTree := .node []
theorem tree16078 : Closed state16078 := by
  apply closeTree state16078 [] cert16078
  · simp
  · decide
def state16079 := stateFrom [29, 4, 2, 3, 0] 5536481610 2751463572
def cert16079 : SearchTree := .node []
theorem tree16079 : Closed state16079 := by
  apply closeTree state16079 [] cert16079
  · simp
  · decide
def state16080 := stateFrom [4, 2, 3, 0] 5368709130 2684354580
def cert16080 : SearchTree := .node [(5, .hole 0), (7, .node [(10, .node [])]), (9, .node []), (10, .node []), (11, .node []), (13, .node []), (14, .node []), (15, .node []), (16, .hole 1), (17, .hole 2), (18, .hole 3), (21, .hole 4), (22, .hole 5), (24, .hole 6), (25, .hole 7), (26, .hole 8), (27, .hole 9), (28, .hole 10), (29, .hole 11)]
theorem tree16080 : Closed state16080 := by
  apply closeTree state16080 [state15947, state16022, state16029, state16059, state16064, state16068, state16072, state16074, state16076, state16077, state16078, state16079] cert16080
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree15947
    · exact tree16022
    · exact tree16029
    · exact tree16059
    · exact tree16064
    · exact tree16068
    · exact tree16072
    · exact tree16074
    · exact tree16076
    · exact tree16077
    · exact tree16078
    · exact tree16079
  · decide
def state16143 := stateFrom [11, 6, 2, 3, 0] 5653922346 2856323412
def cert16143 : SearchTree := .node []
theorem tree16143 : Closed state16143 := by
  apply closeTree state16143 [] cert16143
  · simp
  · decide
def state16149 := stateFrom [13, 6, 2, 3, 0] 5440014474 2828018772
def cert16149 : SearchTree := .node []
theorem tree16149 : Closed state16149 := by
  apply closeTree state16149 [] cert16149
  · simp
  · decide
def state16157 := stateFrom [17, 6, 2, 3, 0] 5373200394 2819309652
def cert16157 : SearchTree := .node []
theorem tree16157 : Closed state16157 := by
  apply closeTree state16157 [] cert16157
  · simp
  · decide
def state16162 := stateFrom [18, 6, 2, 3, 0] 5371006986 2818867284
def cert16162 : SearchTree := .node []
theorem tree16162 : Closed state16162 := by
  apply closeTree state16162 [] cert16162
  · simp
  · decide
def state16165 := stateFrom [20, 6, 2, 3, 0] 5369544714 2819825748
def cert16165 : SearchTree := .node []
theorem tree16165 : Closed state16165 := by
  apply closeTree state16165 [] cert16165
  · simp
  · decide
def state16167 := stateFrom [22, 6, 2, 3, 0] 5369962506 2823309396
def cert16167 : SearchTree := .node []
theorem tree16167 : Closed state16167 := by
  apply closeTree state16167 [] cert16167
  · simp
  · decide
def state16169 := stateFrom [24, 6, 2, 3, 0] 5373200394 2837451348
def cert16169 : SearchTree := .node []
theorem tree16169 : Closed state16169 := by
  apply closeTree state16169 [] cert16169
  · simp
  · decide
def state16173 := stateFrom [28, 6, 2, 3, 0] 5440014474 3120562548
def cert16173 : SearchTree := .node []
theorem tree16173 : Closed state16173 := by
  apply closeTree state16173 [] cert16173
  · simp
  · decide
def state16174 := stateFrom [6, 2, 3, 0] 5368709130 2818572372
def cert16174 : SearchTree := .node [(5, .node [(20, .node [(15, .node [])]), (22, .node [(17, .node [(14, .node [])])])]), (7, .node []), (9, .node []), (11, .hole 0), (13, .hole 1), (17, .hole 2), (18, .hole 3), (20, .hole 4), (22, .hole 5), (24, .hole 6), (28, .hole 7)]
theorem tree16174 : Closed state16174 := by
  apply closeTree state16174 [state16143, state16149, state16157, state16162, state16165, state16167, state16169, state16173] cert16174
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree16143
    · exact tree16149
    · exact tree16157
    · exact tree16162
    · exact tree16165
    · exact tree16167
    · exact tree16169
    · exact tree16173
  · decide
def state16253 := stateFrom [8, 2, 3, 0] 5637144618 2315256132
def cert16253 : SearchTree := .node [(7, .node []), (9, .node []), (11, .node []), (13, .node [])]
theorem tree16253 : Closed state16253 := by
  apply closeTree state16253 [] cert16253
  · simp
  · decide
def state16309 := stateFrom [22, 9, 2, 3, 0] 5503983690 2236107396
def cert16309 : SearchTree := .node []
theorem tree16309 : Closed state16309 := by
  apply closeTree state16309 [] cert16309
  · simp
  · decide
def state16313 := stateFrom [29, 9, 2, 3, 0] 5503983690 2768241300
def cert16313 : SearchTree := .node []
theorem tree16313 : Closed state16313 := by
  apply closeTree state16313 [] cert16313
  · simp
  · decide
def state16315 := stateFrom [9, 2, 3, 0] 5502926922 2231370372
def cert16315 : SearchTree := .node [(5, .node [(8, .node [(27, .node [(28, .node [])])])]), (8, .node []), (10, .node []), (12, .node []), (15, .node []), (22, .hole 0), (29, .hole 1)]
theorem tree16315 : Closed state16315 := by
  apply closeTree state16315 [state16309, state16313] cert16315
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree16309
    · exact tree16313
  · decide
def state16363 := stateFrom [11, 2, 3, 0] 5402263818 2168457732
def cert16363 : SearchTree := .node [(5, .node []), (10, .node []), (27, .node [])]
theorem tree16363 : Closed state16363 := by
  apply closeTree state16363 [] cert16363
  · simp
  · decide
end E34C.Sorted33

namespace E34C.Sorted33
set_option maxRecDepth 10000
def state16401 := stateFrom [12, 2, 3, 0] 5385486858 2157974532
def cert16401 : SearchTree := .node [(7, .node []), (11, .node []), (13, .node [])]
theorem tree16401 : Closed state16401 := by
  apply closeTree state16401 [] cert16401
  · simp
  · decide
def state16445 := stateFrom [13, 2, 3, 0] 5377098762 2152736772
def cert16445 : SearchTree := .node [(5, .node []), (12, .node []), (14, .node []), (16, .node []), (25, .node [])]
theorem tree16445 : Closed state16445 := by
  apply closeTree state16445 [] cert16445
  · simp
  · decide
def state16484 := stateFrom [14, 2, 3, 0] 5372905482 2150125572
def cert16484 : SearchTree := .node [(5, .node []), (8, .node []), (13, .node []), (15, .node []), (17, .node []), (24, .node [])]
theorem tree16484 : Closed state16484 := by
  apply closeTree state16484 [] cert16484
  · simp
  · decide
def state16514 := stateFrom [15, 2, 3, 0] 5370810378 2148835332
def cert16514 : SearchTree := .node [(5, .node []), (14, .node []), (18, .node []), (25, .node [])]
theorem tree16514 : Closed state16514 := by
  apply closeTree state16514 [] cert16514
  · simp
  · decide
def state16553 := stateFrom [16, 2, 3, 0] 5369765898 2148220932
def cert16553 : SearchTree := .node [(5, .node []), (9, .node []), (15, .node []), (17, .node []), (22, .node []), (29, .node [])]
theorem tree16553 : Closed state16553 := by
  apply closeTree state16553 [] cert16553
  · simp
  · decide
def state16589 := stateFrom [17, 2, 3, 0] 5369249802 2147975172
def cert16589 : SearchTree := .node [(5, .node []), (16, .node []), (21, .node []), (31, .node [])]
theorem tree16589 : Closed state16589 := by
  apply closeTree state16589 [] cert16589
  · simp
  · decide
def state16613 := stateFrom [20, 2, 3, 0] 5368905738 2148835332
def cert16613 : SearchTree := .node [(21, .node []), (23, .node [])]
theorem tree16613 : Closed state16613 := by
  apply closeTree state16613 [] cert16613
  · simp
  · decide
def state16670 := stateFrom [21, 2, 3, 0] 5369004042 2150125572
def cert16670 : SearchTree := .node [(5, .node [(22, .node [])]), (17, .node [(20, .node [(15, .node [])])]), (20, .node []), (22, .node []), (24, .node [])]
theorem tree16670 : Closed state16670 := by
  apply closeTree state16670 [] cert16670
  · simp
  · decide
def state16712 := stateFrom [22, 2, 3, 0] 5369249802 2152736772
def cert16712 : SearchTree := .node [(5, .node [(21, .node [])]), (16, .node []), (18, .node []), (21, .node [])]
theorem tree16712 : Closed state16712 := by
  apply closeTree state16712 [] cert16712
  · simp
  · decide
def state16740 := stateFrom [23, 2, 3, 0] 5369765898 2157974532
def cert16740 : SearchTree := .node [(5, .node []), (22, .node []), (24, .node []), (29, .node [])]
theorem tree16740 : Closed state16740 := by
  apply closeTree state16740 [] cert16740
  · simp
  · decide
def state16777 := stateFrom [24, 2, 3, 0] 5370810378 2168457732
def cert16777 : SearchTree := .node [(5, .node []), (14, .node []), (23, .node []), (25, .node []), (27, .node [])]
theorem tree16777 : Closed state16777 := by
  apply closeTree state16777 [] cert16777
  · simp
  · decide
def state16805 := stateFrom [25, 2, 3, 0] 5372905482 2189427972
def cert16805 : SearchTree := .node [(5, .node []), (13, .node []), (24, .node []), (26, .node [])]
theorem tree16805 : Closed state16805 := by
  apply closeTree state16805 [] cert16805
  · simp
  · decide
def state16835 := stateFrom [26, 2, 3, 0] 5377098762 2231370372
def cert16835 : SearchTree := .node [(5, .node []), (14, .node []), (16, .node []), (25, .node []), (29, .node [])]
theorem tree16835 : Closed state16835 := by
  apply closeTree state16835 [] cert16835
  · simp
  · decide
def state16868 := stateFrom [27, 2, 3, 0] 5385486858 2315256132
def cert16868 : SearchTree := .node [(5, .node []), (11, .node []), (18, .node []), (26, .node []), (31, .node [])]
theorem tree16868 : Closed state16868 := by
  apply closeTree state16868 [] cert16868
  · simp
  · decide
def state16911 := stateFrom [31, 28, 2, 3, 0] 5939134746 2483028132
def cert16911 : SearchTree := .node []
theorem tree16911 : Closed state16911 := by
  apply closeTree state16911 [] cert16911
  · simp
  · decide
def state16912 := stateFrom [28, 2, 3, 0] 5402263818 2483028132
def cert16912 : SearchTree := .node [(5, .node []), (10, .node []), (27, .node [(31, .node [(8, .node [(9, .node []), (12, .node [])])])]), (29, .node []), (31, .hole 0)]
theorem tree16912 : Closed state16912 := by
  apply closeTree state16912 [state16911] cert16912
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree16911
  · decide
def state16942 := stateFrom [29, 2, 3, 0] 5435818122 2818572372
def cert16942 : SearchTree := .node [(5, .node []), (9, .node []), (22, .node []), (28, .node [])]
theorem tree16942 : Closed state16942 := by
  apply closeTree state16942 [] cert16942
  · simp
  · decide
def state16970 := stateFrom [31, 2, 3, 0] 5637144618 2684354580
def cert16970 : SearchTree := .node [(7, .node []), (26, .node [])]
theorem tree16970 : Closed state16970 := by
  apply closeTree state16970 [] cert16970
  · simp
  · decide
def state16971 := stateFrom [2, 3, 0] 5368709130 2147483652
def cert16971 : SearchTree := .node [(4, .hole 0), (6, .hole 1), (7, .node [(8, .node []), (10, .node []), (11, .node []), (31, .node [])]), (8, .hole 2), (9, .hole 3), (10, .node [(9, .node []), (28, .node [])]), (11, .hole 4), (12, .hole 5), (13, .hole 6), (14, .hole 7), (15, .hole 8), (16, .hole 9), (17, .hole 10), (20, .hole 11), (21, .hole 12), (22, .hole 13), (23, .hole 14), (24, .hole 15), (25, .hole 16), (26, .hole 17), (27, .hole 18), (28, .hole 19), (29, .hole 20), (31, .hole 21)]
theorem tree16971 : Closed state16971 := by
  apply closeTree state16971 [state16080, state16174, state16253, state16315, state16363, state16401, state16445, state16484, state16514, state16553, state16589, state16613, state16670, state16712, state16740, state16777, state16805, state16835, state16868, state16912, state16942, state16970] cert16971
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree16080
    · exact tree16174
    · exact tree16253
    · exact tree16315
    · exact tree16363
    · exact tree16401
    · exact tree16445
    · exact tree16484
    · exact tree16514
    · exact tree16553
    · exact tree16589
    · exact tree16613
    · exact tree16670
    · exact tree16712
    · exact tree16740
    · exact tree16777
    · exact tree16805
    · exact tree16835
    · exact tree16868
    · exact tree16912
    · exact tree16942
    · exact tree16970
  · decide
def state16999 := stateFrom [32, 22, 5, 6, 4, 3, 0] 5369200650 3167243508
def cert16999 : SearchTree := .node [(14, .node []), (31, .node [])]
theorem tree16999 : Closed state16999 := by
  apply closeTree state16999 [] cert16999
  · simp
  · decide
def state17000 := stateFrom [22, 5, 6, 4, 3, 0] 5369200650 3091744884
def cert17000 : SearchTree := .node [(15, .node [(31, .node [])]), (16, .node [(31, .node [])]), (17, .node [(14, .node [])]), (32, .hole 0)]
theorem tree17000 : Closed state17000 := by
  apply closeTree state17000 [state16999] cert17000
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree16999
  · decide
def state17017 := stateFrom [5, 6, 4, 3, 0] 5368709130 3087007860
def cert17017 : SearchTree := .node [(22, .hole 0), (23, .node [(16, .node [])])]
theorem tree17017 : Closed state17017 := by
  apply closeTree state17017 [state17000] cert17017
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree17000
  · decide
def state17057 := stateFrom [23, 7, 6, 4, 3, 0] 5369446410 2895127764
def cert17057 : SearchTree := .node [(16, .node [])]
theorem tree17057 : Closed state17057 := by
  apply closeTree state17057 [] cert17057
  · simp
  · decide
end E34C.Sorted33
