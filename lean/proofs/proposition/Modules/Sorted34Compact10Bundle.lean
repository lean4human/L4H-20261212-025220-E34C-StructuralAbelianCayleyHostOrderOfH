import Sorted34Compact8Bundle

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state5189 := stateFrom [16, 15, 3, 1, 0] 12888072198 2152566792
def cert5189 : SearchTree := .node [(17, .node [(20, .node [(6, .node []), (7, .node [])]), (32, .node [(11, .node []), (12, .node [])])])]
theorem tree5189 : Closed state5189 := by
  apply closeTree state5189 [] cert5189
  · simp
  · decide
def state5201 := stateFrom [15, 3, 1, 0] 12885966854 2152239112
def cert5201 : SearchTree := .node [(4, .node []), (5, .node []), (9, .node []), (13, .node []), (16, .hole 0), (17, .node []), (26, .node []), (29, .node [])]
theorem tree5201 : Closed state5201 := by
  apply closeTree state5201 [state5189] cert5201
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5189
  · decide
def state5266 := stateFrom [16, 3, 1, 0] 12885458950 2149916680
def cert5266 : SearchTree := .node [(4, .node []), (5, .node []), (14, .node []), (17, .node [(18, .node [])]), (18, .node []), (22, .node []), (31, .node [])]
theorem tree5266 : Closed state5266 := by
  apply closeTree state5266 [] cert5266
  · simp
  · decide
def state5390 := stateFrom [32, 20, 16, 18, 3, 1, 0] 13960880150 2690502696
def cert5390 : SearchTree := .node [(11, .node []), (28, .node [])]
theorem tree5390 : Closed state5390 := by
  apply closeTree state5390 [] cert5390
  · simp
  · decide
def state5391 := stateFrom [20, 16, 18, 3, 1, 0] 13960880150 2149433352
def cert5391 : SearchTree := .node [(13, .node [(9, .node []), (11, .node []), (26, .node [])]), (30, .node [(26, .node []), (28, .node [])]), (32, .hole 0)]
theorem tree5391 : Closed state5391 := by
  apply closeTree state5391 [state5390] cert5391
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5390
  · decide
def state5398 := stateFrom [16, 18, 3, 1, 0] 12887138310 2148368392
def cert5398 : SearchTree := .node [(20, .hole 0)]
theorem tree5398 : Closed state5398 := by
  apply closeTree state5398 [state5391] cert5398
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5391
  · decide
def state5415 := stateFrom [27, 18, 3, 1, 0] 12935366150 2349695368
def cert5415 : SearchTree := .node [(28, .node [])]
theorem tree5415 : Closed state5415 := by
  apply closeTree state5415 [] cert5415
  · simp
  · decide
def state5421 := stateFrom [18, 3, 1, 0] 12885032966 2148368392
def cert5421 : SearchTree := .node [(4, .node [(5, .node [])]), (5, .node []), (10, .node [(11, .node [])]), (11, .node []), (16, .hole 0), (20, .node []), (27, .hole 1), (28, .node [])]
theorem tree5421 : Closed state5421 := by
  apply closeTree state5421 [state5398, state5415] cert5421
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree5398
    · exact tree5415
  · decide
def state5458 := stateFrom [32, 5, 4, 20, 3, 1, 0] 12885786630 4166144248
def cert5458 : SearchTree := .node [(13, .node [(30, .node [])]), (14, .node [(31, .node [])]), (30, .node []), (31, .node [])]
theorem tree5458 : Closed state5458 := by
  apply closeTree state5458 [] cert5458
  · simp
  · decide
def state5459 := stateFrom [5, 4, 20, 3, 1, 0] 12885786630 3759292472
def cert5459 : SearchTree := .node [(15, .node [(13, .node [(30, .node [])]), (14, .node [(31, .node [])]), (30, .node []), (31, .node [])]), (32, .hole 0)]
theorem tree5459 : Closed state5459 := by
  apply closeTree state5459 [state5458] cert5459
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5458
  · decide
def state5497 := stateFrom [32, 22, 4, 20, 3, 1, 0] 12885786630 4050809976
def cert5497 : SearchTree := .node [(13, .node [(30, .node [])]), (14, .node [(31, .node [])]), (30, .node []), (31, .node [])]
theorem tree5497 : Closed state5497 := by
  apply closeTree state5497 [] cert5497
  · simp
  · decide
def state5498 := stateFrom [22, 4, 20, 3, 1, 0] 12885786630 3228725272
def cert5498 : SearchTree := .node [(15, .node [(13, .node [(30, .node [])]), (14, .node [(31, .node [])]), (30, .node []), (31, .node [])]), (32, .hole 0)]
theorem tree5498 : Closed state5498 := by
  apply closeTree state5498 [state5497] cert5498
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5497
  · decide
def state5505 := stateFrom [4, 20, 3, 1, 0] 12885786630 3222421528
def cert5505 : SearchTree := .node [(5, .hole 0), (22, .hole 1)]
theorem tree5505 : Closed state5505 := by
  apply closeTree state5505 [state5459, state5498] cert5505
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree5459
    · exact tree5498
  · decide
def state5529 := stateFrom [32, 18, 5, 20, 3, 1, 0] 12887564294 3898036408
def cert5529 : SearchTree := .node [(11, .node []), (30, .node [])]
theorem tree5529 : Closed state5529 := by
  apply closeTree state5529 [] cert5529
  · simp
  · decide
def state5530 := stateFrom [18, 5, 20, 3, 1, 0] 12887564294 3759620152
def cert5530 : SearchTree := .node [(13, .node [(11, .node []), (12, .node [])]), (15, .node [(28, .node []), (30, .node [])]), (32, .hole 0)]
theorem tree5530 : Closed state5530 := by
  apply closeTree state5530 [state5529] cert5530
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5529
  · decide
def state5564 := stateFrom [32, 21, 5, 20, 3, 1, 0] 12885786630 3908204728
def cert5564 : SearchTree := .node [(13, .node [(30, .node [])]), (14, .node [(31, .node [])]), (30, .node []), (31, .node [])]
theorem tree5564 : Closed state5564 := by
  apply closeTree state5564 [] cert5564
  · simp
  · decide
def state5565 := stateFrom [21, 5, 20, 3, 1, 0] 12885786630 3761397816
def cert5565 : SearchTree := .node [(15, .node [(13, .node [(30, .node [])]), (14, .node [(31, .node [])]), (30, .node []), (31, .node [])]), (32, .hole 0)]
theorem tree5565 : Closed state5565 := by
  apply closeTree state5565 [state5564] cert5565
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5564
  · decide
def state5571 := stateFrom [5, 20, 3, 1, 0] 12885458950 3759292472
def cert5571 : SearchTree := .node [(18, .hole 0), (21, .hole 1)]
theorem tree5571 : Closed state5571 := by
  apply closeTree state5571 [state5530, state5565] cert5571
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree5530
    · exact tree5565
  · decide
def state5594 := stateFrom [32, 22, 18, 20, 3, 1, 0] 13959200790 2708960296
def cert5594 : SearchTree := .node [(13, .node []), (28, .node [])]
theorem tree5594 : Closed state5594 := by
  apply closeTree state5594 [] cert5594
  · simp
  · decide
def state5595 := stateFrom [22, 18, 20, 3, 1, 0] 13959200790 2155311112
def cert5595 : SearchTree := .node [(15, .node [(11, .node []), (13, .node [])]), (30, .node [(28, .node []), (29, .node [])]), (32, .hole 0)]
theorem tree5595 : Closed state5595 := by
  apply closeTree state5595 [state5594] cert5595
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5594
  · decide
def state5602 := stateFrom [18, 20, 3, 1, 0] 12885458950 2149007368
def cert5602 : SearchTree := .node [(22, .hole 0)]
theorem tree5602 : Closed state5602 := by
  apply closeTree state5602 [state5595] cert5602
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5595
  · decide
def state5638 := stateFrom [32, 22, 21, 20, 3, 1, 0] 12885786630 2717023272
def cert5638 : SearchTree := .node [(13, .node [(30, .node [])]), (14, .node [(31, .node [])]), (30, .node []), (31, .node [])]
theorem tree5638 : Closed state5638 := by
  apply closeTree state5638 [] cert5638
  · simp
  · decide
end E34C.Sorted34

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state5639 := stateFrom [22, 21, 20, 3, 1, 0] 12885786630 2154983432
def cert5639 : SearchTree := .node [(15, .node [(13, .node [(30, .node [])]), (14, .node [(31, .node [])]), (30, .node []), (31, .node [])]), (32, .hole 0)]
theorem tree5639 : Closed state5639 := by
  apply closeTree state5639 [state5638] cert5639
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5638
  · decide
def state5645 := stateFrom [21, 20, 3, 1, 0] 12885786630 2150785032
def cert5645 : SearchTree := .node [(22, .hole 0)]
theorem tree5645 : Closed state5645 := by
  apply closeTree state5645 [state5639] cert5645
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5639
  · decide
def state5658 := stateFrom [20, 3, 1, 0] 12885458950 2148679688
def cert5658 : SearchTree := .node [(4, .hole 0), (5, .hole 1), (18, .hole 2), (21, .hole 3), (22, .node [])]
theorem tree5658 : Closed state5658 := by
  apply closeTree state5658 [state5505, state5571, state5602, state5645] cert5658
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree5505
    · exact tree5571
    · exact tree5602
    · exact tree5645
  · decide
def state5728 := stateFrom [22, 21, 3, 1, 0] 12886523910 2154115080
def cert5728 : SearchTree := .node [(23, .node [(14, .node []), (32, .node [(31, .node [])])])]
theorem tree5728 : Closed state5728 := by
  apply closeTree state5728 [] cert5728
  · simp
  · decide
def state5739 := stateFrom [21, 3, 1, 0] 12885966854 2149916680
def cert5739 : SearchTree := .node [(4, .node [(23, .node [(32, .node [])])]), (7, .node []), (12, .node []), (17, .node []), (22, .hole 0), (23, .node [])]
theorem tree5739 : Closed state5739 := by
  apply closeTree state5739 [state5728] cert5739
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5728
  · decide
def state5777 := stateFrom [5, 22, 3, 1, 0] 12887138310 3762851896
def cert5777 : SearchTree := .node []
theorem tree5777 : Closed state5777 := by
  apply closeTree state5777 [] cert5777
  · simp
  · decide
def state5788 := stateFrom [16, 22, 3, 1, 0] 13155442758 2152566792
def cert5788 : SearchTree := .node []
theorem tree5788 : Closed state5788 := by
  apply closeTree state5788 [] cert5788
  · simp
  · decide
def state5795 := stateFrom [20, 22, 3, 1, 0] 12887138310 2153304072
def cert5795 : SearchTree := .node []
theorem tree5795 : Closed state5795 := by
  apply closeTree state5795 [] cert5795
  · simp
  · decide
def state5821 := stateFrom [23, 22, 3, 1, 0] 12888072198 2160629768
def cert5821 : SearchTree := .node [(24, .node [(13, .node [(12, .node []), (27, .node [])])])]
theorem tree5821 : Closed state5821 := by
  apply closeTree state5821 [] cert5821
  · simp
  · decide
def state5824 := stateFrom [24, 22, 3, 1, 0] 12887007238 2177408008
def cert5824 : SearchTree := .node []
theorem tree5824 : Closed state5824 := by
  apply closeTree state5824 [] cert5824
  · simp
  · decide
def state5830 := stateFrom [22, 3, 1, 0] 12887007238 2152239112
def cert5830 : SearchTree := .node [(4, .node [(5, .node [(32, .node [(15, .node [])])]), (20, .node [(32, .node [(15, .node []), (31, .node [])])])]), (5, .hole 0), (16, .hole 1), (20, .hole 2), (23, .hole 3), (24, .hole 4)]
theorem tree5830 : Closed state5830 := by
  apply closeTree state5830 [state5777, state5788, state5795, state5821, state5824] cert5830
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree5777
    · exact tree5788
    · exact tree5795
    · exact tree5821
    · exact tree5824
  · decide
def state5901 := stateFrom [24, 23, 3, 1, 0] 12891205638 2173717512
def cert5901 : SearchTree := .node [(25, .node [(32, .node [(20, .node []), (31, .node [])])])]
theorem tree5901 : Closed state5901 := by
  apply closeTree state5901 [] cert5901
  · simp
  · decide
def state5908 := stateFrom [23, 3, 1, 0] 12889100294 2156939272
def cert5908 : SearchTree := .node [(4, .node []), (5, .node [(21, .node [(16, .node []), (18, .node [])])]), (11, .node []), (21, .node []), (24, .hole 0), (25, .node [])]
theorem tree5908 : Closed state5908 := by
  apply closeTree state5908 [state5901] cert5908
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5901
  · decide
def state5973 := stateFrom [32, 26, 25, 24, 3, 1, 0] 12897490950 3206555624
def cert5973 : SearchTree := .node [(9, .node []), (10, .node [(20, .node []), (31, .node [])]), (20, .node []), (21, .node [(31, .node [])]), (31, .node [])]
theorem tree5973 : Closed state5973 := by
  apply closeTree state5973 [] cert5973
  · simp
  · decide
def state5974 := stateFrom [26, 25, 24, 3, 1, 0] 12897490950 2267031304
def cert5974 : SearchTree := .node [(11, .node [(9, .node []), (10, .node [])]), (32, .hole 0)]
theorem tree5974 : Closed state5974 := by
  apply closeTree state5974 [state5973] cert5974
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5973
  · decide
def state5976 := stateFrom [25, 24, 3, 1, 0] 12897490950 2199922184
def cert5976 : SearchTree := .node [(26, .hole 0)]
theorem tree5976 : Closed state5976 := by
  apply closeTree state5976 [state5974] cert5976
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5974
  · decide
def state5982 := stateFrom [24, 3, 1, 0] 12893292550 2166367240
def cert5982 : SearchTree := .node [(4, .node []), (5, .node []), (15, .node []), (22, .node []), (25, .hole 0), (26, .node [])]
theorem tree5982 : Closed state5982 := by
  apply closeTree state5982 [state5976] cert5982
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5976
  · decide
def state6043 := stateFrom [26, 25, 3, 1, 0] 12910070790 2252346120
def cert6043 : SearchTree := .node [(27, .node [(10, .node [(9, .node [])])])]
theorem tree6043 : Closed state6043 := by
  apply closeTree state6043 [] cert6043
  · simp
  · decide
def state6047 := stateFrom [25, 3, 1, 0] 12901680134 2185237000
def cert6047 : SearchTree := .node [(4, .node [(27, .node [])]), (5, .node []), (8, .node []), (14, .node []), (23, .node []), (26, .hole 0), (27, .node []), (31, .node [])]
theorem tree6047 : Closed state6047 := by
  apply closeTree state6047 [state6043] cert6047
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6043
  · decide
def state6095 := stateFrom [27, 26, 3, 1, 0] 12935235078 2357201288
def cert6095 : SearchTree := .node [(28, .node [(9, .node [(7, .node []), (8, .node [])])])]
theorem tree6095 : Closed state6095 := by
  apply closeTree state6095 [] cert6095
  · simp
  · decide
def state6098 := stateFrom [26, 3, 1, 0] 12918456838 2222983432
def cert6098 : SearchTree := .node [(4, .node []), (5, .node []), (12, .node []), (24, .node []), (27, .hole 0), (28, .node [])]
theorem tree6098 : Closed state6098 := by
  apply closeTree state6098 [state6095] cert6098
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6095
  · decide
def state6148 := stateFrom [18, 27, 3, 1, 0] 12986123014 2298938504
def cert6148 : SearchTree := .node []
theorem tree6148 : Closed state6148 := by
  apply closeTree state6148 [] cert6148
  · simp
  · decide
def state6153 := stateFrom [25, 27, 3, 1, 0] 12956209414 2332034696
def cert6153 : SearchTree := .node []
theorem tree6153 : Closed state6153 := by
  apply closeTree state6153 [] cert6153
  · simp
  · decide
def state6181 := stateFrom [28, 27, 3, 1, 0] 12985565958 2566915272
def cert6181 : SearchTree := .node [(29, .node [(8, .node [(7, .node [(17, .node [])]), (17, .node [])]), (17, .node [(16, .node [])]), (32, .node [])])]
theorem tree6181 : Closed state6181 := by
  apply closeTree state6181 [] cert6181
  · simp
  · decide
def state6182 := stateFrom [29, 27, 3, 1, 0] 12952011014 3103786216
def cert6182 : SearchTree := .node []
theorem tree6182 : Closed state6182 := by
  apply closeTree state6182 [] cert6182
  · simp
  · decide
def state6183 := stateFrom [27, 3, 1, 0] 12952011014 2298479752
def cert6183 : SearchTree := .node [(4, .node []), (5, .node []), (11, .node [(28, .node []), (29, .node [(18, .node [(20, .node [])])])]), (15, .node []), (18, .hole 0), (25, .hole 1), (28, .hole 2), (29, .hole 3)]
theorem tree6183 : Closed state6183 := by
  apply closeTree state6183 [state6148, state6153, state6181, state6182] cert6183
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree6148
    · exact tree6153
    · exact tree6181
    · exact tree6182
  · decide
def state6261 := stateFrom [29, 28, 3, 1, 0] 13086228870 2986345064
def cert6261 : SearchTree := .node [(30, .node [(7, .node [(6, .node [(15, .node [])]), (14, .node []), (15, .node [])])])]
theorem tree6261 : Closed state6261 := by
  apply closeTree state6261 [] cert6261
  · simp
  · decide
end E34C.Sorted34
