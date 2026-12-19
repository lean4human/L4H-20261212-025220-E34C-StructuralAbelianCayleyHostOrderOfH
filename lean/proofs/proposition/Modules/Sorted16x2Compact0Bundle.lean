import Sorted16x2CompactBase

namespace E34C.Sorted16x2
set_option maxRecDepth 10000
def state97 := stateFrom [6, 2, 1, 0] 2281701514 1409286228
def cert97 : SearchTree := .node [(5, .node []), (9, .node []), (13, .node []), (18, .node []), (19, .node []), (20, .node []), (21, .node []), (29, .node [])]
theorem tree97 : Closed state97 := by
  apply closeTree state97 [] cert97
  · simp
  · decide
def state125 := stateFrom [7, 2, 1, 0] 2214592586 1744830628
def cert125 : SearchTree := .node [(8, .node []), (13, .node []), (28, .node [])]
theorem tree125 : Closed state125 := by
  apply closeTree state125 [] cert125
  · simp
  · decide
def state155 := stateFrom [8, 2, 1, 0] 2181038602 1157628228
def cert155 : SearchTree := .node [(7, .node []), (11, .node []), (17, .node []), (18, .node []), (27, .node [])]
theorem tree155 : Closed state155 := by
  apply closeTree state155 [] cert155
  · simp
  · decide
def state198 := stateFrom [10, 9, 2, 1, 0] 2164261130 1254100612
def cert198 : SearchTree := .node []
theorem tree198 : Closed state198 := by
  apply closeTree state198 [] cert198
  · simp
  · decide
def state205 := stateFrom [17, 9, 2, 1, 0] 2164818186 1241711236
def cert205 : SearchTree := .node []
theorem tree205 : Closed state205 := by
  apply closeTree state205 [] cert205
  · simp
  · decide
def state208 := stateFrom [18, 9, 2, 1, 0] 2172717322 1242350212
def cert208 : SearchTree := .node []
theorem tree208 : Closed state208 := by
  apply closeTree state208 [] cert208
  · simp
  · decide
def state212 := stateFrom [26, 9, 2, 1, 0] 2164818186 1308623556
def cert212 : SearchTree := .node []
theorem tree212 : Closed state212 := by
  apply closeTree state212 [] cert212
  · simp
  · decide
def state214 := stateFrom [9, 2, 1, 0] 2164261130 1241514628
def cert214 : SearchTree := .node [(6, .node [(10, .node [(4, .node [(12, .node [])]), (28, .node [(27, .node [])]), (31, .node [(27, .node [])])])]), (10, .hole 0), (17, .hole 1), (18, .hole 2), (26, .hole 3)]
theorem tree214 : Closed state214 := by
  apply closeTree state214 [state198, state205, state208, state212] cert214
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree198
    · exact tree205
    · exact tree208
    · exact tree212
  · decide
def state260 := stateFrom [10, 2, 1, 0] 2155874314 1094714628
def cert260 : SearchTree := .node [(5, .node []), (6, .node []), (7, .node []), (9, .node []), (13, .node []), (21, .node []), (25, .node [])]
theorem tree260 : Closed state260 := by
  apply closeTree state260 [] cert260
  · simp
  · decide
def state300 := stateFrom [11, 2, 1, 0] 2151678986 1115687428
def cert300 : SearchTree := .node [(5, .node []), (7, .node []), (8, .node []), (12, .node []), (21, .node []), (24, .node [])]
theorem tree300 : Closed state300 := by
  apply closeTree state300 [] cert300
  · simp
  · decide
def state330 := stateFrom [12, 2, 1, 0] 2149589002 1078989828
def cert330 : SearchTree := .node [(5, .node []), (11, .node []), (15, .node []), (25, .node [])]
theorem tree330 : Closed state330 := by
  apply closeTree state330 [] cert330
  · simp
  · decide
def state359 := stateFrom [13, 2, 1, 0] 2148536330 1084237828
def cert359 : SearchTree := .node [(5, .node []), (10, .node []), (14, .node [])]
theorem tree359 : Closed state359 := by
  apply closeTree state359 [] cert359
  · simp
  · decide
def state392 := stateFrom [14, 2, 1, 0] 2148040714 1075073028
def cert392 : SearchTree := .node [(5, .node []), (9, .node []), (13, .node []), (17, .node []), (21, .node []), (25, .node []), (29, .node [])]
theorem tree392 : Closed state392 := by
  apply closeTree state392 [] cert392
  · simp
  · decide
def state422 := stateFrom [15, 2, 1, 0] 2147762186 1076404228
def cert422 : SearchTree := .node [(5, .node []), (12, .node []), (16, .node []), (20, .node []), (29, .node [])]
theorem tree422 : Closed state422 := by
  apply closeTree state422 [] cert422
  · simp
  · decide
def state469 := stateFrom [16, 2, 1, 0] 2147614730 1074085892
def cert469 : SearchTree := .node [(5, .node []), (15, .node [(19, .node [(31, .node [(10, .node []), (27, .node [])])])]), (19, .node []), (21, .node [])]
theorem tree469 : Closed state469 := by
  apply closeTree state469 [] cert469
  · simp
  · decide
def state534 := stateFrom [26, 17, 2, 1, 0] 2172717322 1275756740
def cert534 : SearchTree := .node []
theorem tree534 : Closed state534 := by
  apply closeTree state534 [] cert534
  · simp
  · decide
def state535 := stateFrom [27, 17, 2, 1, 0] 2185299466 1275756740
def cert535 : SearchTree := .node []
theorem tree535 : Closed state535 := by
  apply closeTree state535 [] cert535
  · simp
  · decide
def state537 := stateFrom [29, 17, 2, 1, 0] 2282819722 1879736372
def cert537 : SearchTree := .node []
theorem tree537 : Closed state537 := by
  apply closeTree state537 [] cert537
  · simp
  · decide
def state538 := stateFrom [17, 2, 1, 0] 2147549194 1074429956
def cert538 : SearchTree := .node [(5, .node []), (10, .node []), (11, .node []), (14, .node [(18, .node [(31, .node [])])]), (18, .node []), (20, .node []), (26, .hole 0), (27, .hole 1), (29, .hole 2)]
theorem tree538 : Closed state538 := by
  apply closeTree state538 [state534, state535, state537] cert538
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree534
    · exact tree535
    · exact tree537
  · decide
def state568 := stateFrom [20, 17, 5, 18, 2, 1, 0] 2149093386 1881628724
def cert568 : SearchTree := .node [(7, .node [(23, .node [(24, .node [])])]), (23, .node [])]
theorem tree568 : Closed state568 := by
  apply closeTree state568 [] cert568
  · simp
  · decide
def state581 := stateFrom [17, 5, 18, 2, 1, 0] 2149093386 1879523380
def cert581 : SearchTree := .node [(12, .node [(24, .node [])]), (15, .node [(27, .node []), (28, .node [])]), (20, .hole 0), (31, .node [(11, .node []), (28, .node [])])]
theorem tree581 : Closed state581 := by
  apply closeTree state581 [state568] cert581
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree568
  · decide
def state588 := stateFrom [5, 18, 2, 1, 0] 2148040714 1879392308
def cert588 : SearchTree := .node [(17, .hole 0)]
theorem tree588 : Closed state588 := by
  apply closeTree state588 [state581] cert588
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree581
  · decide
def state643 := stateFrom [28, 21, 17, 18, 2, 1, 0] 2416476186 1719105124
def cert643 : SearchTree := .node [(24, .node [])]
theorem tree643 : Closed state643 := by
  apply closeTree state643 [] cert643
  · simp
  · decide
def state652 := stateFrom [31, 21, 17, 18, 2, 1, 0] 2416476186 1618441252
def cert652 : SearchTree := .node [(12, .node []), (27, .node [])]
theorem tree652 : Closed state652 := by
  apply closeTree state652 [] cert652
  · simp
  · decide
def state653 := stateFrom [21, 17, 18, 2, 1, 0] 2416476186 1077374980
def cert653 : SearchTree := .node [(4, .node [(7, .node [(23, .node [(24, .node [])])]), (23, .node [])]), (15, .node [(11, .node []), (12, .node [])]), (28, .hole 0), (31, .hole 1)]
theorem tree653 : Closed state653 := by
  apply closeTree state653 [state643, state652] cert653
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree643
    · exact tree652
  · decide
def state660 := stateFrom [17, 18, 2, 1, 0] 2148040714 1074216964
def cert660 : SearchTree := .node [(21, .hole 0)]
theorem tree660 : Closed state660 := by
  apply closeTree state660 [state653] cert660
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree653
  · decide
def state675 := stateFrom [18, 2, 1, 0] 2148040714 1074085892
def cert675 : SearchTree := .node [(5, .hole 0), (10, .node []), (11, .node []), (17, .hole 1), (21, .node []), (26, .node []), (27, .node [])]
theorem tree675 : Closed state675 := by
  apply closeTree state675 [state588, state660] cert675
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree588
    · exact tree660
  · decide
end E34C.Sorted16x2

namespace E34C.Sorted16x2
set_option maxRecDepth 10000
def state699 := stateFrom [21, 16, 5, 19, 2, 1, 0] 2149867530 1880854580
def cert699 : SearchTree := .node [(7, .node [(22, .node [(25, .node [])])]), (8, .node []), (22, .node [])]
theorem tree699 : Closed state699 := by
  apply closeTree state699 [] cert699
  · simp
  · decide
def state707 := stateFrom [31, 16, 5, 19, 2, 1, 0] 2149867530 1947963508
def cert707 : SearchTree := .node [(10, .node []), (28, .node [])]
theorem tree707 : Closed state707 := by
  apply closeTree state707 [] cert707
  · simp
  · decide
def state708 := stateFrom [16, 5, 19, 2, 1, 0] 2149867530 1879801908
def cert708 : SearchTree := .node [(13, .node [(10, .node [(27, .node [(28, .node [])])]), (27, .node [])]), (14, .node [(27, .node []), (28, .node [])]), (21, .hole 0), (31, .hole 1)]
theorem tree708 : Closed state708 := by
  apply closeTree state708 [state699, state707] cert708
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree699
    · exact tree707
  · decide
def state715 := stateFrom [5, 19, 2, 1, 0] 2147762186 1879736372
def cert715 : SearchTree := .node [(16, .hole 0)]
theorem tree715 : Closed state715 := by
  apply closeTree state715 [state708] cert715
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree708
  · decide
def state745 := stateFrom [14, 20, 16, 19, 2, 1, 0] 2416197658 1681633380
def cert745 : SearchTree := .node [(10, .node []), (13, .node [])]
theorem tree745 : Closed state745 := by
  apply closeTree state745 [] cert745
  · simp
  · decide
def state752 := stateFrom [28, 20, 16, 19, 2, 1, 0] 2416197658 1706801508
def cert752 : SearchTree := .node [(10, .node [(27, .node [(13, .node [])])]), (27, .node [])]
theorem tree752 : Closed state752 := by
  apply closeTree state752 [] cert752
  · simp
  · decide
def state757 := stateFrom [31, 20, 16, 19, 2, 1, 0] 2416197658 1622915108
def cert757 : SearchTree := .node [(13, .node []), (27, .node [])]
theorem tree757 : Closed state757 := by
  apply closeTree state757 [] cert757
  · simp
  · decide
def state758 := stateFrom [20, 16, 19, 2, 1, 0] 2416197658 1077653508
def cert758 : SearchTree := .node [(4, .node [(7, .node [(22, .node [(25, .node [])])]), (8, .node []), (22, .node [])]), (14, .hole 0), (28, .hole 1), (31, .hole 2)]
theorem tree758 : Closed state758 := by
  apply closeTree state758 [state745, state752, state757] cert758
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree745
    · exact tree752
    · exact tree757
  · decide
def state765 := stateFrom [16, 19, 2, 1, 0] 2147762186 1074495492
def cert765 : SearchTree := .node [(20, .hole 0)]
theorem tree765 : Closed state765 := by
  apply closeTree state765 [state758] cert765
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree758
  · decide
def state780 := stateFrom [19, 2, 1, 0] 2147762186 1074429956
def cert780 : SearchTree := .node [(5, .hole 0), (10, .node []), (11, .node []), (16, .hole 1), (20, .node []), (26, .node []), (27, .node [])]
theorem tree780 : Closed state780 := by
  apply closeTree state780 [state715, state765] cert780
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree715
    · exact tree765
  · decide
def state811 := stateFrom [20, 2, 1, 0] 2149589002 1075073028
def cert811 : SearchTree := .node [(5, .node []), (9, .node []), (15, .node []), (17, .node []), (19, .node []), (23, .node [])]
theorem tree811 : Closed state811 := by
  apply closeTree state811 [] cert811
  · simp
  · decide
def state855 := stateFrom [18, 21, 2, 1, 0] 2148601866 1076682756
def cert855 : SearchTree := .node []
theorem tree855 : Closed state855 := by
  apply closeTree state855 [] cert855
  · simp
  · decide
def state858 := stateFrom [22, 21, 2, 1, 0] 2148536330 1088990212
def cert858 : SearchTree := .node []
theorem tree858 : Closed state858 := by
  apply closeTree state858 [] cert858
  · simp
  · decide
def state863 := stateFrom [21, 2, 1, 0] 2148536330 1076404228
def cert863 : SearchTree := .node [(5, .node []), (9, .node [(14, .node [(7, .node []), (27, .node [(28, .node [])])])]), (14, .node []), (16, .node []), (18, .hole 0), (22, .hole 1)]
theorem tree863 : Closed state863 := by
  apply closeTree state863 [state855, state858] cert863
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree855
    · exact tree858
  · decide
def state910 := stateFrom [22, 2, 1, 0] 2155874314 1078989828
def cert910 : SearchTree := .node [(5, .node []), (6, .node []), (7, .node []), (13, .node []), (21, .node []), (25, .node []), (28, .node []), (29, .node [])]
theorem tree910 : Closed state910 := by
  apply closeTree state910 [] cert910
  · simp
  · decide
def state934 := stateFrom [23, 2, 1, 0] 2151678986 1084237828
def cert934 : SearchTree := .node [(5, .node []), (20, .node []), (24, .node [])]
theorem tree934 : Closed state934 := by
  apply closeTree state934 [] cert934
  · simp
  · decide
def state959 := stateFrom [24, 2, 1, 0] 2181038602 1094714628
def cert959 : SearchTree := .node [(5, .node []), (11, .node []), (17, .node []), (18, .node []), (23, .node []), (27, .node [])]
theorem tree959 : Closed state959 := by
  apply closeTree state959 [] cert959
  · simp
  · decide
def state985 := stateFrom [25, 2, 1, 0] 2164261130 1115687428
def cert985 : SearchTree := .node [(5, .node []), (10, .node []), (17, .node []), (18, .node []), (22, .node []), (26, .node [])]
theorem tree985 : Closed state985 := by
  apply closeTree state985 [] cert985
  · simp
  · decide
def state1022 := stateFrom [26, 2, 1, 0] 2281701514 1157628228
def cert1022 : SearchTree := .node [(5, .node []), (9, .node []), (14, .node []), (15, .node []), (21, .node []), (25, .node []), (29, .node [])]
theorem tree1022 : Closed state1022 := by
  apply closeTree state1022 [] cert1022
  · simp
  · decide
def state1056 := stateFrom [27, 2, 1, 0] 2214592586 1241514628
def cert1056 : SearchTree := .node [(5, .node []), (8, .node []), (14, .node []), (21, .node []), (24, .node []), (28, .node [])]
theorem tree1056 : Closed state1056 := by
  apply closeTree state1056 [] cert1056
  · simp
  · decide
def state1084 := stateFrom [28, 2, 1, 0] 2684354602 1409286228
def cert1084 : SearchTree := .node [(7, .node []), (13, .node []), (25, .node []), (27, .node [])]
theorem tree1084 : Closed state1084 := by
  apply closeTree state1084 [] cert1084
  · simp
  · decide
def state1112 := stateFrom [29, 2, 1, 0] 2415919130 1744830628
def cert1112 : SearchTree := .node [(6, .node []), (13, .node []), (25, .node []), (26, .node [])]
theorem tree1112 : Closed state1112 := by
  apply closeTree state1112 [] cert1112
  · simp
  · decide
def state1161 := stateFrom [24, 29, 5, 30, 2, 1, 0] 2298478986 1986012788
def cert1161 : SearchTree := .node [(16, .node []), (23, .node [])]
theorem tree1161 : Closed state1161 := by
  apply closeTree state1161 [] cert1161
  · simp
  · decide
def state1169 := stateFrom [27, 29, 5, 30, 2, 1, 0] 2298478986 1983907444
def cert1169 : SearchTree := .node [(19, .node []), (20, .node [])]
theorem tree1169 : Closed state1169 := by
  apply closeTree state1169 [] cert1169
  · simp
  · decide
def state1170 := stateFrom [29, 5, 30, 2, 1, 0] 2298478986 1879048244
def cert1170 : SearchTree := .node [(7, .node [(12, .node []), (15, .node [])]), (8, .node [(11, .node []), (16, .node [])]), (24, .hole 0), (27, .hole 1)]
theorem tree1170 : Closed state1170 := by
  apply closeTree state1170 [state1161, state1169] cert1170
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree1161
    · exact tree1169
  · decide
def state1171 := stateFrom [5, 30, 2, 1, 0] 2281701514 1879048244
def cert1171 : SearchTree := .node [(29, .hole 0)]
theorem tree1171 : Closed state1171 := by
  apply closeTree state1171 [state1170] cert1171
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1170
  · decide
end E34C.Sorted16x2
