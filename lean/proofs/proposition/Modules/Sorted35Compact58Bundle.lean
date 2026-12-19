import Sorted35Compact56Bundle

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state32745 := stateFrom [32, 3, 5, 0] 9797894436 4831838280
def cert32745 : SearchTree := .node [(11, .node []), (24, .node []), (28, .node []), (31, .node []), (34, .node [])]
theorem tree32745 : Closed state32745 := by
  apply closeTree state32745 [] cert32745
  · simp
  · decide
def state32802 := stateFrom [34, 3, 5, 0] 10200547428 23622320154
def cert32802 : SearchTree := .node [(1, .node []), (8, .node []), (9, .node []), (28, .node []), (32, .node [])]
theorem tree32802 : Closed state32802 := by
  apply closeTree state32802 [] cert32802
  · simp
  · decide
def state32803 := stateFrom [3, 5, 0] 9663676452 4294967304
def cert32803 : SearchTree := .node [(6, .hole 0), (7, .hole 1), (9, .node [(8, .node [(13, .node [])]), (11, .node []), (13, .node []), (14, .node []), (34, .node [])]), (10, .hole 2), (11, .hole 3), (12, .hole 4), (13, .hole 5), (14, .hole 6), (15, .hole 7), (16, .hole 8), (17, .hole 9), (18, .hole 10), (19, .hole 11), (21, .hole 12), (22, .hole 13), (23, .hole 14), (24, .hole 15), (25, .hole 16), (26, .hole 17), (27, .hole 18), (28, .hole 19), (29, .hole 20), (31, .hole 21), (32, .hole 22), (34, .hole 23)]
theorem tree32803 : Closed state32803 := by
  apply closeTree state32803 [state31132, state31328, state31536, state31588, state31679, state31712, state31756, state31837, state31873, state31901, state31931, state32079, state32139, state32201, state32235, state32329, state32408, state32483, state32526, state32562, state32622, state32716, state32745, state32802] cert32803
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree31132
    · exact tree31328
    · exact tree31536
    · exact tree31588
    · exact tree31679
    · exact tree31712
    · exact tree31756
    · exact tree31837
    · exact tree31873
    · exact tree31901
    · exact tree31931
    · exact tree32079
    · exact tree32139
    · exact tree32201
    · exact tree32235
    · exact tree32329
    · exact tree32408
    · exact tree32483
    · exact tree32526
    · exact tree32562
    · exact tree32622
    · exact tree32716
    · exact tree32745
    · exact tree32802
  · decide
def state32886 := stateFrom [17, 6, 4, 5, 0] 18274592802 11283075156
def cert32886 : SearchTree := .node [(28, .node [])]
theorem tree32886 : Closed state32886 := by
  apply closeTree state32886 [] cert32886
  · simp
  · decide
def state32919 := stateFrom [25, 20, 6, 4, 5, 0] 18256314402 11308926036
def cert32919 : SearchTree := .node [(14, .node [(28, .node []), (33, .node [])]), (16, .node [(2, .node [(17, .node [])]), (17, .node []), (32, .node [])])]
theorem tree32919 : Closed state32919 := by
  apply closeTree state32919 [] cert32919
  · simp
  · decide
def state32925 := stateFrom [20, 6, 4, 5, 0] 18256314402 11275370580
def cert32925 : SearchTree := .node [(25, .hole 0)]
theorem tree32925 : Closed state32925 := by
  apply closeTree state32925 [state32919] cert32925
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree32919
  · decide
def state32931 := stateFrom [21, 6, 4, 5, 0] 18255085602 11276992596
def cert32931 : SearchTree := .node []
theorem tree32931 : Closed state32931 := by
  apply closeTree state32931 [] cert32931
  · simp
  · decide
def state32935 := stateFrom [24, 6, 4, 5, 0] 18255085602 11291658324
def cert32935 : SearchTree := .node []
theorem tree32935 : Closed state32935 := by
  apply closeTree state32935 [] cert32935
  · simp
  · decide
def state32938 := stateFrom [25, 6, 4, 5, 0] 18256314402 11308926036
def cert32938 : SearchTree := .node []
theorem tree32938 : Closed state32938 := by
  apply closeTree state32938 [] cert32938
  · simp
  · decide
def state32941 := stateFrom [26, 6, 4, 5, 0] 18258894882 11343512148
def cert32941 : SearchTree := .node []
theorem tree32941 : Closed state32941 := by
  apply closeTree state32941 [] cert32941
  · simp
  · decide
def state32944 := stateFrom [28, 6, 4, 5, 0] 18274592802 11551117524
def cert32944 : SearchTree := .node []
theorem tree32944 : Closed state32944 := by
  apply closeTree state32944 [] cert32944
  · simp
  · decide
def state32945 := stateFrom [29, 6, 4, 5, 0] 18295559202 11291068500
def cert32945 : SearchTree := .node []
theorem tree32945 : Closed state32945 := by
  apply closeTree state32945 [] cert32945
  · simp
  · decide
def state32946 := stateFrom [31, 6, 4, 5, 0] 18421384482 11341398612
def cert32946 : SearchTree := .node []
theorem tree32946 : Closed state32946 := by
  apply closeTree state32946 [] cert32946
  · simp
  · decide
def state32947 := stateFrom [32, 6, 4, 5, 0] 18589156002 15703474524
def cert32947 : SearchTree := .node []
theorem tree32947 : Closed state32947 := by
  apply closeTree state32947 [] cert32947
  · simp
  · decide
def state32948 := stateFrom [6, 4, 5, 0] 18253611042 11274289236
def cert32948 : SearchTree := .node [(7, .node []), (9, .node []), (11, .node []), (13, .node []), (14, .node []), (15, .node []), (16, .node []), (17, .hole 0), (19, .node []), (20, .hole 1), (21, .hole 2), (24, .hole 3), (25, .hole 4), (26, .hole 5), (28, .hole 6), (29, .hole 7), (31, .hole 8), (32, .hole 9)]
theorem tree32948 : Closed state32948 := by
  apply closeTree state32948 [state32886, state32925, state32931, state32935, state32938, state32941, state32944, state32945, state32946, state32947] cert32948
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree32886
    · exact tree32925
    · exact tree32931
    · exact tree32935
    · exact tree32938
    · exact tree32941
    · exact tree32944
    · exact tree32945
    · exact tree32946
    · exact tree32947
  · decide
def state33063 := stateFrom [13, 8, 4, 5, 0] 22615687722 2285904144
def cert33063 : SearchTree := .node []
theorem tree33063 : Closed state33063 := by
  apply closeTree state33063 [] cert33063
  · simp
  · decide
def state33069 := stateFrom [14, 8, 4, 5, 0] 23119004778 2350924560
def cert33069 : SearchTree := .node []
theorem tree33069 : Closed state33069 := by
  apply closeTree state33069 [] cert33069
  · simp
  · decide
def state33079 := stateFrom [26, 8, 4, 5, 0] 22553174058 2350924560
def cert33079 : SearchTree := .node []
theorem tree33079 : Closed state33079 := by
  apply closeTree state33079 [] cert33079
  · simp
  · decide
def state33083 := stateFrom [33, 8, 4, 5, 0] 23119004778 11140071828
def cert33083 : SearchTree := .node []
theorem tree33083 : Closed state33083 := by
  apply closeTree state33083 [] cert33083
  · simp
  · decide
def state33084 := stateFrom [8, 4, 5, 0] 22548578346 2281701648
def cert33084 : SearchTree := .node [(7, .node [(13, .node [])]), (9, .node [(11, .node [(30, .node [(31, .node [])])]), (14, .node [])]), (11, .node []), (13, .hole 0), (14, .hole 1), (26, .hole 2), (33, .hole 3)]
theorem tree33084 : Closed state33084 := by
  apply closeTree state33084 [state33063, state33069, state33079, state33083] cert33084
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree33063
    · exact tree33069
    · exact tree33079
    · exact tree33083
  · decide
def state33115 := stateFrom [11, 3, 10, 4, 5, 0] 18656264610 15619591260
def cert33115 : SearchTree := .node [(1, .node [(29, .node [])]), (7, .node [(14, .node [])]), (27, .node [(20, .node [(26, .node [])]), (26, .node [])])]
theorem tree33115 : Closed state33115 := by
  apply closeTree state33115 [] cert33115
  · simp
  · decide
def state33125 := stateFrom [3, 10, 4, 5, 0] 18522046626 15602811996
def cert33125 : SearchTree := .node [(11, .hole 0)]
theorem tree33125 : Closed state33125 := by
  apply closeTree state33125 [state33115] cert33125
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree33115
  · decide
def state33176 := stateFrom [12, 9, 10, 4, 5, 0] 31272730926 3061847760
def cert33176 : SearchTree := .node [(33, .node [(28, .node [])])]
theorem tree33176 : Closed state33176 := by
  apply closeTree state33176 [] cert33176
  · simp
  · decide
def state33195 := stateFrom [21, 24, 9, 10, 4, 5, 0] 18256805922 7106141784
def cert33195 : SearchTree := .node [(16, .node [(22, .node [])]), (22, .node [])]
theorem tree33195 : Closed state33195 := by
  apply closeTree state33195 [] cert33195
  · simp
  · decide
def state33200 := stateFrom [24, 9, 10, 4, 5, 0] 18256805922 2802388560
def cert33200 : SearchTree := .node [(1, .node [(2, .node []), (16, .node [(22, .node [])]), (22, .node [])]), (21, .hole 0)]
theorem tree33200 : Closed state33200 := by
  apply closeTree state33200 [state33195] cert33200
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree33195
  · decide
def state33217 := stateFrom [27, 9, 10, 4, 5, 0] 18262396962 2923439952
def cert33217 : SearchTree := .node [(18, .node [(13, .node [])])]
theorem tree33217 : Closed state33217 := by
  apply closeTree state33217 [] cert33217
  · simp
  · decide
def state33221 := stateFrom [9, 10, 4, 5, 0] 18253611042 2785019472
def cert33221 : SearchTree := .node [(11, .node [(1, .node [(29, .node []), (31, .node [])]), (28, .node []), (30, .node [(23, .node []), (31, .node [])])]), (12, .hole 0), (24, .hole 1), (27, .hole 2)]
theorem tree33221 : Closed state33221 := by
  apply closeTree state33221 [state33176, state33200, state33217] cert33221
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree33176
    · exact tree33200
    · exact tree33217
  · decide
def state33265 := stateFrom [24, 10, 4, 5, 0] 18256805922 2735279184
def cert33265 : SearchTree := .node []
theorem tree33265 : Closed state33265 := by
  apply closeTree state33265 [] cert33265
  · simp
  · decide
def state33267 := stateFrom [27, 10, 4, 5, 0] 18262396962 2856330576
def cert33267 : SearchTree := .node []
theorem tree33267 : Closed state33267 := by
  apply closeTree state33267 [] cert33267
  · simp
  · decide
def state33269 := stateFrom [28, 10, 4, 5, 0] 18270783522 2994738384
def cert33269 : SearchTree := .node []
theorem tree33269 : Closed state33269 := by
  apply closeTree state33269 [] cert33269
  · simp
  · decide
def state33272 := stateFrom [10, 4, 5, 0] 18253611042 2717910096
def cert33272 : SearchTree := .node [(3, .hole 0), (7, .node []), (9, .hole 1), (11, .node []), (12, .node []), (13, .node []), (15, .node []), (17, .node []), (19, .node []), (21, .node []), (24, .hole 2), (27, .hole 3), (28, .hole 4)]
theorem tree33272 : Closed state33272 := by
  apply closeTree state33272 [state33125, state33221, state33265, state33267, state33269] cert33272
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree33125
    · exact tree33221
    · exact tree33265
    · exact tree33267
    · exact tree33269
  · decide
def state33329 := stateFrom [11, 4, 5, 0] 18790482018 2432698512
def cert33329 : SearchTree := .node [(3, .node []), (9, .node []), (12, .node []), (16, .node []), (17, .node []), (25, .node []), (33, .node [])]
theorem tree33329 : Closed state33329 := by
  apply closeTree state33329 [] cert33329
  · simp
  · decide
def state33382 := stateFrom [32, 12, 4, 5, 0] 18523127970 6585061656
def cert33382 : SearchTree := .node []
theorem tree33382 : Closed state33382 := by
  apply closeTree state33382 [] cert33382
  · simp
  · decide
def state33383 := stateFrom [12, 4, 5, 0] 18522046626 2290094352
def cert33383 : SearchTree := .node [(3, .node []), (9, .node [(11, .node [])]), (11, .node []), (13, .node []), (17, .node []), (18, .node []), (19, .node []), (32, .hole 0)]
theorem tree33383 : Closed state33383 := by
  apply closeTree state33383 [state33382] cert33383
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree33382
  · decide
end E34C.Sorted35

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state33438 := stateFrom [13, 4, 5, 0] 18387829026 2218795536
def cert33438 : SearchTree := .node [(3, .node []), (7, .node []), (12, .node []), (14, .node []), (18, .node []), (21, .node []), (31, .node [])]
theorem tree33438 : Closed state33438 := by
  apply closeTree state33438 [] cert33438
  · simp
  · decide
def state33469 := stateFrom [14, 4, 5, 0] 18320720418 2183152656
def cert33469 : SearchTree := .node [(13, .node []), (15, .node []), (19, .node []), (20, .node []), (23, .node [])]
theorem tree33469 : Closed state33469 := by
  apply closeTree state33469 [] cert33469
  · simp
  · decide
def state33509 := stateFrom [9, 15, 4, 5, 0] 18824037474 2232453648
def cert33509 : SearchTree := .node [(14, .node [(1, .node [(2, .node [(26, .node [])]), (7, .node [(31, .node [])]), (26, .node []), (31, .node [])])])]
theorem tree33509 : Closed state33509 := by
  apply closeTree state33509 [] cert33509
  · simp
  · decide
def state33546 := stateFrom [15, 4, 5, 0] 18287166498 2165344272
def cert33546 : SearchTree := .node [(3, .node []), (9, .hole 0), (14, .node []), (16, .node []), (20, .node []), (21, .node []), (27, .node []), (29, .node []), (33, .node [])]
theorem tree33546 : Closed state33546 := by
  apply closeTree state33546 [state33509] cert33546
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree33509
  · decide
def state33582 := stateFrom [16, 4, 5, 0] 18270390306 2156466192
def cert33582 : SearchTree := .node [(15, .node [(21, .node []), (33, .node [])]), (17, .node []), (21, .node []), (26, .node []), (33, .node [])]
theorem tree33582 : Closed state33582 := by
  apply closeTree state33582 [] cert33582
  · simp
  · decide
def state33623 := stateFrom [17, 4, 5, 0] 18262003746 2152079376
def cert33623 : SearchTree := .node [(9, .node []), (16, .node []), (18, .node []), (27, .node []), (29, .node []), (33, .node [])]
theorem tree33623 : Closed state33623 := by
  apply closeTree state33623 [] cert33623
  · simp
  · decide
def state33687 := stateFrom [26, 18, 4, 5, 0] 18392031522 2217099792
def cert33687 : SearchTree := .node [(31, .node [(8, .node [(7, .node []), (16, .node [])]), (22, .node [(14, .node [])])])]
theorem tree33687 : Closed state33687 := by
  apply closeTree state33687 [] cert33687
  · simp
  · decide
def state33691 := stateFrom [18, 4, 5, 0] 18257813538 2149990416
def cert33691 : SearchTree := .node [(3, .node []), (17, .node []), (19, .node []), (23, .node []), (26, .hole 0), (31, .node [])]
theorem tree33691 : Closed state33691 := by
  apply closeTree state33691 [state33687] cert33691
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree33687
  · decide
def state33718 := stateFrom [19, 4, 5, 0] 18255724578 2149154832
def cert33718 : SearchTree := .node [(9, .node []), (18, .node []), (25, .node []), (29, .node []), (33, .node [])]
theorem tree33718 : Closed state33718 := by
  apply closeTree state33718 [] cert33718
  · simp
  · decide
def state33745 := stateFrom [21, 4, 5, 0] 18254200866 2149990416
def cert33745 : SearchTree := .node [(20, .node []), (23, .node []), (26, .node [])]
theorem tree33745 : Closed state33745 := by
  apply closeTree state33745 [] cert33745
  · simp
  · decide
def state33781 := stateFrom [23, 4, 5, 0] 18254004258 2156466192
def cert33781 : SearchTree := .node [(3, .node []), (9, .node []), (21, .node []), (24, .node []), (28, .node []), (31, .node [])]
theorem tree33781 : Closed state33781 := by
  apply closeTree state33781 [] cert33781
  · simp
  · decide
def state33812 := stateFrom [24, 4, 5, 0] 18254200866 2165344272
def cert33812 : SearchTree := .node [(3, .node []), (14, .node []), (23, .node []), (25, .node []), (29, .node [])]
theorem tree33812 : Closed state33812 := by
  apply closeTree state33812 [] cert33812
  · simp
  · decide
def state33867 := stateFrom [19, 25, 4, 5, 0] 18791563362 2183742480
def cert33867 : SearchTree := .node [(24, .node [(1, .node [(16, .node []), (21, .node [])]), (15, .node [(16, .node []), (21, .node [])])])]
theorem tree33867 : Closed state33867 := by
  apply closeTree state33867 [] cert33867
  · simp
  · decide
def state33887 := stateFrom [25, 4, 5, 0] 18254692386 2183152656
def cert33887 : SearchTree := .node [(3, .node []), (9, .node []), (19, .hole 0), (23, .node []), (24, .node []), (26, .node []), (32, .node [])]
theorem tree33887 : Closed state33887 := by
  apply closeTree state33887 [state33867] cert33887
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree33867
  · decide
def state33940 := stateFrom [26, 4, 5, 0] 18255724578 2218795536
def cert33940 : SearchTree := .node [(9, .node []), (12, .node []), (15, .node []), (18, .node []), (25, .node []), (27, .node []), (31, .node []), (32, .node [])]
theorem tree33940 : Closed state33940 := by
  apply closeTree state33940 [] cert33940
  · simp
  · decide
def state33984 := stateFrom [14, 27, 4, 5, 0] 18291368994 2359317264
def cert33984 : SearchTree := .node []
theorem tree33984 : Closed state33984 := by
  apply closeTree state33984 [] cert33984
  · simp
  · decide
def state33990 := stateFrom [17, 27, 4, 5, 0] 18291368994 2290487568
def cert33990 : SearchTree := .node []
theorem tree33990 : Closed state33990 := by
  apply closeTree state33990 [] cert33990
  · simp
  · decide
def state33998 := stateFrom [26, 27, 4, 5, 0] 18257813538 2359317264
def cert33998 : SearchTree := .node []
theorem tree33998 : Closed state33998 := by
  apply closeTree state33998 [] cert33998
  · simp
  · decide
def state34000 := stateFrom [28, 27, 4, 5, 0] 18274592802 2558529936
def cert34000 : SearchTree := .node []
theorem tree34000 : Closed state34000 := by
  apply closeTree state34000 [] cert34000
  · simp
  · decide
def state34003 := stateFrom [33, 27, 4, 5, 0] 18794684514 11148464532
def cert34003 : SearchTree := .node []
theorem tree34003 : Closed state34003 := by
  apply closeTree state34003 [] cert34003
  · simp
  · decide
def state34004 := stateFrom [27, 4, 5, 0] 18257813538 2290094352
def cert34004 : SearchTree := .node [(9, .node [(26, .node [(1, .node [(2, .node []), (19, .node [])]), (30, .node [(12, .node []), (29, .node [])])])]), (14, .hole 0), (17, .hole 1), (26, .hole 2), (28, .hole 3), (33, .hole 4)]
theorem tree34004 : Closed state34004 := by
  apply closeTree state34004 [state33984, state33990, state33998, state34000, state34003] cert34004
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree33984
    · exact tree33990
    · exact tree33998
    · exact tree34000
    · exact tree34003
  · decide
end E34C.Sorted35
