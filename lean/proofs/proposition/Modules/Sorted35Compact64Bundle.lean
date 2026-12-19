import Sorted35Compact62Bundle

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state36246 := stateFrom [15, 7, 5, 0] 9697231908 403734912
def cert36246 : SearchTree := .node [(9, .node []), (11, .node []), (12, .node [(17, .node [(33, .node [(23, .node []), (28, .node [])])])]), (13, .node []), (17, .hole 0), (20, .hole 1), (32, .hole 2)]
theorem tree36246 : Closed state36246 := by
  apply closeTree state36246 [state36231, state36239, state36245] cert36246
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree36231
    · exact tree36239
    · exact tree36245
  · decide
def state36277 := stateFrom [16, 7, 5, 0] 9680455716 336134784
def cert36277 : SearchTree := .node [(1, .node []), (12, .node []), (18, .node []), (20, .node []), (27, .node []), (31, .node [])]
theorem tree36277 : Closed state36277 := by
  apply closeTree state36277 [] cert36277
  · simp
  · decide
def state36301 := stateFrom [17, 7, 5, 0] 9672069156 302384256
def cert36301 : SearchTree := .node [(15, .node []), (19, .node []), (20, .node []), (22, .node []), (29, .node [])]
theorem tree36301 : Closed state36301 := by
  apply closeTree state36301 [] cert36301
  · simp
  · decide
def state36329 := stateFrom [18, 7, 5, 0] 9667878948 285608064
def cert36329 : SearchTree := .node [(12, .node []), (16, .node []), (20, .node [])]
theorem tree36329 : Closed state36329 := by
  apply closeTree state36329 [] cert36329
  · simp
  · decide
def state36364 := stateFrom [19, 7, 5, 0] 9665789988 277418112
def cert36364 : SearchTree := .node [(9, .node []), (17, .node []), (24, .node []), (28, .node [])]
theorem tree36364 : Closed state36364 := by
  apply closeTree state36364 [] cert36364
  · simp
  · decide
def state36451 := stateFrom [32, 26, 23, 21, 7, 5, 0] 13959233580 1067868096
def cert36451 : SearchTree := .node [(13, .node [(27, .node []), (34, .node [])]), (27, .node []), (34, .node [])]
theorem tree36451 : Closed state36451 := by
  apply closeTree state36451 [] cert36451
  · simp
  · decide
def state36462 := stateFrom [33, 26, 23, 21, 7, 5, 0] 13959233580 379999872
def cert36462 : SearchTree := .node [(1, .node [(14, .node [])]), (14, .node []), (17, .node [])]
theorem tree36462 : Closed state36462 := by
  apply closeTree state36462 [] cert36462
  · simp
  · decide
def state36464 := stateFrom [26, 23, 21, 7, 5, 0] 13959233580 346444416
def cert36464 : SearchTree := .node [(30, .node [(11, .node []), (14, .node [(27, .node [])]), (27, .node [])]), (32, .hole 0), (33, .hole 1)]
theorem tree36464 : Closed state36464 := by
  apply closeTree state36464 [state36451, state36462] cert36464
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree36451
    · exact tree36462
  · decide
def state36469 := stateFrom [23, 21, 7, 5, 0] 9664266276 279335040
def cert36469 : SearchTree := .node [(26, .hole 0)]
theorem tree36469 : Closed state36469 := by
  apply closeTree state36469 [state36464] cert36469
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree36464
  · decide
def state36479 := stateFrom [29, 21, 7, 5, 0] 9802686756 824199360
def cert36479 : SearchTree := .node []
theorem tree36479 : Closed state36479 := by
  apply closeTree state36479 [] cert36479
  · simp
  · decide
def state36483 := stateFrom [21, 7, 5, 0] 9664266276 270549120
def cert36483 : SearchTree := .node [(4, .node []), (8, .node []), (9, .node []), (11, .node []), (12, .node []), (18, .node []), (22, .node []), (23, .hole 0), (26, .node []), (29, .hole 1)]
theorem tree36483 : Closed state36483 := by
  apply closeTree state36483 [state36469, state36479] cert36483
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree36469
    · exact tree36479
  · decide
def state36512 := stateFrom [22, 7, 5, 0] 9664069668 273719424
def cert36512 : SearchTree := .node [(4, .node []), (12, .node []), (24, .node []), (25, .node []), (32, .node [])]
theorem tree36512 : Closed state36512 := by
  apply closeTree state36512 [] cert36512
  · simp
  · decide
def state36551 := stateFrom [23, 7, 5, 0] 9664069668 277418112
def cert36551 : SearchTree := .node [(9, .node []), (12, .node []), (15, .node []), (24, .node []), (25, .node []), (28, .node [])]
theorem tree36551 : Closed state36551 := by
  apply closeTree state36551 [] cert36551
  · simp
  · decide
def state36589 := stateFrom [24, 7, 5, 0] 9664266276 285608064
def cert36589 : SearchTree := .node [(8, .node []), (9, .node []), (22, .node []), (23, .node []), (26, .node []), (27, .node []), (28, .node []), (29, .node [])]
theorem tree36589 : Closed state36589 := by
  apply closeTree state36589 [] cert36589
  · simp
  · decide
def state36644 := stateFrom [22, 25, 7, 5, 0] 13959725100 306586752
def cert36644 : SearchTree := .node [(27, .node [(15, .node [(13, .node []), (18, .node [])]), (33, .node [(13, .node []), (18, .node [])])])]
theorem tree36644 : Closed state36644 := by
  apply closeTree state36644 [] cert36644
  · simp
  · decide
def state36660 := stateFrom [25, 7, 5, 0] 9664757796 302384256
def cert36660 : SearchTree := .node [(9, .node []), (12, .node []), (16, .node []), (22, .hole 0), (23, .node []), (27, .node []), (28, .node [])]
theorem tree36660 : Closed state36660 := by
  apply closeTree state36660 [state36644] cert36660
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree36644
  · decide
def state36707 := stateFrom [26, 7, 5, 0] 9665789988 336134784
def cert36707 : SearchTree := .node [(9, .node []), (12, .node []), (24, .node []), (28, .node []), (31, .node [])]
theorem tree36707 : Closed state36707 := by
  apply closeTree state36707 [] cert36707
  · simp
  · decide
def state36730 := stateFrom [27, 7, 5, 0] 9667878948 403734912
def cert36730 : SearchTree := .node [(9, .node []), (17, .node []), (25, .node []), (29, .node []), (32, .node [])]
theorem tree36730 : Closed state36730 := by
  apply closeTree state36730 [] cert36730
  · simp
  · decide
def state36773 := stateFrom [28, 7, 5, 0] 9672069156 270549120
def cert36773 : SearchTree := .node [(9, .node []), (16, .node []), (19, .node []), (26, .node [])]
theorem tree36773 : Closed state36773 := by
  apply closeTree state36773 [] cert36773
  · simp
  · decide
def state36809 := stateFrom [29, 7, 5, 0] 9680455716 809509056
def cert36809 : SearchTree := .node [(9, .node []), (12, .node [(27, .node [])]), (18, .node []), (27, .node []), (31, .node []), (34, .node [])]
theorem tree36809 : Closed state36809 := by
  apply closeTree state36809 [] cert36809
  · simp
  · decide
end E34C.Sorted35

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state36864 := stateFrom [31, 7, 5, 0] 9730785828 2432698512
def cert36864 : SearchTree := .node [(1, .node []), (12, .node []), (16, .node [(29, .node [])]), (19, .node []), (22, .node []), (29, .node []), (34, .node [])]
theorem tree36864 : Closed state36864 := by
  apply closeTree state36864 [] cert36864
  · simp
  · decide
def state36899 := stateFrom [32, 7, 5, 0] 9797894436 4596958344
def cert36899 : SearchTree := .node [(9, .node []), (12, .node []), (15, .node []), (20, .node []), (34, .node [])]
theorem tree36899 : Closed state36899 := by
  apply closeTree state36899 [] cert36899
  · simp
  · decide
def state36962 := stateFrom [34, 7, 5, 0] 10200547428 17582522754
def cert36962 : SearchTree := .node [(1, .node [(4, .node [])]), (4, .node []), (9, .node []), (12, .node []), (28, .node []), (32, .node [])]
theorem tree36962 : Closed state36962 := by
  apply closeTree state36962 [] cert36962
  · simp
  · decide
def state36963 := stateFrom [7, 5, 0] 9663676452 268435584
def cert36963 : SearchTree := .node [(8, .node [(11, .node []), (12, .node []), (13, .node []), (25, .node [])]), (10, .hole 0), (11, .hole 1), (13, .hole 2), (14, .hole 3), (15, .hole 4), (16, .hole 5), (17, .hole 6), (18, .hole 7), (19, .hole 8), (21, .hole 9), (22, .hole 10), (23, .hole 11), (24, .hole 12), (25, .hole 13), (26, .hole 14), (27, .hole 15), (28, .hole 16), (29, .hole 17), (31, .hole 18), (32, .hole 19), (34, .hole 20)]
theorem tree36963 : Closed state36963 := by
  apply closeTree state36963 [state35910, state36005, state36060, state36176, state36246, state36277, state36301, state36329, state36364, state36483, state36512, state36551, state36589, state36660, state36707, state36730, state36773, state36809, state36864, state36899, state36962] cert36963
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree35910
    · exact tree36005
    · exact tree36060
    · exact tree36176
    · exact tree36246
    · exact tree36277
    · exact tree36301
    · exact tree36329
    · exact tree36364
    · exact tree36483
    · exact tree36512
    · exact tree36551
    · exact tree36589
    · exact tree36660
    · exact tree36707
    · exact tree36730
    · exact tree36773
    · exact tree36809
    · exact tree36864
    · exact tree36899
    · exact tree36962
  · decide
def state37001 := stateFrom [28, 17, 3, 12, 10, 5, 0] 1411400352 12944612364
def cert37001 : SearchTree := .node [(2, .node []), (23, .node [])]
theorem tree37001 : Closed state37001 := by
  apply closeTree state37001 [] cert37001
  · simp
  · decide
def state37011 := stateFrom [30, 17, 3, 12, 10, 5, 0] 1411400352 13066745100
def cert37011 : SearchTree := .node [(2, .node []), (16, .node []), (23, .node [])]
theorem tree37011 : Closed state37011 := by
  apply closeTree state37011 [] cert37011
  · simp
  · decide
def state37013 := stateFrom [17, 3, 12, 10, 5, 0] 1411400352 12927243276
def cert37013 : SearchTree := .node [(9, .node [(2, .node []), (16, .node []), (23, .node [])]), (16, .node [(2, .node []), (23, .node [])]), (28, .hole 0), (30, .hole 1)]
theorem tree37013 : Closed state37013 := by
  apply closeTree state37013 [state37001, state37011] cert37013
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree37001
    · exact tree37011
  · decide
def state37021 := stateFrom [3, 12, 10, 5, 0] 1409286816 12926850060
def cert37021 : SearchTree := .node [(17, .hole 0)]
theorem tree37021 : Closed state37021 := by
  apply closeTree state37021 [state37013] cert37021
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree37013
  · decide
def state37091 := stateFrom [16, 31, 17, 12, 10, 5, 0] 1344880800 28581469782
def cert37091 : SearchTree := .node [(2, .node [(11, .node [])]), (9, .node []), (11, .node [(23, .node [])]), (23, .node [(32, .node [])]), (32, .node [])]
theorem tree37091 : Closed state37091 := by
  apply closeTree state37091 [] cert37091
  · simp
  · decide
def state37107 := stateFrom [31, 17, 12, 10, 5, 0] 1344880800 10846869012
def cert37107 : SearchTree := .node [(14, .node [(9, .node [])]), (16, .hole 0), (30, .node [(2, .node []), (9, .node []), (23, .node [])])]
theorem tree37107 : Closed state37107 := by
  apply closeTree state37107 [state37091] cert37107
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree37091
  · decide
def state37128 := stateFrom [28, 32, 17, 12, 10, 5, 0] 1347461280 15226314012
def cert37128 : SearchTree := .node [(6, .node [(8, .node [])]), (8, .node [])]
theorem tree37128 : Closed state37128 := by
  apply closeTree state37128 [] cert37128
  · simp
  · decide
def state37131 := stateFrom [32, 17, 12, 10, 5, 0] 1347461280 13061461260
def cert37131 : SearchTree := .node [(13, .node [(6, .node [(8, .node [])]), (8, .node []), (26, .node [])]), (28, .hole 0)]
theorem tree37131 : Closed state37131 := by
  apply closeTree state37131 [state37128] cert37131
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree37128
  · decide
def state37132 := stateFrom [17, 12, 10, 5, 0] 1342177440 8632275972
def cert37132 : SearchTree := .node [(31, .hole 0), (32, .hole 1)]
theorem tree37132 : Closed state37132 := by
  apply closeTree state37132 [state37107, state37131] cert37132
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree37107
    · exact tree37131
  · decide
def state37146 := stateFrom [27, 12, 10, 5, 0] 1343652000 8770303236
def cert37146 : SearchTree := .node []
theorem tree37146 : Closed state37146 := by
  apply closeTree state37146 [] cert37146
  · simp
  · decide
def state37147 := stateFrom [29, 12, 10, 5, 0] 1343160480 9185532996
def cert37147 : SearchTree := .node []
theorem tree37147 : Closed state37147 := by
  apply closeTree state37147 [] cert37147
  · simp
  · decide
def state37150 := stateFrom [31, 12, 10, 5, 0] 1344880800 10846475796
def cert37150 : SearchTree := .node []
theorem tree37150 : Closed state37150 := by
  apply closeTree state37150 [] cert37150
  · simp
  · decide
def state37151 := stateFrom [32, 12, 10, 5, 0] 1347461280 13061068044
def cert37151 : SearchTree := .node []
theorem tree37151 : Closed state37151 := by
  apply closeTree state37151 [] cert37151
  · simp
  · decide
def state37153 := stateFrom [12, 10, 5, 0] 1342177440 8631882756
def cert37153 : SearchTree := .node [(3, .hole 0), (4, .node []), (9, .node []), (11, .node []), (13, .node []), (15, .node []), (17, .hole 1), (19, .node []), (21, .node []), (23, .node []), (27, .hole 2), (29, .hole 3), (31, .hole 4), (32, .hole 5)]
theorem tree37153 : Closed state37153 := by
  apply closeTree state37153 [state37021, state37132, state37146, state37147, state37150, state37151] cert37153
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree37021
    · exact tree37132
    · exact tree37146
    · exact tree37147
    · exact tree37150
    · exact tree37151
  · decide
def state37154 := stateFrom [10, 5, 0] 1073741856 33555456
def cert37154 : SearchTree := .node [(12, .hole 0)]
theorem tree37154 : Closed state37154 := by
  apply closeTree state37154 [state37153] cert37154
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree37153
  · decide
def state37241 := stateFrom [14, 12, 5, 0] 1409286816 8600440836
def cert37241 : SearchTree := .node [(3, .node []), (17, .node []), (19, .node []), (21, .node []), (23, .node [])]
theorem tree37241 : Closed state37241 := by
  apply closeTree state37241 [] cert37241
  · simp
  · decide
def state37296 := stateFrom [17, 15, 12, 5, 0] 9965667492 4304834568
def cert37296 : SearchTree := .node [(22, .node [(28, .node [(18, .node [(21, .node [])]), (21, .node []), (23, .node [(26, .node [])]), (26, .node [])])])]
theorem tree37296 : Closed state37296 := by
  apply closeTree state37296 [] cert37296
  · simp
  · decide
def state37314 := stateFrom [15, 12, 5, 0] 1375732896 4304441352
def cert37314 : SearchTree := .node [(2, .node []), (8, .node []), (13, .node []), (17, .hole 0), (19, .node []), (20, .node []), (22, .node []), (31, .node [])]
theorem tree37314 : Closed state37314 := by
  apply closeTree state37314 [state37296] cert37314
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree37296
  · decide
def state37355 := stateFrom [16, 12, 5, 0] 1358956704 2156466192
def cert37355 : SearchTree := .node [(1, .node []), (14, .node []), (17, .node []), (21, .node []), (23, .node []), (27, .node []), (34, .node [])]
theorem tree37355 : Closed state37355 := by
  apply closeTree state37355 [] cert37355
  · simp
  · decide
def state37409 := stateFrom [18, 12, 5, 0] 1346379936 545656896
def cert37409 : SearchTree := .node [(4, .node []), (11, .node []), (15, .node []), (17, .node []), (19, .node []), (23, .node []), (25, .node []), (34, .node [])]
theorem tree37409 : Closed state37409 := by
  apply closeTree state37409 [] cert37409
  · simp
  · decide
end E34C.Sorted35
