import Sorted35Compact72Bundle

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state42019 := stateFrom [25, 18, 3, 7, 0] 2436901008 4329997320
def cert42019 : SearchTree := .node []
theorem tree42019 : Closed state42019 := by
  apply closeTree state42019 [] cert42019
  · simp
  · decide
def state42021 := stateFrom [26, 18, 3, 7, 0] 2575309200 4364141064
def cert42021 : SearchTree := .node []
theorem tree42021 : Closed state42021 := by
  apply closeTree state42021 [] cert42021
  · simp
  · decide
def state42037 := stateFrom [27, 18, 3, 7, 0] 2499807888 4430659848
def cert42037 : SearchTree := .node [(29, .node [(2, .node []), (24, .node [(13, .node [])])])]
theorem tree42037 : Closed state42037 := by
  apply closeTree state42037 [] cert42037
  · simp
  · decide
def state42039 := stateFrom [29, 18, 3, 7, 0] 2499807888 4837515336
def cert42039 : SearchTree := .node []
theorem tree42039 : Closed state42039 := by
  apply closeTree state42039 [] cert42039
  · simp
  · decide
def state42041 := stateFrom [32, 18, 3, 7, 0] 2971683024 4329997320
def cert42041 : SearchTree := .node []
theorem tree42041 : Closed state42041 := by
  apply closeTree state42041 [] cert42041
  · simp
  · decide
def state42042 := stateFrom [34, 18, 3, 7, 0] 2433288336 21610529034
def cert42042 : SearchTree := .node []
theorem tree42042 : Closed state42042 := by
  apply closeTree state42042 [] cert42042
  · simp
  · decide
def state42043 := stateFrom [18, 3, 7, 0] 2432698512 4296441864
def cert42043 : SearchTree := .node [(10, .node []), (16, .node []), (17, .node []), (22, .node [(34, .node [(4, .node [(8, .node [])]), (12, .node [])])]), (25, .hole 0), (26, .hole 1), (27, .hole 2), (29, .hole 3), (32, .hole 4), (34, .hole 5)]
theorem tree42043 : Closed state42043 := by
  apply closeTree state42043 [state42019, state42021, state42037, state42039, state42041, state42042] cert42043
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree42019
    · exact tree42021
    · exact tree42037
    · exact tree42039
    · exact tree42041
    · exact tree42042
  · decide
def state42095 := stateFrom [15, 19, 3, 7, 0] 2424311952 4430856456
def cert42095 : SearchTree := .node [(26, .node [(24, .node [(13, .node []), (20, .node [])]), (28, .node [(16, .node []), (21, .node [])])])]
theorem tree42095 : Closed state42095 := by
  apply closeTree state42095 [] cert42095
  · simp
  · decide
def state42132 := stateFrom [32, 19, 3, 7, 0] 2965385424 4329112584
def cert42132 : SearchTree := .node []
theorem tree42132 : Closed state42132 := by
  apply closeTree state42132 [] cert42132
  · simp
  · decide
def state42133 := stateFrom [33, 19, 3, 7, 0] 3500167344 12952601100
def cert42133 : SearchTree := .node []
theorem tree42133 : Closed state42133 := by
  apply closeTree state42133 [] cert42133
  · simp
  · decide
def state42134 := stateFrom [34, 19, 3, 7, 0] 2425393296 21609644298
def cert42134 : SearchTree := .node []
theorem tree42134 : Closed state42134 := by
  apply closeTree state42134 [] cert42134
  · simp
  · decide
def state42135 := stateFrom [19, 3, 7, 0] 2424311952 4295557128
def cert42135 : SearchTree := .node [(8, .node []), (10, .node []), (15, .hole 0), (17, .node []), (18, .node [(26, .node [])]), (24, .node []), (26, .node [(33, .node [])]), (32, .hole 1), (33, .hole 2), (34, .hole 3)]
theorem tree42135 : Closed state42135 := by
  apply closeTree state42135 [state42095, state42132, state42133, state42134] cert42135
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree42095
    · exact tree42132
    · exact tree42133
    · exact tree42134
  · decide
def state42173 := stateFrom [16, 20, 3, 7, 0] 2420121744 4364141064
def cert42173 : SearchTree := .node [(27, .node [(4, .node []), (22, .node [(15, .node []), (26, .node [])]), (28, .node [(17, .node []), (21, .node [])])])]
theorem tree42173 : Closed state42173 := by
  apply closeTree state42173 [] cert42173
  · simp
  · decide
def state42195 := stateFrom [20, 3, 7, 0] 2420121744 4296441864
def cert42195 : SearchTree := .node [(16, .hole 0), (24, .node [(34, .node [])]), (27, .node []), (33, .node []), (34, .node [])]
theorem tree42195 : Closed state42195 := by
  apply closeTree state42195 [state42173] cert42195
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree42173
  · decide
def state42242 := stateFrom [18, 22, 3, 7, 0] 2417000592 4316932104
def cert42242 : SearchTree := .node [(26, .node [(4, .node []), (8, .node [(16, .node [])])])]
theorem tree42242 : Closed state42242 := by
  apply closeTree state42242 [] cert42242
  · simp
  · decide
def state42261 := stateFrom [30, 22, 3, 7, 0] 2551218576 5381894184
def cert42261 : SearchTree := .node []
theorem tree42261 : Closed state42261 := by
  apply closeTree state42261 [] cert42261
  · simp
  · decide
def state42263 := stateFrom [34, 22, 3, 7, 0] 2425393296 21613846794
def cert42263 : SearchTree := .node []
theorem tree42263 : Closed state42263 := by
  apply closeTree state42263 [] cert42263
  · simp
  · decide
def state42264 := stateFrom [22, 3, 7, 0] 2417000592 4299759624
def cert42264 : SearchTree := .node [(2, .node [(30, .node [])]), (10, .node [(18, .node [])]), (18, .hole 0), (23, .node [(30, .node [])]), (26, .node []), (29, .node []), (30, .hole 1), (34, .hole 2)]
theorem tree42264 : Closed state42264 := by
  apply closeTree state42264 [state42242, state42261, state42263] cert42264
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree42242
    · exact tree42261
    · exact tree42263
  · decide
def state42318 := stateFrom [27, 23, 3, 7, 0] 2433288336 4438659336
def cert42318 : SearchTree := .node [(34, .node [(24, .node [(17, .node [])]), (28, .node [])])]
theorem tree42318 : Closed state42318 := by
  apply closeTree state42318 [] cert42318
  · simp
  · decide
def state42324 := stateFrom [23, 3, 7, 0] 2416509072 4304441352
def cert42324 : SearchTree := .node [(10, .node []), (13, .node []), (22, .node [(30, .node [])]), (27, .hole 0), (30, .node []), (34, .node [])]
theorem tree42324 : Closed state42324 := by
  apply closeTree state42324 [state42318] cert42324
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree42318
  · decide
def state42344 := stateFrom [24, 3, 7, 0] 2416312464 4313860104
def cert42344 : SearchTree := .node [(20, .node []), (34, .node [])]
theorem tree42344 : Closed state42344 := by
  apply closeTree state42344 [] cert42344
  · simp
  · decide
def state42375 := stateFrom [25, 3, 7, 0] 2416312464 4332725256
def cert42375 : SearchTree := .node [(10, .node []), (21, .node []), (27, .node []), (29, .node []), (32, .node []), (34, .node [])]
theorem tree42375 : Closed state42375 := by
  apply closeTree state42375 [] cert42375
  · simp
  · decide
def state42437 := stateFrom [16, 30, 22, 26, 3, 7, 0] 2550727056 6022035048
def cert42437 : SearchTree := .node [(12, .node [(24, .node [])]), (24, .node [])]
theorem tree42437 : Closed state42437 := by
  apply closeTree state42437 [] cert42437
  · simp
  · decide
def state42447 := stateFrom [30, 22, 26, 3, 7, 0] 2550727056 5449495080
def cert42447 : SearchTree := .node [(4, .node [(12, .node []), (20, .node [])]), (8, .node [(12, .node [])]), (16, .hole 0), (27, .node [(20, .node [])])]
theorem tree42447 : Closed state42447 := by
  apply closeTree state42447 [state42437] cert42447
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree42437
  · decide
def state42449 := stateFrom [22, 26, 3, 7, 0] 2416509072 4375753224
def cert42449 : SearchTree := .node [(30, .hole 0)]
theorem tree42449 : Closed state42449 := by
  apply closeTree state42449 [state42447] cert42449
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree42447
  · decide
def state42462 := stateFrom [33, 26, 3, 7, 0] 3490250928 12960403980
def cert42462 : SearchTree := .node []
theorem tree42462 : Closed state42462 := by
  apply closeTree state42462 [] cert42462
  · simp
  · decide
def state42463 := stateFrom [26, 3, 7, 0] 2416509072 4370469384
def cert42463 : SearchTree := .node [(10, .node [(18, .node []), (30, .node [])]), (18, .node []), (22, .hole 0), (24, .node []), (27, .node []), (30, .node []), (32, .node []), (33, .hole 1)]
theorem tree42463 : Closed state42463 := by
  apply closeTree state42463 [state42449, state42462] cert42463
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree42449
    · exact tree42462
  · decide
def state42499 := stateFrom [27, 3, 7, 0] 2417000592 4445964552
def cert42499 : SearchTree := .node [(10, .node []), (13, .node []), (18, .node []), (23, .node []), (26, .node []), (29, .node []), (34, .node [])]
theorem tree42499 : Closed state42499 := by
  apply closeTree state42499 [] cert42499
  · simp
  · decide
def state42554 := stateFrom [33, 29, 3, 7, 0] 3493863600 13488882252
def cert42554 : SearchTree := .node []
theorem tree42554 : Closed state42554 := by
  apply closeTree state42554 [] cert42554
  · simp
  · decide
def state42555 := stateFrom [34, 29, 3, 7, 0] 3493863600 22213034826
def cert42555 : SearchTree := .node []
theorem tree42555 : Closed state42555 := by
  apply closeTree state42555 [] cert42555
  · simp
  · decide
end E34C.Sorted35

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state42556 := stateFrom [29, 3, 7, 0] 2420121744 4898947656
def cert42556 : SearchTree := .node [(1, .node []), (2, .node []), (10, .node []), (16, .node [(27, .node [(24, .node [])])]), (25, .node []), (27, .node []), (33, .hole 0), (34, .hole 1)]
theorem tree42556 : Closed state42556 := by
  apply closeTree state42556 [state42554, state42555] cert42556
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree42554
    · exact tree42555
  · decide
def state42611 := stateFrom [18, 30, 3, 7, 0] 2425393296 5520099624
def cert42611 : SearchTree := .node [(34, .node [(4, .node [(8, .node [])]), (12, .node [(8, .node [])]), (16, .node [(32, .node [])])])]
theorem tree42611 : Closed state42611 := by
  apply closeTree state42611 [] cert42611
  · simp
  · decide
def state42620 := stateFrom [30, 3, 7, 0] 2424311952 5502927144
def cert42620 : SearchTree := .node [(2, .node []), (10, .node [(34, .node [])]), (18, .hole 0), (26, .node []), (34, .node [])]
theorem tree42620 : Closed state42620 := by
  apply closeTree state42620 [state42611] cert42620
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree42611
  · decide
def state42679 := stateFrom [22, 32, 3, 7, 0] 2450064528 4837122120
def cert42679 : SearchTree := .node []
theorem tree42679 : Closed state42679 := by
  apply closeTree state42679 [] cert42679
  · simp
  · decide
def state42681 := stateFrom [24, 32, 3, 7, 0] 2585806224 4849010760
def cert42681 : SearchTree := .node []
theorem tree42681 : Closed state42681 := by
  apply closeTree state42681 [] cert42681
  · simp
  · decide
def state42685 := stateFrom [34, 32, 3, 7, 0] 11039409300 22145925450
def cert42685 : SearchTree := .node []
theorem tree42685 : Closed state42685 := by
  apply closeTree state42685 [] cert42685
  · simp
  · decide
def state42686 := stateFrom [32, 3, 7, 0] 2449474704 4831838280
def cert42686 : SearchTree := .node [(1, .node [(34, .node [(2, .node [(12, .node [])]), (33, .node [])])]), (13, .node []), (18, .node []), (21, .node []), (22, .hole 0), (24, .hole 1), (34, .hole 2)]
theorem tree42686 : Closed state42686 := by
  apply closeTree state42686 [state42679, state42681, state42685] cert42686
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree42679
    · exact tree42681
    · exact tree42685
  · decide
def state42731 := stateFrom [33, 3, 7, 0] 2483028624 13958643756
def cert42731 : SearchTree := .node [(2, .node []), (12, .node []), (17, .node []), (18, .node []), (24, .node []), (29, .node [])]
theorem tree42731 : Closed state42731 := by
  apply closeTree state42731 [] cert42731
  · simp
  · decide
def state42732 := stateFrom [3, 7, 0] 2415919248 4294967304
def cert42732 : SearchTree := .node [(6, .hole 0), (8, .hole 1), (9, .hole 2), (11, .hole 3), (12, .hole 4), (13, .node [(8, .node []), (9, .node []), (17, .node []), (27, .node []), (32, .node []), (34, .node [])]), (14, .hole 5), (15, .hole 6), (16, .hole 7), (17, .hole 8), (18, .hole 9), (19, .hole 10), (20, .hole 11), (22, .hole 12), (23, .hole 13), (24, .hole 14), (25, .hole 15), (26, .hole 16), (27, .hole 17), (29, .hole 18), (30, .hole 19), (32, .hole 20), (33, .hole 21)]
theorem tree42732 : Closed state42732 := by
  apply closeTree state42732 [state41330, state41414, state41467, state41600, state41659, state41897, state41921, state41958, state41980, state42043, state42135, state42195, state42264, state42324, state42344, state42375, state42463, state42499, state42556, state42620, state42686, state42731] cert42732
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree41330
    · exact tree41414
    · exact tree41467
    · exact tree41600
    · exact tree41659
    · exact tree41897
    · exact tree41921
    · exact tree41958
    · exact tree41980
    · exact tree42043
    · exact tree42135
    · exact tree42195
    · exact tree42264
    · exact tree42324
    · exact tree42344
    · exact tree42375
    · exact tree42463
    · exact tree42499
    · exact tree42556
    · exact tree42620
    · exact tree42686
    · exact tree42731
  · decide
def state42831 := stateFrom [6, 4, 7, 0] 21743272074 11274289236
def cert42831 : SearchTree := .node [(5, .node []), (9, .node []), (11, .node []), (13, .node []), (25, .node [])]
theorem tree42831 : Closed state42831 := by
  apply closeTree state42831 [] cert42831
  · simp
  · decide
def state42874 := stateFrom [9, 8, 4, 7, 0] 22817013930 10938745620
def cert42874 : SearchTree := .node []
theorem tree42874 : Closed state42874 := by
  apply closeTree state42874 [] cert42874
  · simp
  · decide
def state42896 := stateFrom [11, 8, 4, 7, 0] 21743272074 2298480912
def cert42896 : SearchTree := .node [(13, .node []), (18, .node [])]
theorem tree42896 : Closed state42896 := by
  apply closeTree state42896 [] cert42896
  · simp
  · decide
def state42903 := stateFrom [13, 8, 4, 7, 0] 22884123306 2822775120
def cert42903 : SearchTree := .node []
theorem tree42903 : Closed state42903 := by
  apply closeTree state42903 [] cert42903
  · simp
  · decide
def state42912 := stateFrom [15, 8, 4, 7, 0] 21760051338 2282782992
def cert42912 : SearchTree := .node []
theorem tree42912 : Closed state42912 := by
  apply closeTree state42912 [] cert42912
  · simp
  · decide
def state42918 := stateFrom [18, 8, 4, 7, 0] 21778941066 2298874128
def cert42918 : SearchTree := .node []
theorem tree42918 : Closed state42918 := by
  apply closeTree state42918 [] cert42918
  · simp
  · decide
def state42925 := stateFrom [22, 8, 4, 7, 0] 21745778826 2286985488
def cert42925 : SearchTree := .node []
theorem tree42925 : Closed state42925 := by
  apply closeTree state42925 [] cert42925
  · simp
  · decide
def state42930 := stateFrom [27, 8, 4, 7, 0] 21752254602 2282782992
def cert42930 : SearchTree := .node []
theorem tree42930 : Closed state42930 := by
  apply closeTree state42930 [] cert42930
  · simp
  · decide
def state42931 := stateFrom [29, 8, 4, 7, 0] 21778941066 2822775120
def cert42931 : SearchTree := .node []
theorem tree42931 : Closed state42931 := by
  apply closeTree state42931 [] cert42931
  · simp
  · decide
def state42933 := stateFrom [33, 8, 4, 7, 0] 22313698506 10938745620
def cert42933 : SearchTree := .node []
theorem tree42933 : Closed state42933 := by
  apply closeTree state42933 [] cert42933
  · simp
  · decide
def state42934 := stateFrom [8, 4, 7, 0] 21743272074 2281701648
def cert42934 : SearchTree := .node [(5, .node [(11, .node [(28, .node [(21, .node []), (31, .node [])]), (29, .node [(23, .node []), (30, .node [])])])]), (9, .hole 0), (11, .hole 1), (13, .hole 2), (15, .hole 3), (18, .hole 4), (22, .hole 5), (27, .hole 6), (29, .hole 7), (33, .hole 8)]
theorem tree42934 : Closed state42934 := by
  apply closeTree state42934 [state42874, state42896, state42903, state42912, state42918, state42925, state42930, state42931, state42933] cert42934
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree42874
    · exact tree42896
    · exact tree42903
    · exact tree42912
    · exact tree42918
    · exact tree42925
    · exact tree42930
    · exact tree42931
    · exact tree42933
  · decide
def state42999 := stateFrom [9, 4, 7, 0] 13153337484 3288334896
def cert42999 : SearchTree := .node [(1, .node []), (6, .node []), (11, .node [(12, .node [])]), (12, .node []), (16, .node []), (25, .node [])]
theorem tree42999 : Closed state42999 := by
  apply closeTree state42999 [] cert42999
  · simp
  · decide
def state43056 := stateFrom [12, 10, 4, 7, 0] 13287555468 3800044656
def cert43056 : SearchTree := .node []
theorem tree43056 : Closed state43056 := by
  apply closeTree state43056 [] cert43056
  · simp
  · decide
def state43066 := stateFrom [13, 10, 4, 7, 0] 4630512264 2722112592
def cert43066 : SearchTree := .node []
theorem tree43066 : Closed state43066 := by
  apply closeTree state43066 [] cert43066
  · simp
  · decide
def state43071 := stateFrom [15, 10, 4, 7, 0] 5653924008 2853209424
def cert43071 : SearchTree := .node []
theorem tree43071 : Closed state43071 := by
  apply closeTree state43071 [] cert43071
  · simp
  · decide
def state43078 := stateFrom [17, 10, 4, 7, 0] 4567605384 2718303312
def cert43078 : SearchTree := .node []
theorem tree43078 : Closed state43078 := by
  apply closeTree state43078 [] cert43078
  · simp
  · decide
def state43082 := stateFrom [18, 10, 4, 7, 0] 4699734408 2735082576
def cert43082 : SearchTree := .node []
theorem tree43082 : Closed state43082 := by
  apply closeTree state43082 [] cert43082
  · simp
  · decide
def state43087 := stateFrom [19, 10, 4, 7, 0] 4631593608 2726892624
def cert43087 : SearchTree := .node []
theorem tree43087 : Closed state43087 := by
  apply closeTree state43087 [] cert43087
  · simp
  · decide
def state43091 := stateFrom [21, 10, 4, 7, 0] 4580575368 2720023632
def cert43091 : SearchTree := .node []
theorem tree43091 : Closed state43091 := by
  apply closeTree state43091 [] cert43091
  · simp
  · decide
def state43095 := stateFrom [24, 10, 4, 7, 0] 4566597768 2735082576
def cert43095 : SearchTree := .node []
theorem tree43095 : Closed state43095 := by
  apply closeTree state43095 [] cert43095
  · simp
  · decide
def state43097 := stateFrom [25, 10, 4, 7, 0] 4566597768 2718303312
def cert43097 : SearchTree := .node []
theorem tree43097 : Closed state43097 := by
  apply closeTree state43097 [] cert43097
  · simp
  · decide
def state43100 := stateFrom [30, 10, 4, 7, 0] 4631593608 3800044656
def cert43100 : SearchTree := .node []
theorem tree43100 : Closed state43100 := by
  apply closeTree state43100 [] cert43100
  · simp
  · decide
def state43101 := stateFrom [31, 10, 4, 7, 0] 4699734408 2734689360
def cert43101 : SearchTree := .node []
theorem tree43101 : Closed state43101 := by
  apply closeTree state43101 [] cert43101
  · simp
  · decide
def state43102 := stateFrom [34, 10, 4, 7, 0] 5653924008 20031997266
def cert43102 : SearchTree := .node []
theorem tree43102 : Closed state43102 := by
  apply closeTree state43102 [] cert43102
  · simp
  · decide
def state43103 := stateFrom [10, 4, 7, 0] 4563402888 2717910096
def cert43103 : SearchTree := .node [(1, .node [(17, .node [(22, .node [(6, .node [])])])]), (9, .node []), (11, .node [(12, .node [(33, .node [])])]), (12, .hole 0), (13, .hole 1), (15, .hole 2), (17, .hole 3), (18, .hole 4), (19, .hole 5), (21, .hole 6), (24, .hole 7), (25, .hole 8), (30, .hole 9), (31, .hole 10), (34, .hole 11)]
theorem tree43103 : Closed state43103 := by
  apply closeTree state43103 [state43056, state43066, state43071, state43078, state43082, state43087, state43091, state43095, state43097, state43100, state43101, state43102] cert43103
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree43056
    · exact tree43066
    · exact tree43071
    · exact tree43078
    · exact tree43082
    · exact tree43087
    · exact tree43091
    · exact tree43095
    · exact tree43097
    · exact tree43100
    · exact tree43101
    · exact tree43102
  · decide
def state43157 := stateFrom [12, 4, 7, 0] 5637144744 2290094352
def cert43157 : SearchTree := .node [(9, .node []), (11, .node []), (15, .node []), (17, .node []), (19, .node []), (22, .node [(29, .node [])]), (29, .node [])]
theorem tree43157 : Closed state43157 := by
  apply closeTree state43157 [] cert43157
  · simp
  · decide
def state43205 := stateFrom [13, 4, 7, 0] 5100273864 2218795536
def cert43205 : SearchTree := .node [(5, .node []), (11, .node []), (12, .node []), (16, .node []), (19, .node []), (20, .node []), (27, .node []), (33, .node [])]
theorem tree43205 : Closed state43205 := by
  apply closeTree state43205 [] cert43205
  · simp
  · decide
def state43248 := stateFrom [22, 17, 1, 14, 4, 7, 0] 4568195208 21109327218
def cert43248 : SearchTree := .node [(6, .node []), (25, .node [])]
theorem tree43248 : Closed state43248 := by
  apply closeTree state43248 [] cert43248
  · simp
  · decide
end E34C.Sorted35
