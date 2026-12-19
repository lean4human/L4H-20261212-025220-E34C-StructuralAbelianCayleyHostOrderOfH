import Sorted35Compact74Bundle

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state43250 := stateFrom [17, 1, 14, 4, 7, 0] 4568195208 19900286034
def cert43250 : SearchTree := .node [(3, .node [(6, .node []), (25, .node [])]), (13, .node [(6, .node [])]), (16, .node []), (19, .node [(6, .node [])]), (22, .hole 0)]
theorem tree43250 : Closed state43250 := by
  apply closeTree state43250 [state43248] cert43250
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree43248
  · decide
def state43256 := stateFrom [1, 14, 4, 7, 0] 4567605384 19899892818
def cert43256 : SearchTree := .node [(17, .hole 0)]
theorem tree43256 : Closed state43256 := by
  apply closeTree state43256 [state43250] cert43256
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree43250
  · decide
def state43331 := stateFrom [30, 11, 14, 4, 7, 0] 4631102088 3282066480
def cert43331 : SearchTree := .node [(9, .node [(25, .node [])]), (19, .node [(12, .node [])]), (28, .node [(12, .node [])])]
theorem tree43331 : Closed state43331 := by
  apply closeTree state43331 [] cert43331
  · simp
  · decide
def state43335 := stateFrom [11, 14, 4, 7, 0] 4563402888 2199931920
def cert43335 : SearchTree := .node [(17, .node [(16, .node [])]), (30, .hole 0)]
theorem tree43335 : Closed state43335 := by
  apply closeTree state43335 [state43331] cert43335
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree43331
  · decide
def state43378 := stateFrom [17, 14, 4, 7, 0] 4567605384 2183545872
def cert43378 : SearchTree := .node [(33, .node [(16, .node []), (19, .node [])])]
theorem tree43378 : Closed state43378 := by
  apply closeTree state43378 [] cert43378
  · simp
  · decide
def state43384 := stateFrom [20, 14, 4, 7, 0] 5100863688 2188436496
def cert43384 : SearchTree := .node []
theorem tree43384 : Closed state43384 := by
  apply closeTree state43384 [] cert43384
  · simp
  · decide
def state43391 := stateFrom [21, 14, 4, 7, 0] 4563796104 2183152656
def cert43391 : SearchTree := .node []
theorem tree43391 : Closed state43391 := by
  apply closeTree state43391 [] cert43391
  · simp
  · decide
def state43395 := stateFrom [22, 14, 4, 7, 0] 4698014088 2188436496
def cert43395 : SearchTree := .node []
theorem tree43395 : Closed state43395 := by
  apply closeTree state43395 [] cert43395
  · simp
  · decide
def state43398 := stateFrom [26, 14, 4, 7, 0] 4575998088 2250851856
def cert43398 : SearchTree := .node []
theorem tree43398 : Closed state43398 := by
  apply closeTree state43398 [] cert43398
  · simp
  · decide
def state43401 := stateFrom [30, 14, 4, 7, 0] 4631102088 3265287216
def cert43401 : SearchTree := .node []
theorem tree43401 : Closed state43401 := by
  apply closeTree state43401 [] cert43401
  · simp
  · decide
def state43402 := stateFrom [31, 14, 4, 7, 0] 4698014088 2199931920
def cert43402 : SearchTree := .node []
theorem tree43402 : Closed state43402 := by
  apply closeTree state43402 [] cert43402
  · simp
  · decide
def state43403 := stateFrom [33, 14, 4, 7, 0] 5100863688 10840196628
def cert43403 : SearchTree := .node []
theorem tree43403 : Closed state43403 := by
  apply closeTree state43403 [] cert43403
  · simp
  · decide
def state43404 := stateFrom [34, 14, 4, 7, 0] 5638226088 19497239826
def cert43404 : SearchTree := .node []
theorem tree43404 : Closed state43404 := by
  apply closeTree state43404 [] cert43404
  · simp
  · decide
def state43405 := stateFrom [14, 4, 7, 0] 4563402888 2183152656
def cert43405 : SearchTree := .node [(1, .hole 0), (5, .node []), (6, .node []), (9, .node []), (11, .hole 1), (12, .node []), (13, .node []), (15, .node []), (16, .node []), (17, .hole 2), (19, .node []), (20, .hole 3), (21, .hole 4), (22, .hole 5), (26, .hole 6), (30, .hole 7), (31, .hole 8), (33, .hole 9), (34, .hole 10)]
theorem tree43405 : Closed state43405 := by
  apply closeTree state43405 [state43256, state43335, state43378, state43384, state43391, state43395, state43398, state43401, state43402, state43403, state43404] cert43405
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree43256
    · exact tree43335
    · exact tree43378
    · exact tree43384
    · exact tree43391
    · exact tree43395
    · exact tree43398
    · exact tree43401
    · exact tree43402
    · exact tree43403
    · exact tree43404
  · decide
def state43448 := stateFrom [29, 15, 4, 7, 0] 4733289864 2706417744
def cert43448 : SearchTree := .node []
theorem tree43448 : Closed state43448 := by
  apply closeTree state43448 [] cert43448
  · simp
  · decide
def state43449 := stateFrom [31, 15, 4, 7, 0] 4698210696 2165344272
def cert43449 : SearchTree := .node []
theorem tree43449 : Closed state43449 := by
  apply closeTree state43449 [] cert43449
  · simp
  · decide
def state43451 := stateFrom [15, 4, 7, 0] 4697620872 2165344272
def cert43451 : SearchTree := .node [(1, .node []), (12, .node [(31, .node [(16, .node [(13, .node [])]), (27, .node [(30, .node [])])])]), (18, .node []), (29, .hole 0), (31, .hole 1)]
theorem tree43451 : Closed state43451 := by
  apply closeTree state43451 [state43448, state43449] cert43451
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree43448
    · exact tree43449
  · decide
def state43485 := stateFrom [16, 4, 7, 0] 4630512264 2156466192
def cert43485 : SearchTree := .node [(13, .node []), (18, .node []), (19, .node []), (25, .node []), (30, .node [])]
theorem tree43485 : Closed state43485 := by
  apply closeTree state43485 [] cert43485
  · simp
  · decide
def state43515 := stateFrom [19, 20, 1, 17, 4, 7, 0] 4597548168 28468228182
def cert43515 : SearchTree := .node [(9, .node []), (12, .node []), (22, .node [])]
theorem tree43515 : Closed state43515 := by
  apply closeTree state43515 [] cert43515
  · simp
  · decide
def state43526 := stateFrom [25, 20, 1, 17, 4, 7, 0] 4597548168 21096753522
def cert43526 : SearchTree := .node [(6, .node []), (22, .node [])]
theorem tree43526 : Closed state43526 := by
  apply closeTree state43526 [] cert43526
  · simp
  · decide
def state43533 := stateFrom [28, 20, 1, 17, 4, 7, 0] 4597548168 20023011666
def cert43533 : SearchTree := .node [(21, .node [])]
theorem tree43533 : Closed state43533 := by
  apply closeTree state43533 [] cert43533
  · simp
  · decide
def state43534 := stateFrom [20, 1, 17, 4, 7, 0] 4597548168 19869900882
def cert43534 : SearchTree := .node [(3, .node [(6, .node []), (22, .node [(31, .node [])]), (31, .node [])]), (16, .node [(6, .node []), (9, .node [])]), (19, .hole 0), (25, .hole 1), (28, .hole 2)]
theorem tree43534 : Closed state43534 := by
  apply closeTree state43534 [state43515, state43526, state43533] cert43534
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree43515
    · exact tree43526
    · exact tree43533
  · decide
def state43539 := stateFrom [1, 17, 4, 7, 0] 4597548168 19868819538
def cert43539 : SearchTree := .node [(20, .hole 0)]
theorem tree43539 : Closed state43539 := by
  apply closeTree state43539 [state43534] cert43539
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree43534
  · decide
def state43572 := stateFrom [17, 4, 7, 0] 4596958344 2152079376
def cert43572 : SearchTree := .node [(1, .hole 0), (11, .node []), (18, .node []), (20, .node []), (24, .node []), (27, .node []), (29, .node []), (31, .node []), (33, .node [])]
theorem tree43572 : Closed state43572 := by
  apply closeTree state43572 [state43539] cert43572
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree43539
  · decide
def state43625 := stateFrom [19, 4, 7, 0] 4571795592 2149154832
def cert43625 : SearchTree := .node [(11, .node []), (16, .node []), (26, .node []), (29, .node []), (31, .node []), (33, .node [])]
theorem tree43625 : Closed state43625 := by
  apply closeTree state43625 [] cert43625
  · simp
  · decide
def state43663 := stateFrom [6, 33, 26, 20, 4, 7, 0] 5104476360 28122399510
def cert43663 : SearchTree := .node [(9, .node []), (12, .node []), (34, .node [])]
theorem tree43663 : Closed state43663 := by
  apply closeTree state43663 [] cert43663
  · simp
  · decide
def state43678 := stateFrom [22, 33, 26, 20, 4, 7, 0] 5104476360 10823371284
def cert43678 : SearchTree := .node [(9, .node []), (16, .node [(25, .node [])]), (25, .node [])]
theorem tree43678 : Closed state43678 := by
  apply closeTree state43678 [] cert43678
  · simp
  · decide
def state43690 := stateFrom [28, 33, 26, 20, 4, 7, 0] 5104476360 12033051444
def cert43690 : SearchTree := .node [(21, .node []), (25, .node []), (34, .node [])]
theorem tree43690 : Closed state43690 := by
  apply closeTree state43690 [] cert43690
  · simp
  · decide
def state43691 := stateFrom [33, 26, 20, 4, 7, 0] 5104476360 10806198804
def cert43691 : SearchTree := .node [(3, .node [(9, .node []), (16, .node [(25, .node [])]), (25, .node []), (31, .node [])]), (6, .hole 0), (22, .hole 1), (28, .hole 2)]
theorem tree43691 : Closed state43691 := by
  apply closeTree state43691 [state43663, state43678, state43690] cert43691
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree43663
    · exact tree43678
    · exact tree43690
  · decide
def state43692 := stateFrom [26, 20, 4, 7, 0] 5104476360 2216264208
def cert43692 : SearchTree := .node [(33, .hole 0)]
theorem tree43692 : Closed state43692 := by
  apply closeTree state43692 [state43691] cert43692
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree43691
  · decide
def state43697 := stateFrom [20, 4, 7, 0] 4567605384 2149154832
def cert43697 : SearchTree := .node [(11, .node []), (17, .node []), (26, .hole 0), (30, .node []), (33, .node [])]
theorem tree43697 : Closed state43697 := by
  apply closeTree state43697 [state43692] cert43697
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree43692
  · decide
def state43749 := stateFrom [19, 22, 4, 7, 0] 4564484232 2161061904
def cert43749 : SearchTree := .node [(29, .node [(5, .node []), (20, .node [(5, .node [(23, .node [])]), (23, .node []), (30, .node [])]), (30, .node [])])]
theorem tree43749 : Closed state43749 := by
  apply closeTree state43749 [] cert43749
  · simp
  · decide
end E34C.Sorted35

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state43768 := stateFrom [22, 4, 7, 0] 4564484232 2152079376
def cert43768 : SearchTree := .node [(1, .node [(25, .node [])]), (12, .node []), (13, .node []), (19, .hole 0), (24, .node []), (25, .node []), (29, .node [])]
theorem tree43768 : Closed state43768 := by
  apply closeTree state43768 [state43749] cert43768
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree43749
  · decide
def state43794 := stateFrom [24, 4, 7, 0] 4563796104 2165344272
def cert43794 : SearchTree := .node [(11, .node []), (21, .node []), (31, .node [])]
theorem tree43794 : Closed state43794 := by
  apply closeTree state43794 [] cert43794
  · simp
  · decide
def state43820 := stateFrom [25, 4, 7, 0] 4563796104 2183152656
def cert43820 : SearchTree := .node [(1, .node []), (22, .node [])]
theorem tree43820 : Closed state43820 := by
  apply closeTree state43820 [] cert43820
  · simp
  · decide
def state43859 := stateFrom [18, 25, 29, 1, 26, 4, 7, 0] 4597548168 20089039698
def cert43859 : SearchTree := .node []
theorem tree43859 : Closed state43859 := by
  apply closeTree state43859 [] cert43859
  · simp
  · decide
def state43860 := stateFrom [25, 29, 1, 26, 4, 7, 0] 4597548168 19954821714
def cert43860 : SearchTree := .node [(6, .node [(15, .node []), (18, .node [])]), (9, .node [(15, .node [(12, .node [])]), (18, .node [])]), (15, .node []), (18, .hole 0)]
theorem tree43860 : Closed state43860 := by
  apply closeTree state43860 [state43859] cert43860
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree43859
  · decide
def state43876 := stateFrom [29, 1, 26, 4, 7, 0] 4597548168 19935535698
def cert43876 : SearchTree := .node [(3, .node [(6, .node []), (31, .node [])]), (25, .hole 0), (28, .node [(9, .node []), (12, .node []), (18, .node []), (21, .node [])])]
theorem tree43876 : Closed state43876 := by
  apply closeTree state43876 [state43860] cert43876
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree43860
  · decide
def state43878 := stateFrom [1, 26, 4, 7, 0] 4597548168 19935535698
def cert43878 : SearchTree := .node [(29, .hole 0)]
theorem tree43878 : Closed state43878 := by
  apply closeTree state43878 [state43876] cert43878
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree43876
  · decide
def state43909 := stateFrom [26, 4, 7, 0] 4563992712 2218795536
def cert43909 : SearchTree := .node [(1, .hole 0), (11, .node []), (15, .node []), (20, .node []), (29, .node []), (33, .node [])]
theorem tree43909 : Closed state43909 := by
  apply closeTree state43909 [state43878] cert43909
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree43878
  · decide
def state43938 := stateFrom [27, 4, 7, 0] 4564484232 2290094352
def cert43938 : SearchTree := .node [(11, .node []), (24, .node []), (33, .node []), (34, .node [])]
theorem tree43938 : Closed state43938 := by
  apply closeTree state43938 [] cert43938
  · simp
  · decide
def state43993 := stateFrom [29, 4, 7, 0] 4567605384 2717910096
def cert43993 : SearchTree := .node [(1, .node [(17, .node [])]), (11, .node []), (15, .node []), (16, .node []), (17, .node []), (26, .node [])]
theorem tree43993 : Closed state43993 := by
  apply closeTree state43993 [] cert43993
  · simp
  · decide
def state44020 := stateFrom [12, 27, 11, 30, 4, 7, 0] 4572385416 20620675890
def cert44020 : SearchTree := .node [(5, .node [(31, .node [])]), (9, .node []), (31, .node [])]
theorem tree44020 : Closed state44020 := by
  apply closeTree state44020 [] cert44020
  · simp
  · decide
def state44027 := stateFrom [27, 11, 30, 4, 7, 0] 4572385416 3440413488
def cert44027 : SearchTree := .node [(3, .node [(22, .node [(31, .node [])]), (31, .node [])]), (12, .hole 0)]
theorem tree44027 : Closed state44027 := by
  apply closeTree state44027 [state44020] cert44027
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree44020
  · decide
def state44031 := stateFrom [11, 30, 4, 7, 0] 4572385416 3305114160
def cert44031 : SearchTree := .node [(27, .hole 0)]
theorem tree44031 : Closed state44031 := by
  apply closeTree state44031 [state44027] cert44031
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree44027
  · decide
def state44066 := stateFrom [30, 4, 7, 0] 4571795592 3288334896
def cert44066 : SearchTree := .node [(11, .hole 0), (16, .node [(18, .node [(12, .node [(26, .node [])])])]), (18, .node []), (20, .node []), (27, .node []), (33, .node [])]
theorem tree44066 : Closed state44066 := by
  apply closeTree state44066 [state44031] cert44066
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree44031
  · decide
def state44113 := stateFrom [31, 4, 7, 0] 4580182152 2281701648
def cert44113 : SearchTree := .node [(1, .node []), (15, .node []), (17, .node []), (20, .node []), (21, .node []), (25, .node []), (34, .node [])]
theorem tree44113 : Closed state44113 := by
  apply closeTree state44113 [] cert44113
  · simp
  · decide
def state44172 := stateFrom [24, 33, 4, 7, 0] 4631593608 11291461716
def cert44172 : SearchTree := .node []
theorem tree44172 : Closed state44172 := by
  apply closeTree state44172 [] cert44172
  · simp
  · decide
def state44174 := stateFrom [30, 33, 4, 7, 0] 4630512264 12356423796
def cert44174 : SearchTree := .node []
theorem tree44174 : Closed state44174 := by
  apply closeTree state44174 [] cert44174
  · simp
  · decide
def state44175 := stateFrom [33, 4, 7, 0] 4630512264 11274289236
def cert44175 : SearchTree := .node [(1, .node [(17, .node [(19, .node [])])]), (5, .node []), (11, .node []), (13, .node []), (17, .node []), (22, .node []), (24, .hole 0), (30, .hole 1)]
theorem tree44175 : Closed state44175 := by
  apply closeTree state44175 [state44172, state44174] cert44175
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree44172
    · exact tree44174
  · decide
def state44227 := stateFrom [34, 4, 7, 0] 4697620872 20401094706
def cert44227 : SearchTree := .node [(1, .node []), (6, .node []), (11, .node []), (18, .node []), (19, .node []), (31, .node [])]
theorem tree44227 : Closed state44227 := by
  apply closeTree state44227 [] cert44227
  · simp
  · decide
def state44228 := stateFrom [4, 7, 0] 4563402888 2147483664
def cert44228 : SearchTree := .node [(5, .node [(11, .node []), (12, .node [])]), (6, .hole 0), (8, .hole 1), (9, .hole 2), (10, .hole 3), (12, .hole 4), (13, .hole 5), (14, .hole 6), (15, .hole 7), (16, .hole 8), (17, .hole 9), (18, .node [(15, .node []), (29, .node [])]), (19, .hole 10), (20, .hole 11), (22, .hole 12), (24, .hole 13), (25, .hole 14), (26, .hole 15), (27, .hole 16), (29, .hole 17), (30, .hole 18), (31, .hole 19), (33, .hole 20), (34, .hole 21)]
theorem tree44228 : Closed state44228 := by
  apply closeTree state44228 [state42831, state42934, state42999, state43103, state43157, state43205, state43405, state43451, state43485, state43572, state43625, state43697, state43768, state43794, state43820, state43909, state43938, state43993, state44066, state44113, state44175, state44227] cert44228
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree42831
    · exact tree42934
    · exact tree42999
    · exact tree43103
    · exact tree43157
    · exact tree43205
    · exact tree43405
    · exact tree43451
    · exact tree43485
    · exact tree43572
    · exact tree43625
    · exact tree43697
    · exact tree43768
    · exact tree43794
    · exact tree43820
    · exact tree43909
    · exact tree43938
    · exact tree43993
    · exact tree44066
    · exact tree44113
    · exact tree44175
    · exact tree44227
  · decide
def state44326 := stateFrom [16, 9, 5, 7, 0] 8875149444 3288924720
def cert44326 : SearchTree := .node [(27, .node [(13, .node [])])]
theorem tree44326 : Closed state44326 := by
  apply closeTree state44326 [] cert44326
  · simp
  · decide
def state44338 := stateFrom [21, 9, 5, 7, 0] 8867352708 3290448432
def cert44338 : SearchTree := .node []
theorem tree44338 : Closed state44338 := by
  apply closeTree state44338 [] cert44338
  · simp
  · decide
def state44342 := stateFrom [23, 9, 5, 7, 0] 8860876932 3297317424
def cert44342 : SearchTree := .node []
theorem tree44342 : Closed state44342 := by
  apply closeTree state44342 [] cert44342
  · simp
  · decide
def state44347 := stateFrom [24, 9, 5, 7, 0] 8860041348 3305507376
def cert44347 : SearchTree := .node []
theorem tree44347 : Closed state44347 := by
  apply closeTree state44347 [] cert44347
  · simp
  · decide
def state44349 := stateFrom [25, 9, 5, 7, 0] 8860041348 3322283568
def cert44349 : SearchTree := .node []
theorem tree44349 : Closed state44349 := by
  apply closeTree state44349 [] cert44349
  · simp
  · decide
def state44353 := stateFrom [26, 9, 5, 7, 0] 8860876932 3288924720
def cert44353 : SearchTree := .node []
theorem tree44353 : Closed state44353 := by
  apply closeTree state44353 [] cert44353
  · simp
  · decide
def state44356 := stateFrom [27, 9, 5, 7, 0] 8862965892 3423634224
def cert44356 : SearchTree := .node []
theorem tree44356 : Closed state44356 := by
  apply closeTree state44356 [] cert44356
  · simp
  · decide
def state44358 := stateFrom [29, 9, 5, 7, 0] 8876230788 3829408368
def cert44358 : SearchTree := .node []
theorem tree44358 : Closed state44358 := by
  apply closeTree state44358 [] cert44358
  · simp
  · decide
def state44359 := stateFrom [30, 9, 5, 7, 0] 8894039172 3296727600
def cert44359 : SearchTree := .node []
theorem tree44359 : Closed state44359 := by
  apply closeTree state44359 [] cert44359
  · simp
  · decide
def state44361 := stateFrom [34, 9, 5, 7, 0] 9428796612 20602422066
def cert44361 : SearchTree := .node []
theorem tree44361 : Closed state44361 := by
  apply closeTree state44361 [] cert44361
  · simp
  · decide
def state44362 := stateFrom [9, 5, 7, 0] 8858370180 3288334896
def cert44362 : SearchTree := .node [(3, .node []), (11, .node [(12, .node [(32, .node [(31, .node [])])])]), (12, .node []), (15, .node []), (16, .hole 0), (19, .node []), (21, .hole 1), (23, .hole 2), (24, .hole 3), (25, .hole 4), (26, .hole 5), (27, .hole 6), (29, .hole 7), (30, .hole 8), (34, .hole 9)]
theorem tree44362 : Closed state44362 := by
  apply closeTree state44362 [state44326, state44338, state44342, state44347, state44349, state44353, state44356, state44358, state44359, state44361] cert44362
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree44326
    · exact tree44338
    · exact tree44342
    · exact tree44347
    · exact tree44349
    · exact tree44353
    · exact tree44356
    · exact tree44358
    · exact tree44359
    · exact tree44361
  · decide
end E34C.Sorted35
