import Sorted35Compact28Bundle

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state16947 := stateFrom [32, 12, 22, 11, 1, 0] 17216619522 6471825432
def cert16947 : SearchTree := .node [(14, .node [(24, .node [(28, .node [(3, .node [])])]), (28, .node [])]), (20, .hole 0), (34, .node [(9, .node []), (24, .node [])])]
theorem tree16947 : Closed state16947 := by
  apply closeTree state16947 [state16936] cert16947
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree16936
  · decide
def state16948 := stateFrom [12, 22, 11, 1, 0] 17215538178 29374464
def cert16948 : SearchTree := .node [(13, .node []), (32, .hole 0)]
theorem tree16948 : Closed state16948 := by
  apply closeTree state16948 [state16947] cert16948
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree16947
  · decide
def state16978 := stateFrom [22, 11, 1, 0] 17215538178 20981760
def cert16978 : SearchTree := .node [(4, .node [(32, .node [])]), (8, .node []), (12, .hole 0), (13, .node []), (16, .node []), (18, .node []), (31, .node []), (32, .node [])]
theorem tree16978 : Closed state16978 := by
  apply closeTree state16978 [state16948] cert16978
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree16948
  · decide
def state17036 := stateFrom [24, 23, 11, 1, 0] 17217627138 25171968
def cert17036 : SearchTree := .node [(33, .node [(9, .node [(18, .node []), (19, .node []), (31, .node [])])])]
theorem tree17036 : Closed state17036 := by
  apply closeTree state17036 [] cert17036
  · simp
  · decide
def state17044 := stateFrom [23, 11, 1, 0] 17217627138 25171968
def cert17044 : SearchTree := .node [(9, .node []), (17, .node []), (21, .node [(24, .node [])]), (24, .hole 0), (32, .node []), (33, .node [])]
theorem tree17044 : Closed state17044 := by
  apply closeTree state17044 [state17036] cert17044
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree17036
  · decide
def state17089 := stateFrom [24, 11, 1, 0] 17221817346 20981760
def cert17089 : SearchTree := .node [(3, .node []), (14, .node []), (17, .node []), (21, .node []), (29, .node [])]
theorem tree17089 : Closed state17089 := by
  apply closeTree state17089 [] cert17089
  · simp
  · decide
def state17160 := stateFrom [12, 26, 11, 1, 0] 17215538178 93362688
def cert17160 : SearchTree := .node [(16, .node [])]
theorem tree17160 : Closed state17160 := by
  apply closeTree state17160 [] cert17160
  · simp
  · decide
def state17221 := stateFrom [9, 34, 21, 16, 26, 11, 1, 0] 18287166498 9093249924
def cert17221 : SearchTree := .node [(24, .node [(14, .node [(19, .node [])]), (19, .node [])]), (29, .node [(19, .node [])])]
theorem tree17221 : Closed state17221 := by
  apply closeTree state17221 [] cert17221
  · simp
  · decide
def state17230 := stateFrom [34, 21, 16, 26, 11, 1, 0] 18287166498 8824814340
def cert17230 : SearchTree := .node [(4, .node [(24, .node [(14, .node [])]), (33, .node [])]), (9, .hole 0), (24, .node []), (29, .node [(33, .node [])]), (33, .node [])]
theorem tree17230 : Closed state17230 := by
  apply closeTree state17230 [state17221] cert17230
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree17221
  · decide
def state17231 := stateFrom [21, 16, 26, 11, 1, 0] 18287166498 87673344
def cert17231 : SearchTree := .node [(4, .node [(9, .node [])]), (5, .node [(4, .node [])]), (29, .node [(24, .node [])]), (30, .node [(29, .node [])]), (34, .hole 0)]
theorem tree17231 : Closed state17231 := by
  apply closeTree state17231 [state17230] cert17231
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree17230
  · decide
def state17236 := stateFrom [16, 26, 11, 1, 0] 18287166498 85559808
def cert17236 : SearchTree := .node [(21, .hole 0)]
theorem tree17236 : Closed state17236 := by
  apply closeTree state17236 [state17231] cert17236
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree17231
  · decide
def state17255 := stateFrom [18, 26, 11, 1, 0] 17616078210 85363200
def cert17255 : SearchTree := .node [(19, .node [(7, .node [])])]
theorem tree17255 : Closed state17255 := by
  apply closeTree state17255 [] cert17255
  · simp
  · decide
def state17260 := stateFrom [19, 26, 11, 1, 0] 17616078210 85953024
def cert17260 : SearchTree := .node []
theorem tree17260 : Closed state17260 := by
  apply closeTree state17260 [] cert17260
  · simp
  · decide
def state17270 := stateFrom [21, 26, 11, 1, 0] 18287166498 87083520
def cert17270 : SearchTree := .node [(27, .node [])]
theorem tree17270 : Closed state17270 := by
  apply closeTree state17270 [] cert17270
  · simp
  · decide
def state17275 := stateFrom [24, 26, 11, 1, 0] 25807561734 93362688
def cert17275 : SearchTree := .node []
theorem tree17275 : Closed state17275 := by
  apply closeTree state17275 [] cert17275
  · simp
  · decide
def state17287 := stateFrom [27, 26, 11, 1, 0] 17214014466 219187968
def cert17287 : SearchTree := .node [(28, .node [])]
theorem tree17287 : Closed state17287 := by
  apply closeTree state17287 [] cert17287
  · simp
  · decide
def state17290 := stateFrom [28, 26, 11, 1, 0] 25803752454 487623552
def cert17290 : SearchTree := .node []
theorem tree17290 : Closed state17290 := by
  apply closeTree state17290 [] cert17290
  · simp
  · decide
def state17292 := stateFrom [29, 26, 11, 1, 0] 21508785162 890276544
def cert17292 : SearchTree := .node []
theorem tree17292 : Closed state17292 := by
  apply closeTree state17292 [] cert17292
  · simp
  · decide
def state17293 := stateFrom [30, 26, 11, 1, 0] 19361498130 1695582816
def cert17293 : SearchTree := .node []
theorem tree17293 : Closed state17293 := by
  apply closeTree state17293 [] cert17293
  · simp
  · decide
def state17295 := stateFrom [32, 26, 11, 1, 0] 17752409154 6527420952
def cert17295 : SearchTree := .node []
theorem tree17295 : Closed state17295 := by
  apply closeTree state17295 [] cert17295
  · simp
  · decide
def state17297 := stateFrom [26, 11, 1, 0] 17213424642 84969984
def cert17297 : SearchTree := .node [(3, .node []), (5, .node []), (7, .node []), (8, .node []), (9, .node [(27, .node []), (28, .node [])]), (12, .hole 0), (14, .node []), (16, .hole 1), (18, .hole 2), (19, .hole 3), (21, .hole 4), (24, .hole 5), (27, .hole 6), (28, .hole 7), (29, .hole 8), (30, .hole 9), (32, .hole 10)]
theorem tree17297 : Closed state17297 := by
  apply closeTree state17297 [state17160, state17236, state17255, state17260, state17270, state17275, state17287, state17290, state17292, state17293, state17295] cert17297
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree17160
    · exact tree17236
    · exact tree17255
    · exact tree17260
    · exact tree17270
    · exact tree17275
    · exact tree17287
    · exact tree17290
    · exact tree17292
    · exact tree17293
    · exact tree17295
  · decide
def state17344 := stateFrom [29, 27, 11, 1, 0] 25870861830 956893632
def cert17344 : SearchTree := .node []
theorem tree17344 : Closed state17344 := by
  apply closeTree state17344 [] cert17344
  · simp
  · decide
def state17347 := stateFrom [27, 11, 1, 0] 17280534018 151587072
def cert17347 : SearchTree := .node [(12, .node []), (17, .node []), (18, .node [(20, .node [])]), (20, .node []), (21, .node []), (28, .node [(29, .node [])]), (29, .hole 0)]
theorem tree17347 : Closed state17347 := by
  apply closeTree state17347 [state17344] cert17347
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree17344
  · decide
def state17404 := stateFrom [17, 25, 20, 19, 28, 11, 1, 0] 17414752002 14784907500
def cert17404 : SearchTree := .node [(24, .node []), (33, .node [(7, .node [])])]
theorem tree17404 : Closed state17404 := by
  apply closeTree state17404 [] cert17404
  · simp
  · decide
def state17408 := stateFrom [25, 20, 19, 28, 11, 1, 0] 17414752002 6194972904
def cert17408 : SearchTree := .node [(15, .node [(17, .node [])]), (16, .node [(33, .node [(7, .node [])])]), (17, .hole 0), (23, .node []), (24, .node []), (33, .node [])]
theorem tree17408 : Closed state17408 := by
  apply closeTree state17408 [state17404] cert17408
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree17404
  · decide
def state17420 := stateFrom [34, 20, 19, 28, 11, 1, 0] 17414752002 9424591044
def cert17420 : SearchTree := .node [(7, .node [(24, .node [(16, .node [])])]), (24, .node []), (33, .node [])]
theorem tree17420 : Closed state17420 := by
  apply closeTree state17420 [] cert17420
  · simp
  · decide
def state17421 := stateFrom [20, 19, 28, 11, 1, 0] 17414752002 287279232
def cert17421 : SearchTree := .node [(8, .node [(7, .node []), (16, .node [(33, .node [(24, .node [])])]), (17, .node [(33, .node [])]), (33, .node [])]), (25, .hole 0), (34, .hole 1)]
theorem tree17421 : Closed state17421 := by
  apply closeTree state17421 [state17408, state17420] cert17421
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree17408
    · exact tree17420
  · decide
def state17425 := stateFrom [19, 28, 11, 1, 0] 17414752002 286197888
def cert17425 : SearchTree := .node [(20, .hole 0)]
theorem tree17425 : Closed state17425 := by
  apply closeTree state17425 [state17421] cert17425
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree17421
  · decide
end E34C.Sorted35

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state17433 := stateFrom [28, 11, 1, 0] 17347642626 285608064
def cert17433 : SearchTree := .node [(3, .node [(12, .node [(8, .node [])])]), (12, .node []), (19, .hole 0), (20, .node [])]
theorem tree17433 : Closed state17433 := by
  apply closeTree state17433 [state17425] cert17433
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree17425
  · decide
def state17482 := stateFrom [21, 29, 11, 1, 0] 17616078210 557238336
def cert17482 : SearchTree := .node []
theorem tree17482 : Closed state17482 := by
  apply closeTree state17482 [] cert17482
  · simp
  · decide
def state17488 := stateFrom [29, 11, 1, 0] 17481860226 554043456
def cert17488 : SearchTree := .node [(3, .node []), (4, .node []), (19, .node [(20, .node [(34, .node [(33, .node [])])])]), (20, .node [(21, .node [])]), (21, .hole 0)]
theorem tree17488 : Closed state17488 := by
  apply closeTree state17488 [state17482] cert17488
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree17482
  · decide
def state17542 := stateFrom [25, 21, 20, 30, 11, 1, 0] 17817404994 3241789488
def cert17542 : SearchTree := .node [(16, .node [])]
theorem tree17542 : Closed state17542 := by
  apply closeTree state17542 [] cert17542
  · simp
  · decide
def state17553 := stateFrom [34, 21, 20, 30, 11, 1, 0] 17817404994 11844319284
def cert17553 : SearchTree := .node [(8, .node [(28, .node [(18, .node [])])]), (28, .node []), (33, .node [])]
theorem tree17553 : Closed state17553 := by
  apply closeTree state17553 [] cert17553
  · simp
  · decide
def state17554 := stateFrom [21, 20, 30, 11, 1, 0] 17817404994 1094305824
def cert17554 : SearchTree := .node [(6, .node [(16, .node [(32, .node [])]), (32, .node [])]), (9, .node [(8, .node []), (18, .node [])]), (25, .hole 0), (34, .hole 1)]
theorem tree17554 : Closed state17554 := by
  apply closeTree state17554 [state17542, state17553] cert17554
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree17542
    · exact tree17553
  · decide
def state17557 := stateFrom [20, 30, 11, 1, 0] 17817404994 1092192288
def cert17557 : SearchTree := .node [(21, .hole 0)]
theorem tree17557 : Closed state17557 := by
  apply closeTree state17557 [state17554] cert17557
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree17554
  · decide
def state17568 := stateFrom [30, 11, 1, 0] 17750295618 1091110944
def cert17568 : SearchTree := .node [(5, .node []), (12, .node []), (20, .hole 0), (21, .node []), (24, .node []), (31, .node [])]
theorem tree17568 : Closed state17568 := by
  apply closeTree state17568 [state17557] cert17568
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree17557
  · decide
def state17604 := stateFrom [31, 11, 1, 0] 18287166498 2165344272
def cert17604 : SearchTree := .node [(12, .node [(21, .node [(25, .node [])])]), (17, .node []), (21, .node []), (32, .node [])]
theorem tree17604 : Closed state17604 := by
  apply closeTree state17604 [] cert17604
  · simp
  · decide
def state17641 := stateFrom [32, 11, 1, 0] 19360908306 4313860104
def cert17641 : SearchTree := .node [(7, .node []), (12, .node []), (15, .node []), (28, .node []), (33, .node [])]
theorem tree17641 : Closed state17641 := by
  apply closeTree state17641 [] cert17641
  · simp
  · decide
def state17680 := stateFrom [33, 11, 1, 0] 21508391946 8610916356
def cert17680 : SearchTree := .node [(5, .node []), (8, .node []), (12, .node []), (14, .node []), (21, .node []), (30, .node [])]
theorem tree17680 : Closed state17680 := by
  apply closeTree state17680 [] cert17680
  · simp
  · decide
def state17681 := stateFrom [11, 1, 0] 17213424642 16779264
def cert17681 : SearchTree := .node [(13, .node [(3, .node []), (14, .node []), (21, .node [])]), (14, .hole 0), (15, .hole 1), (16, .hole 2), (17, .hole 3), (19, .hole 4), (20, .hole 5), (22, .hole 6), (23, .hole 7), (24, .hole 8), (26, .hole 9), (27, .hole 10), (28, .hole 11), (29, .hole 12), (30, .hole 13), (31, .hole 14), (32, .hole 15), (33, .hole 16)]
theorem tree17681 : Closed state17681 := by
  apply closeTree state17681 [state16504, state16555, state16595, state16645, state16818, state16869, state16978, state17044, state17089, state17297, state17347, state17433, state17488, state17568, state17604, state17641, state17680] cert17681
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree16504
    · exact tree16555
    · exact tree16595
    · exact tree16645
    · exact tree16818
    · exact tree16869
    · exact tree16978
    · exact tree17044
    · exact tree17089
    · exact tree17297
    · exact tree17347
    · exact tree17433
    · exact tree17488
    · exact tree17568
    · exact tree17604
    · exact tree17641
    · exact tree17680
  · decide
def state17753 := stateFrom [15, 12, 1, 0] 17198761986 4304441352
def cert17753 : SearchTree := .node [(5, .node []), (13, .node []), (23, .node []), (26, .node []), (29, .node []), (33, .node [])]
theorem tree17753 : Closed state17753 := by
  apply closeTree state17753 [] cert17753
  · simp
  · decide
def state17789 := stateFrom [16, 12, 1, 0] 17197729794 2156466192
def cert17789 : SearchTree := .node [(13, .node []), (14, .node []), (17, .node []), (27, .node [])]
theorem tree17789 : Closed state17789 := by
  apply closeTree state17789 [] cert17789
  · simp
  · decide
def state17831 := stateFrom [17, 12, 1, 0] 17197238274 1082527776
def cert17831 : SearchTree := .node [(13, .node []), (14, .node []), (15, .node []), (18, .node []), (23, .node []), (28, .node []), (32, .node []), (33, .node [])]
theorem tree17831 : Closed state17831 := by
  apply closeTree state17831 [] cert17831
  · simp
  · decide
def state17904 := stateFrom [24, 30, 29, 19, 12, 1, 0] 17230597122 1888030944
def cert17904 : SearchTree := .node [(7, .node [(14, .node [])]), (14, .node [])]
theorem tree17904 : Closed state17904 := by
  apply closeTree state17904 [] cert17904
  · simp
  · decide
def state17909 := stateFrom [34, 30, 29, 19, 12, 1, 0] 17230597122 12630733044
def cert17909 : SearchTree := .node [(16, .node []), (33, .node [])]
theorem tree17909 : Closed state17909 := by
  apply closeTree state17909 [] cert17909
  · simp
  · decide
def state17910 := stateFrom [30, 29, 19, 12, 1, 0] 17230597122 1888030944
def cert17910 : SearchTree := .node [(10, .node [(21, .node [(27, .node [])]), (27, .node [])]), (17, .node [(7, .node []), (16, .node []), (27, .node [])]), (24, .hole 0), (34, .hole 1)]
theorem tree17910 : Closed state17910 := by
  apply closeTree state17910 [state17904, state17909] cert17910
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree17904
    · exact tree17909
  · decide
def state17912 := stateFrom [29, 19, 12, 1, 0] 17230597122 814289088
def cert17912 : SearchTree := .node [(30, .hole 0)]
theorem tree17912 : Closed state17912 := by
  apply closeTree state17912 [state17910] cert17912
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree17910
  · decide
def state17917 := stateFrom [19, 12, 1, 0] 17197041666 277418112
def cert17917 : SearchTree := .node [(8, .node []), (13, .node []), (20, .node []), (23, .node []), (29, .hole 0), (30, .node []), (33, .node [])]
theorem tree17917 : Closed state17917 := by
  apply closeTree state17917 [state17912] cert17917
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree17912
  · decide
def state17952 := stateFrom [20, 12, 1, 0] 17197238274 143692032
def cert17952 : SearchTree := .node [(9, .node []), (13, .node []), (23, .node []), (29, .node []), (31, .node []), (33, .node [])]
theorem tree17952 : Closed state17952 := by
  apply closeTree state17952 [] cert17952
  · simp
  · decide
def state18010 := stateFrom [34, 32, 22, 21, 12, 1, 0] 17231285250 15114203676
def cert18010 : SearchTree := .node [(9, .node [])]
theorem tree18010 : Closed state18010 := by
  apply closeTree state18010 [] cert18010
  · simp
  · decide
def state18011 := stateFrom [32, 22, 21, 12, 1, 0] 17231285250 6524269080
def cert18011 : SearchTree := .node [(5, .node []), (15, .node [(5, .node []), (30, .node [])]), (24, .node [(9, .node []), (14, .node [])]), (30, .node []), (34, .hole 0)]
theorem tree18011 : Closed state18011 := by
  apply closeTree state18011 [state18010] cert18011
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree18010
  · decide
def state18012 := stateFrom [22, 21, 12, 1, 0] 17231285250 81818112
def cert18012 : SearchTree := .node [(32, .hole 0)]
theorem tree18012 : Closed state18012 := by
  apply closeTree state18012 [state18011] cert18012
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree18011
  · decide
end E34C.Sorted35
