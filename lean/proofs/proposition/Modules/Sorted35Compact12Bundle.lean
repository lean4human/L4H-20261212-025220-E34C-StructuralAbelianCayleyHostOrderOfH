import Sorted35Compact10Bundle

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state6246 := stateFrom [16, 33, 21, 20, 19, 3, 1, 0] 25770196998 7532572728
def cert6246 : SearchTree := .node [(31, .node [(14, .node [])]), (32, .node [(14, .node [])])]
theorem tree6246 : Closed state6246 := by
  apply closeTree state6246 [] cert6246
  · simp
  · decide
def state6252 := stateFrom [33, 21, 20, 19, 3, 1, 0] 25770196998 5385089064
def cert6252 : SearchTree := .node [(15, .node [(31, .node [(13, .node [(14, .node [])]), (14, .node [])])]), (16, .hole 0), (29, .node []), (31, .node []), (32, .node [])]
theorem tree6252 : Closed state6252 := by
  apply closeTree state6252 [state6246] cert6252
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6246
  · decide
def state6253 := stateFrom [21, 20, 19, 3, 1, 0] 25770196998 4298752008
def cert6253 : SearchTree := .node [(9, .node [(7, .node []), (8, .node [])]), (26, .node [(8, .node [(24, .node [])]), (24, .node []), (25, .node [])]), (31, .hole 0), (33, .hole 1)]
theorem tree6253 : Closed state6253 := by
  apply closeTree state6253 [state6226, state6252] cert6253
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree6226
    · exact tree6252
  · decide
def state6267 := stateFrom [20, 19, 3, 1, 0] 25770196998 4296638472
def cert6267 : SearchTree := .node [(21, .hole 0), (29, .node [])]
theorem tree6267 : Closed state6267 := by
  apply closeTree state6267 [state6253] cert6267
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6253
  · decide
def state6289 := stateFrom [28, 19, 3, 1, 0] 25870861830 4698210696
def cert6289 : SearchTree := .node [(29, .node [])]
theorem tree6289 : Closed state6289 := by
  apply closeTree state6289 [] cert6289
  · simp
  · decide
def state6295 := stateFrom [19, 3, 1, 0] 25770196998 4295557128
def cert6295 : SearchTree := .node [(4, .node [(5, .node [])]), (5, .node []), (11, .hole 0), (12, .node []), (15, .node []), (20, .hole 1), (21, .node []), (23, .node []), (28, .hole 2), (29, .node [])]
theorem tree6295 : Closed state6295 := by
  apply closeTree state6295 [state6176, state6267, state6289] cert6295
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree6176
    · exact tree6267
    · exact tree6289
  · decide
def state6338 := stateFrom [20, 3, 1, 0] 25770393606 4296441864
def cert6338 : SearchTree := .node [(4, .node []), (11, .node []), (22, .node []), (29, .node [])]
theorem tree6338 : Closed state6338 := by
  apply closeTree state6338 [] cert6338
  · simp
  · decide
def state6386 := stateFrom [33, 23, 22, 21, 3, 1, 0] 25771474950 5434145832
def cert6386 : SearchTree := .node [(13, .node []), (14, .node [(31, .node []), (32, .node [])]), (31, .node []), (32, .node [])]
theorem tree6386 : Closed state6386 := by
  apply closeTree state6386 [] cert6386
  · simp
  · decide
def state6387 := stateFrom [23, 22, 21, 3, 1, 0] 25771474950 4310069256
def cert6387 : SearchTree := .node [(15, .node [(14, .node [(31, .node [])]), (30, .node []), (31, .node [])]), (33, .hole 0)]
theorem tree6387 : Closed state6387 := by
  apply closeTree state6387 [state6386] cert6387
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6386
  · decide
def state6393 := stateFrom [22, 21, 3, 1, 0] 25771474950 4301676552
def cert6393 : SearchTree := .node [(23, .hole 0)]
theorem tree6393 : Closed state6393 := by
  apply closeTree state6393 [state6387] cert6393
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6387
  · decide
def state6406 := stateFrom [21, 3, 1, 0] 25770885126 4297474056
def cert6406 : SearchTree := .node [(5, .node []), (22, .hole 0), (23, .node [])]
theorem tree6406 : Closed state6406 := by
  apply closeTree state6406 [state6393] cert6406
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6393
  · decide
def state6449 := stateFrom [4, 22, 3, 1, 0] 25772310534 6447243288
def cert6449 : SearchTree := .node [(5, .node [(14, .node [(16, .node [])]), (33, .node [(16, .node [(32, .node [])]), (32, .node [])])]), (24, .node [])]
theorem tree6449 : Closed state6449 := by
  apply closeTree state6449 [] cert6449
  · simp
  · decide
def state6535 := stateFrom [24, 23, 22, 3, 1, 0] 25772998662 4324931592
def cert6535 : SearchTree := .node [(14, .node [(13, .node []), (28, .node []), (29, .node [])]), (33, .node [(19, .node [(32, .node [])]), (32, .node [])])]
theorem tree6535 : Closed state6535 := by
  apply closeTree state6535 [] cert6535
  · simp
  · decide
def state6541 := stateFrom [23, 22, 3, 1, 0] 25772998662 4308152328
def cert6541 : SearchTree := .node [(24, .hole 0)]
theorem tree6541 : Closed state6541 := by
  apply closeTree state6541 [state6535] cert6541
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6535
  · decide
def state6545 := stateFrom [24, 22, 3, 1, 0] 25771917318 4324931592
def cert6545 : SearchTree := .node []
theorem tree6545 : Closed state6545 := by
  apply closeTree state6545 [] cert6545
  · simp
  · decide
def state6550 := stateFrom [30, 22, 3, 1, 0] 25906135302 5910372456
def cert6550 : SearchTree := .node []
theorem tree6550 : Closed state6550 := by
  apply closeTree state6550 [] cert6550
  · simp
  · decide
def state6553 := stateFrom [22, 3, 1, 0] 25771917318 4299759624
def cert6553 : SearchTree := .node [(4, .hole 0), (5, .node [(23, .node [(33, .node [])])]), (8, .node []), (10, .node []), (17, .node []), (18, .node []), (20, .node []), (23, .hole 1), (24, .hole 2), (30, .hole 3)]
theorem tree6553 : Closed state6553 := by
  apply closeTree state6553 [state6449, state6541, state6545, state6550] cert6553
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree6449
    · exact tree6541
    · exact tree6545
    · exact tree6550
  · decide
def state6586 := stateFrom [4, 23, 3, 1, 0] 25774596102 6451925016
def cert6586 : SearchTree := .node [(5, .node [(33, .node [(15, .node []), (32, .node [])])]), (21, .node [(33, .node [(15, .node []), (32, .node [])])])]
theorem tree6586 : Closed state6586 := by
  apply closeTree state6586 [] cert6586
  · simp
  · decide
def state6645 := stateFrom [24, 23, 3, 1, 0] 25776119814 4321220616
def cert6645 : SearchTree := .node [(25, .node [(13, .node []), (33, .node [(19, .node []), (20, .node []), (31, .node []), (32, .node [])])])]
theorem tree6645 : Closed state6645 := by
  apply closeTree state6645 [] cert6645
  · simp
  · decide
def state6650 := stateFrom [27, 23, 3, 1, 0] 27938269206 4505768712
def cert6650 : SearchTree := .node []
theorem tree6650 : Closed state6650 := by
  apply closeTree state6650 [] cert6650
  · simp
  · decide
def state6655 := stateFrom [23, 3, 1, 0] 25774006278 4304441352
def cert6655 : SearchTree := .node [(4, .hole 0), (5, .node [(21, .node [(33, .node [(15, .node []), (32, .node [])])])]), (16, .node []), (21, .node []), (24, .hole 1), (25, .node []), (27, .hole 2)]
theorem tree6655 : Closed state6655 := by
  apply closeTree state6655 [state6586, state6645, state6650] cert6655
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree6586
    · exact tree6645
    · exact tree6650
  · decide
def state6727 := stateFrom [26, 25, 24, 3, 1, 0] 25782398982 4414524936
def cert6727 : SearchTree := .node [(33, .node [(10, .node [(21, .node [(9, .node [])])]), (20, .node []), (21, .node [(32, .node [])]), (32, .node [])])]
theorem tree6727 : Closed state6727 := by
  apply closeTree state6727 [] cert6727
  · simp
  · decide
def state6731 := stateFrom [25, 24, 3, 1, 0] 25782398982 4347415560
def cert6731 : SearchTree := .node [(26, .hole 0)]
theorem tree6731 : Closed state6731 := by
  apply closeTree state6731 [state6727] cert6731
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6727
  · decide
end E34C.Sorted35

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state6739 := stateFrom [24, 3, 1, 0] 25778196486 4313860104
def cert6739 : SearchTree := .node [(4, .node []), (5, .node [(22, .node [])]), (11, .node []), (15, .node []), (22, .node []), (25, .hole 0), (26, .node []), (31, .node [])]
theorem tree6739 : Closed state6739 := by
  apply closeTree state6739 [state6731] cert6739
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6731
  · decide
def state6803 := stateFrom [33, 26, 14, 25, 3, 1, 0] 25794975750 5878933416
def cert6803 : SearchTree := .node [(9, .node [(22, .node [])]), (10, .node [(32, .node [])]), (21, .node []), (22, .node [(32, .node [])]), (32, .node [])]
theorem tree6803 : Closed state6803 := by
  apply closeTree state6803 [] cert6803
  · simp
  · decide
def state6804 := stateFrom [26, 14, 25, 3, 1, 0] 25794975750 4401948168
def cert6804 : SearchTree := .node [(11, .node [(9, .node [(22, .node [(21, .node [])])]), (10, .node []), (22, .node [])]), (33, .hole 0)]
theorem tree6804 : Closed state6804 := by
  apply closeTree state6804 [state6803] cert6804
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6803
  · decide
def state6808 := stateFrom [14, 25, 3, 1, 0] 25786583046 4334838792
def cert6808 : SearchTree := .node [(26, .hole 0)]
theorem tree6808 : Closed state6808 := by
  apply closeTree state6808 [state6804] cert6808
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6804
  · decide
def state6850 := stateFrom [33, 27, 26, 25, 3, 1, 0] 25794975750 6413101032
def cert6850 : SearchTree := .node [(9, .node [(22, .node [])]), (10, .node [(32, .node [])]), (21, .node []), (22, .node [(32, .node [])]), (32, .node [])]
theorem tree6850 : Closed state6850 := by
  apply closeTree state6850 [] cert6850
  · simp
  · decide
def state6851 := stateFrom [27, 26, 25, 3, 1, 0] 25794975750 4534052616
def cert6851 : SearchTree := .node [(11, .node [(9, .node [(22, .node [(21, .node [])])]), (10, .node []), (22, .node [])]), (33, .hole 0)]
theorem tree6851 : Closed state6851 := by
  apply closeTree state6851 [state6850] cert6851
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6850
  · decide
def state6853 := stateFrom [26, 25, 3, 1, 0] 25794975750 4399834632
def cert6853 : SearchTree := .node [(27, .hole 0)]
theorem tree6853 : Closed state6853 := by
  apply closeTree state6853 [state6851] cert6853
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6851
  · decide
def state6859 := stateFrom [25, 3, 1, 0] 25786583046 4332725256
def cert6859 : SearchTree := .node [(4, .node [(27, .node [])]), (5, .node []), (14, .hole 0), (23, .node []), (26, .hole 1), (27, .node [])]
theorem tree6859 : Closed state6859 := by
  apply closeTree state6859 [state6808, state6853] cert6859
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree6808
    · exact tree6853
  · decide
def state6920 := stateFrom [27, 26, 3, 1, 0] 25820138502 4504687368
def cert6920 : SearchTree := .node [(28, .node [(10, .node [(9, .node []), (20, .node [])])])]
theorem tree6920 : Closed state6920 := by
  apply closeTree state6920 [] cert6920
  · simp
  · decide
def state6923 := stateFrom [32, 26, 3, 1, 0] 26340230214 6517953048
def cert6923 : SearchTree := .node []
theorem tree6923 : Closed state6923 := by
  apply closeTree state6923 [] cert6923
  · simp
  · decide
def state6924 := stateFrom [26, 3, 1, 0] 25803359238 4370469384
def cert6924 : SearchTree := .node [(4, .node [(28, .node [])]), (5, .node []), (16, .node [(27, .node [])]), (24, .node []), (27, .hole 0), (28, .node []), (30, .node []), (32, .hole 1)]
theorem tree6924 : Closed state6924 := by
  apply closeTree state6924 [state6920, state6923] cert6924
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree6920
    · exact tree6923
  · decide
def state7017 := stateFrom [28, 27, 3, 1, 0] 25870468614 4714400136
def cert7017 : SearchTree := .node [(29, .node [(9, .node [(7, .node []), (8, .node [])]), (33, .node [(8, .node []), (32, .node [])])])]
theorem tree7017 : Closed state7017 := by
  apply closeTree state7017 [] cert7017
  · simp
  · decide
def state7018 := stateFrom [29, 27, 3, 1, 0] 25836913158 5251271112
def cert7018 : SearchTree := .node []
theorem tree7018 : Closed state7018 := by
  apply closeTree state7018 [] cert7018
  · simp
  · decide
def state7020 := stateFrom [27, 3, 1, 0] 25836913158 4445964552
def cert7020 : SearchTree := .node [(4, .node []), (5, .node []), (12, .node []), (13, .node []), (15, .node []), (18, .node []), (20, .node []), (25, .node []), (28, .hole 0), (29, .hole 1)]
theorem tree7020 : Closed state7020 := by
  apply closeTree state7020 [state7017, state7018] cert7020
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree7017
    · exact tree7018
  · decide
def state7083 := stateFrom [11, 28, 3, 1, 0] 25904414982 4613737608
def cert7083 : SearchTree := .node [(20, .node [(8, .node []), (17, .node [])]), (29, .node [(8, .node []), (17, .node [])])]
theorem tree7083 : Closed state7083 := by
  apply closeTree state7083 [] cert7083
  · simp
  · decide
def state7113 := stateFrom [26, 28, 3, 1, 0] 25912414470 4664067720
def cert7113 : SearchTree := .node []
theorem tree7113 : Closed state7113 := by
  apply closeTree state7113 [] cert7113
  · simp
  · decide
def state7143 := stateFrom [33, 30, 29, 28, 3, 1, 0] 25971131142 8355054840
def cert7143 : SearchTree := .node [(6, .node []), (7, .node []), (24, .node []), (25, .node [])]
theorem tree7143 : Closed state7143 := by
  apply closeTree state7143 [] cert7143
  · simp
  · decide
def state7144 := stateFrom [30, 29, 28, 3, 1, 0] 25971131142 6207571176
def cert7144 : SearchTree := .node [(8, .node [(6, .node []), (7, .node []), (17, .node [])]), (33, .hole 0)]
theorem tree7144 : Closed state7144 := by
  apply closeTree state7144 [state7143] cert7144
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree7143
  · decide
def state7145 := stateFrom [29, 28, 3, 1, 0] 25971131142 5133829320
def cert7145 : SearchTree := .node [(30, .hole 0)]
theorem tree7145 : Closed state7145 := by
  apply closeTree state7145 [state7144] cert7145
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree7144
  · decide
def state7146 := stateFrom [30, 28, 3, 1, 0] 25904021766 6207571176
def cert7146 : SearchTree := .node []
theorem tree7146 : Closed state7146 := by
  apply closeTree state7146 [] cert7146
  · simp
  · decide
def state7147 := stateFrom [28, 3, 1, 0] 25904021766 4596958344
def cert7147 : SearchTree := .node [(4, .node []), (5, .node []), (7, .node []), (11, .hole 0), (12, .node []), (20, .node [(29, .node [(8, .node []), (17, .node [])])]), (26, .hole 1), (29, .hole 2), (30, .hole 3)]
theorem tree7147 : Closed state7147 := by
  apply closeTree state7147 [state7083, state7113, state7145, state7146] cert7147
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree7083
    · exact tree7113
    · exact tree7145
    · exact tree7146
  · decide
def state7224 := stateFrom [30, 29, 3, 1, 0] 26172457350 5972689512
def cert7224 : SearchTree := .node [(31, .node [(7, .node [(6, .node [(15, .node [])]), (14, .node []), (15, .node [])])])]
theorem tree7224 : Closed state7224 := by
  apply closeTree state7224 [] cert7224
  · simp
  · decide
def state7225 := stateFrom [31, 29, 3, 1, 0] 26038239366 8120173176
def cert7225 : SearchTree := .node []
theorem tree7225 : Closed state7225 := by
  apply closeTree state7225 [] cert7225
  · simp
  · decide
def state7226 := stateFrom [29, 3, 1, 0] 26038239366 4898947656
def cert7226 : SearchTree := .node [(4, .node []), (5, .node []), (10, .node []), (11, .node []), (16, .node []), (22, .node []), (24, .node []), (27, .node []), (30, .hole 0), (31, .hole 1)]
theorem tree7226 : Closed state7226 := by
  apply closeTree state7226 [state7224, state7225] cert7226
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree7224
    · exact tree7225
  · decide
end E34C.Sorted35
