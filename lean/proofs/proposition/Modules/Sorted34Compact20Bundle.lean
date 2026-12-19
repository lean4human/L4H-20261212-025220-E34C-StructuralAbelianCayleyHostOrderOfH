import Sorted34Compact18Bundle

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state11609 := stateFrom [13, 15, 9, 22, 8, 1, 0] 8994693314 6012064564
def cert11609 : SearchTree := .node [(12, .node [(20, .node [])]), (19, .node []), (20, .node []), (26, .node [])]
theorem tree11609 : Closed state11609 := by
  apply closeTree state11609 [] cert11609
  · simp
  · decide
def state11629 := stateFrom [33, 15, 9, 22, 8, 1, 0] 8994693314 4426948356
def cert11629 : SearchTree := .node [(5, .node []), (20, .node []), (26, .node [])]
theorem tree11629 : Closed state11629 := by
  apply closeTree state11629 [] cert11629
  · simp
  · decide
def state11630 := stateFrom [15, 9, 22, 8, 1, 0] 8994693314 106484480
def cert11630 : SearchTree := .node [(6, .node [(5, .node []), (12, .node []), (19, .node [])]), (13, .hole 0), (27, .node [(20, .node []), (26, .node [])]), (33, .hole 1)]
theorem tree11630 : Closed state11630 := by
  apply closeTree state11630 [state11609, state11629] cert11630
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree11609
    · exact tree11629
  · decide
def state11636 := stateFrom [9, 22, 8, 1, 0] 8726257794 105927424
def cert11636 : SearchTree := .node [(15, .hole 0)]
theorem tree11636 : Closed state11636 := by
  apply closeTree state11636 [state11630] cert11636
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree11630
  · decide
def state11661 := stateFrom [22, 8, 1, 0] 8726257794 72372480
def cert11661 : SearchTree := .node [(9, .hole 0), (15, .node []), (23, .node []), (29, .node []), (32, .node [])]
theorem tree11661 : Closed state11661 := by
  apply closeTree state11661 [state11636] cert11661
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree11636
  · decide
def state11709 := stateFrom [24, 8, 1, 0] 8732543106 84215040
def cert11709 : SearchTree := .node [(9, .node []), (15, .node []), (17, .node []), (25, .node []), (31, .node [])]
theorem tree11709 : Closed state11709 := by
  apply closeTree state11709 [] cert11709
  · simp
  · decide
def state11749 := stateFrom [25, 8, 1, 0] 8740930690 100795136
def cert11749 : SearchTree := .node [(9, .node []), (15, .node []), (18, .node []), (26, .node []), (32, .node [])]
theorem tree11749 : Closed state11749 := by
  apply closeTree state11749 [] cert11749
  · simp
  · decide
def state11781 := stateFrom [26, 8, 1, 0] 8757707394 67436800
def cert11781 : SearchTree := .node [(15, .node []), (17, .node []), (19, .node [])]
theorem tree11781 : Closed state11781 := by
  apply closeTree state11781 [] cert11781
  · simp
  · decide
def state11835 := stateFrom [13, 28, 8, 1, 0] 9261580450 342913344
def cert11835 : SearchTree := .node []
theorem tree11835 : Closed state11835 := by
  apply closeTree state11835 [] cert11835
  · simp
  · decide
def state11842 := stateFrom [15, 28, 8, 1, 0] 8726257794 337166656
def cert11842 : SearchTree := .node []
theorem tree11842 : Closed state11842 := by
  apply closeTree state11842 [] cert11842
  · simp
  · decide
def state11848 := stateFrom [18, 28, 8, 1, 0] 8740930690 337068352
def cert11848 : SearchTree := .node []
theorem tree11848 : Closed state11848 := by
  apply closeTree state11848 [] cert11848
  · simp
  · decide
def state11854 := stateFrom [23, 28, 8, 1, 0] 9261580450 349198656
def cert11854 : SearchTree := .node []
theorem tree11854 : Closed state11854 := by
  apply closeTree state11854 [] cert11854
  · simp
  · decide
def state11858 := stateFrom [25, 28, 8, 1, 0] 10871767178 386942784
def cert11858 : SearchTree := .node []
theorem tree11858 : Closed state11858 := by
  apply closeTree state11858 [] cert11858
  · simp
  · decide
def state11860 := stateFrom [26, 28, 8, 1, 0] 13019447430 370164544
def cert11860 : SearchTree := .node []
theorem tree11860 : Closed state11860 := by
  apply closeTree state11860 [] cert11860
  · simp
  · decide
def state11862 := stateFrom [29, 28, 8, 1, 0] 8726257794 873480544
def cert11862 : SearchTree := .node []
theorem tree11862 : Closed state11862 := by
  apply closeTree state11862 [] cert11862
  · simp
  · decide
def state11863 := stateFrom [30, 28, 8, 1, 0] 13023318150 1947222384
def cert11863 : SearchTree := .node []
theorem tree11863 : Closed state11863 := by
  apply closeTree state11863 [] cert11863
  · simp
  · decide
def state11864 := stateFrom [32, 28, 8, 1, 0] 9814672530 6779060556
def cert11864 : SearchTree := .node []
theorem tree11864 : Closed state11864 := by
  apply closeTree state11864 [] cert11864
  · simp
  · decide
def state11865 := stateFrom [28, 8, 1, 0] 8724152450 336609600
def cert11865 : SearchTree := .node [(3, .node []), (5, .node []), (9, .node []), (10, .node [(26, .node [(18, .node [(20, .node [])])])]), (11, .node []), (13, .hole 0), (15, .hole 1), (18, .hole 2), (23, .hole 3), (25, .hole 4), (26, .hole 5), (29, .hole 6), (30, .hole 7), (32, .hole 8)]
theorem tree11865 : Closed state11865 := by
  apply closeTree state11865 [state11835, state11842, state11848, state11854, state11858, state11860, state11862, state11863, state11864] cert11865
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree11835
    · exact tree11842
    · exact tree11848
    · exact tree11854
    · exact tree11858
    · exact tree11860
    · exact tree11862
    · exact tree11863
    · exact tree11864
  · decide
def state11917 := stateFrom [29, 8, 1, 0] 8992587970 606085408
def cert11917 : SearchTree := .node [(9, .node [(23, .node [])]), (14, .node []), (22, .node [(23, .node [])]), (23, .node []), (30, .node [])]
theorem tree11917 : Closed state11917 := by
  apply closeTree state11917 [] cert11917
  · simp
  · decide
def state11948 := stateFrom [30, 8, 1, 0] 9261023394 1145049360
def cert11948 : SearchTree := .node [(3, .node []), (9, .node []), (13, .node []), (25, .node [])]
theorem tree11948 : Closed state11948 := by
  apply closeTree state11948 [] cert11948
  · simp
  · decide
def state11981 := stateFrom [31, 8, 1, 0] 9797894290 2222983432
def cert11981 : SearchTree := .node [(9, .node []), (12, .node []), (32, .node [])]
theorem tree11981 : Closed state11981 := by
  apply closeTree state11981 [] cert11981
  · simp
  · decide
def state12008 := stateFrom [32, 8, 1, 0] 10871636106 4378854660
def cert12008 : SearchTree := .node [(5, .node []), (15, .node []), (25, .node []), (29, .node [])]
theorem tree12008 : Closed state12008 := by
  apply closeTree state12008 [] cert12008
  · simp
  · decide
def state12009 := stateFrom [8, 1, 0] 8724152450 67109120
def cert12009 : SearchTree := .node [(10, .node [(3, .node []), (11, .node []), (17, .node []), (19, .node [])]), (11, .hole 0), (12, .hole 1), (13, .hole 2), (14, .hole 3), (16, .hole 4), (17, .hole 5), (18, .hole 6), (19, .hole 7), (20, .hole 8), (21, .hole 9), (22, .hole 10), (23, .node [(9, .node []), (30, .node [])]), (24, .hole 11), (25, .hole 12), (26, .hole 13), (28, .hole 14), (29, .hole 15), (30, .hole 16), (31, .hole 17), (32, .hole 18)]
theorem tree12009 : Closed state12009 := by
  apply closeTree state12009 [state11187, state11239, state11303, state11342, state11411, state11441, state11479, state11517, state11552, state11590, state11661, state11709, state11749, state11781, state11865, state11917, state11948, state11981, state12008] cert12009
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree11187
    · exact tree11239
    · exact tree11303
    · exact tree11342
    · exact tree11411
    · exact tree11441
    · exact tree11479
    · exact tree11517
    · exact tree11552
    · exact tree11590
    · exact tree11661
    · exact tree11709
    · exact tree11749
    · exact tree11781
    · exact tree11865
    · exact tree11917
    · exact tree11948
    · exact tree11981
    · exact tree12008
  · decide
def state12082 := stateFrom [12, 9, 1, 0] 8665434370 2185237000
def cert12082 : SearchTree := .node [(4, .node []), (10, .node []), (13, .node []), (16, .node []), (20, .node []), (32, .node [])]
theorem tree12082 : Closed state12082 := by
  apply closeTree state12082 [] cert12082
  · simp
  · decide
def state12118 := stateFrom [13, 9, 1, 0] 8661242114 1109402128
def cert12118 : SearchTree := .node [(11, .node []), (14, .node []), (21, .node []), (25, .node []), (31, .node [])]
theorem tree12118 : Closed state12118 := by
  apply closeTree state12118 [] cert12118
  · simp
  · decide
def state12149 := stateFrom [14, 9, 1, 0] 8659149058 571490848
def cert12149 : SearchTree := .node [(6, .node []), (10, .node []), (15, .node []), (30, .node []), (31, .node [])]
theorem tree12149 : Closed state12149 := by
  apply closeTree state12149 [] cert12149
  · simp
  · decide
def state12205 := stateFrom [16, 15, 9, 1, 0] 8792326530 302875200
def cert12205 : SearchTree := .node [(23, .node [(20, .node [(13, .node [])])]), (29, .node [(13, .node [(6, .node [])]), (20, .node [(6, .node [])])])]
theorem tree12205 : Closed state12205 := by
  apply closeTree state12205 [] cert12205
  · simp
  · decide
def state12215 := stateFrom [15, 9, 1, 0] 8658108674 302547520
def cert12215 : SearchTree := .node [(7, .node []), (10, .node []), (16, .hole 0), (17, .node []), (23, .node []), (29, .node [])]
theorem tree12215 : Closed state12215 := by
  apply closeTree state12215 [state12205] cert12215
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree12205
  · decide
end E34C.Sorted34

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state12254 := stateFrom [16, 9, 1, 0] 8657600770 168100480
def cert12254 : SearchTree := .node [(10, .node []), (12, .node []), (17, .node []), (24, .node []), (28, .node []), (29, .node []), (31, .node [])]
theorem tree12254 : Closed state12254 := by
  apply closeTree state12254 [] cert12254
  · simp
  · decide
def state12332 := stateFrom [16, 18, 9, 1, 0] 13086359942 34439680
def cert12332 : SearchTree := .node []
theorem tree12332 : Closed state12332 := by
  apply closeTree state12332 [] cert12332
  · simp
  · decide
def state12340 := stateFrom [19, 18, 9, 1, 0] 8673953026 34439680
def cert12340 : SearchTree := .node []
theorem tree12340 : Closed state12340 := by
  apply closeTree state12340 [] cert12340
  · simp
  · decide
def state12348 := stateFrom [28, 18, 9, 1, 0] 8674510082 436536000
def cert12348 : SearchTree := .node []
theorem tree12348 : Closed state12348 := by
  apply closeTree state12348 [] cert12348
  · simp
  · decide
def state12358 := stateFrom [30, 18, 9, 1, 0] 8663478530 1644495408
def cert12358 : SearchTree := .node [(31, .node [])]
theorem tree12358 : Closed state12358 := by
  apply closeTree state12358 [] cert12358
  · simp
  · decide
def state12360 := stateFrom [31, 18, 9, 1, 0] 8663478530 3255108120
def cert12360 : SearchTree := .node []
theorem tree12360 : Closed state12360 := by
  apply closeTree state12360 [] cert12360
  · simp
  · decide
def state12361 := stateFrom [32, 18, 9, 1, 0] 8666630402 6476333580
def cert12361 : SearchTree := .node []
theorem tree12361 : Closed state12361 := by
  apply closeTree state12361 [] cert12361
  · simp
  · decide
def state12362 := stateFrom [18, 9, 1, 0] 8657174786 33882624
def cert12362 : SearchTree := .node [(10, .node [(11, .node []), (14, .node []), (31, .node [])]), (11, .node []), (13, .node [(14, .node [])]), (14, .node []), (16, .hole 0), (19, .hole 1), (28, .hole 2), (30, .hole 3), (31, .hole 4), (32, .hole 5)]
theorem tree12362 : Closed state12362 := by
  apply closeTree state12362 [state12332, state12340, state12348, state12358, state12360, state12361] cert12362
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree12332
    · exact tree12340
    · exact tree12348
    · exact tree12358
    · exact tree12360
    · exact tree12361
  · decide
def state12398 := stateFrom [19, 9, 1, 0] 8657371394 50890240
def cert12398 : SearchTree := .node [(3, .node []), (11, .node []), (20, .node []), (25, .node [])]
theorem tree12398 : Closed state12398 := by
  apply closeTree state12398 [] cert12398
  · simp
  · decide
def state12416 := stateFrom [20, 9, 1, 0] 8657600770 43010560
def cert12416 : SearchTree := .node [(21, .node []), (24, .node []), (28, .node [])]
theorem tree12416 : Closed state12416 := by
  apply closeTree state12416 [] cert12416
  · simp
  · decide
def state12449 := stateFrom [21, 9, 1, 0] 8658108674 39858688
def cert12449 : SearchTree := .node [(7, .node []), (10, .node []), (13, .node []), (23, .node []), (29, .node []), (32, .node [])]
theorem tree12449 : Closed state12449 := by
  apply closeTree state12449 [] cert12449
  · simp
  · decide
def state12487 := stateFrom [31, 10, 23, 9, 1, 0] 8663347458 3281014296
def cert12487 : SearchTree := .node [(12, .node [(20, .node []), (25, .node [])]), (26, .node [(4, .node []), (25, .node [])]), (33, .node [(20, .node [])])]
theorem tree12487 : Closed state12487 := by
  apply closeTree state12487 [] cert12487
  · simp
  · decide
def state12488 := stateFrom [10, 23, 9, 1, 0] 8663347458 59788800
def cert12488 : SearchTree := .node [(31, .hole 0)]
theorem tree12488 : Closed state12488 := by
  apply closeTree state12488 [state12487] cert12488
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree12487
  · decide
def state12517 := stateFrom [23, 9, 1, 0] 8661242114 43010560
def cert12517 : SearchTree := .node [(10, .hole 0), (11, .node []), (15, .node []), (16, .node []), (21, .node []), (31, .node [])]
theorem tree12517 : Closed state12517 := by
  apply closeTree state12517 [state12488] cert12517
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree12488
  · decide
def state12567 := stateFrom [17, 24, 9, 1, 0] 8799652226 51348992
def cert12567 : SearchTree := .node []
theorem tree12567 : Closed state12567 := by
  apply closeTree state12567 [] cert12567
  · simp
  · decide
def state12571 := stateFrom [20, 24, 9, 1, 0] 9739176210 51955200
def cert12571 : SearchTree := .node []
theorem tree12571 : Closed state12571 := by
  apply closeTree state12571 [] cert12571
  · simp
  · decide
def state12575 := stateFrom [25, 24, 9, 1, 0] 8665762050 50890240
def cert12575 : SearchTree := .node []
theorem tree12575 : Closed state12575 := by
  apply closeTree state12575 [] cert12575
  · simp
  · decide
def state12578 := stateFrom [32, 24, 9, 1, 0] 8665434370 6493341196
def cert12578 : SearchTree := .node []
theorem tree12578 : Closed state12578 := by
  apply closeTree state12578 [] cert12578
  · simp
  · decide
def state12579 := stateFrom [24, 9, 1, 0] 8665434370 50890240
def cert12579 : SearchTree := .node [(10, .node []), (13, .node []), (16, .node [(17, .node [(7, .node []), (26, .node [(19, .node [])]), (33, .node [])])]), (17, .hole 0), (20, .hole 1), (25, .hole 2), (32, .hole 3)]
theorem tree12579 : Closed state12579 := by
  apply closeTree state12579 [state12567, state12571, state12575, state12578] cert12579
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree12567
    · exact tree12571
    · exact tree12575
    · exact tree12578
  · decide
def state12613 := stateFrom [25, 9, 1, 0] 8673821954 33882624
def cert12613 : SearchTree := .node [(15, .node []), (17, .node []), (19, .node [])]
theorem tree12613 : Closed state12613 := by
  apply closeTree state12613 [] cert12613
  · simp
  · decide
def state12689 := stateFrom [17, 27, 9, 1, 0] 8673821954 168231552
def cert12689 : SearchTree := .node [(19, .node [(24, .node [(22, .node []), (23, .node [])])])]
theorem tree12689 : Closed state12689 := by
  apply closeTree state12689 [] cert12689
  · simp
  · decide
def state12698 := stateFrom [21, 27, 9, 1, 0] 8929677634 171270784
def cert12698 : SearchTree := .node []
theorem tree12698 : Closed state12698 := by
  apply closeTree state12698 [] cert12698
  · simp
  · decide
def state12704 := stateFrom [28, 27, 9, 1, 0] 8657600770 436536000
def cert12704 : SearchTree := .node []
theorem tree12704 : Closed state12704 := by
  apply closeTree state12704 [] cert12704
  · simp
  · decide
def state12706 := stateFrom [29, 27, 9, 1, 0] 12953075974 973406944
def cert12706 : SearchTree := .node []
theorem tree12706 : Closed state12706 := by
  apply closeTree state12706 [] cert12706
  · simp
  · decide
def state12707 := stateFrom [30, 27, 9, 1, 0] 10806632714 1778713264
def cert12707 : SearchTree := .node []
theorem tree12707 : Closed state12707 := by
  apply closeTree state12707 [] cert12707
  · simp
  · decide
def state12709 := stateFrom [27, 9, 1, 0] 8657043714 168100480
def cert12709 : SearchTree := .node [(3, .node []), (6, .node []), (7, .node []), (10, .node []), (12, .node []), (13, .node []), (15, .node []), (17, .hole 0), (19, .node []), (21, .hole 1), (28, .hole 2), (29, .hole 3), (30, .hole 4)]
theorem tree12709 : Closed state12709 := by
  apply closeTree state12709 [state12689, state12698, state12704, state12706, state12707] cert12709
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree12689
    · exact tree12698
    · exact tree12704
    · exact tree12706
    · exact tree12707
  · decide
def state12750 := stateFrom [28, 9, 1, 0] 8791261570 302547520
def cert12750 : SearchTree := .node [(10, .node []), (11, .node []), (16, .node []), (17, .node []), (20, .node []), (21, .node []), (29, .node [])]
theorem tree12750 : Closed state12750 := by
  apply closeTree state12750 [] cert12750
  · simp
  · decide
def state12774 := stateFrom [29, 9, 1, 0] 8925479234 571490848
def cert12774 : SearchTree := .node [(3, .node []), (16, .node []), (21, .node []), (30, .node [])]
theorem tree12774 : Closed state12774 := by
  apply closeTree state12774 [] cert12774
  · simp
  · decide
def state12804 := stateFrom [30, 9, 1, 0] 9193914658 1109402128
def cert12804 : SearchTree := .node [(4, .node []), (14, .node []), (25, .node []), (31, .node [])]
theorem tree12804 : Closed state12804 := by
  apply closeTree state12804 [] cert12804
  · simp
  · decide
def state12846 := stateFrom [31, 9, 1, 0] 9730785554 2185237000
def cert12846 : SearchTree := .node [(3, .node []), (10, .node []), (13, .node []), (14, .node []), (20, .node []), (24, .node []), (32, .node [])]
theorem tree12846 : Closed state12846 := by
  apply closeTree state12846 [] cert12846
  · simp
  · decide
def state12878 := stateFrom [32, 9, 1, 0] 10804527370 4336912900
def cert12878 : SearchTree := .node [(6, .node []), (10, .node []), (12, .node []), (29, .node [])]
theorem tree12878 : Closed state12878 := by
  apply closeTree state12878 [] cert12878
  · simp
  · decide
end E34C.Sorted34
