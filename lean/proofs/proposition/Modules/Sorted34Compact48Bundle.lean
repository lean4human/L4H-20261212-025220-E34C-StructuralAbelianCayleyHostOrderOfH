import Sorted34Compact46Bundle

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state28123 := stateFrom [29, 4, 2, 0] 4429185156 1644167728
def cert28123 : SearchTree := .node [(1, .node []), (5, .node []), (6, .hole 0), (11, .hole 1), (12, .node []), (14, .node [(31, .node [])]), (15, .node [(31, .node [])]), (18, .node []), (21, .hole 2), (22, .hole 3), (23, .hole 4), (26, .hole 5), (28, .hole 6), (30, .hole 7), (31, .hole 8)]
theorem tree28123 : Closed state28123 := by
  apply closeTree state28123 [state28013, state28051, state28086, state28089, state28092, state28093, state28094, state28121, state28122] cert28123
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree28013
    · exact tree28051
    · exact tree28086
    · exact tree28089
    · exact tree28092
    · exact tree28093
    · exact tree28094
    · exact tree28121
    · exact tree28122
  · decide
def state28204 := stateFrom [10, 30, 4, 2, 0] 4564467780 1157629200
def cert28204 : SearchTree := .node [(24, .node [(14, .node [(11, .node []), (31, .node [])]), (17, .node []), (20, .node [(3, .node [])])])]
theorem tree28204 : Closed state28204 := by
  apply closeTree state28204 [] cert28204
  · simp
  · decide
def state28239 := stateFrom [21, 30, 4, 2, 0] 4597088836 1143513360
def cert28239 : SearchTree := .node []
theorem tree28239 : Closed state28239 := by
  apply closeTree state28239 [] cert28239
  · simp
  · decide
def state28241 := stateFrom [23, 30, 4, 2, 0] 4698177732 1151346960
def cert28241 : SearchTree := .node []
theorem tree28241 : Closed state28241 := by
  apply closeTree state28241 [] cert28241
  · simp
  · decide
def state28245 := stateFrom [24, 30, 4, 2, 0] 4564467780 1161827600
def cert28245 : SearchTree := .node []
theorem tree28245 : Closed state28245 := by
  apply closeTree state28245 [] cert28245
  · simp
  · decide
def state28247 := stateFrom [27, 30, 4, 2, 0] 6719277132 1308623760
def cert28247 : SearchTree := .node []
theorem tree28247 : Closed state28247 := by
  apply closeTree state28247 [] cert28247
  · simp
  · decide
def state28248 := stateFrom [29, 30, 4, 2, 0] 13186892358 1811939760
def cert28248 : SearchTree := .node []
theorem tree28248 : Closed state28248 := by
  apply closeTree state28248 [] cert28248
  · simp
  · decide
def state28249 := stateFrom [31, 30, 4, 2, 0] 13287555270 3825205560
def cert28249 : SearchTree := .node []
theorem tree28249 : Closed state28249 := by
  apply closeTree state28249 [] cert28249
  · simp
  · decide
def state28250 := stateFrom [30, 4, 2, 0] 4563402820 1140850960
def cert28250 : SearchTree := .node [(1, .node []), (5, .node []), (7, .node []), (10, .hole 0), (11, .node []), (13, .node []), (14, .node []), (17, .node []), (18, .node []), (21, .hole 1), (23, .hole 2), (24, .hole 3), (27, .hole 4), (29, .hole 5), (31, .hole 6)]
theorem tree28250 : Closed state28250 := by
  apply closeTree state28250 [state28204, state28239, state28241, state28245, state28247, state28248, state28249] cert28250
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree28204
    · exact tree28239
    · exact tree28241
    · exact tree28245
    · exact tree28247
    · exact tree28248
    · exact tree28249
  · decide
def state28328 := stateFrom [17, 26, 9, 31, 4, 2, 0] 4836167716 3476613016
def cert28328 : SearchTree := .node [(15, .node [])]
theorem tree28328 : Closed state28328 := by
  apply closeTree state28328 [] cert28328
  · simp
  · decide
def state28341 := stateFrom [22, 26, 9, 31, 4, 2, 0] 4836167716 3476383640
def cert28341 : SearchTree := .node [(10, .node []), (20, .node [(27, .node [])]), (27, .node [])]
theorem tree28341 : Closed state28341 := by
  apply closeTree state28341 [] cert28341
  · simp
  · decide
def state28355 := stateFrom [32, 26, 9, 31, 4, 2, 0] 4836167716 12339646426
def cert28355 : SearchTree := .node [(10, .node []), (15, .node []), (27, .node [])]
theorem tree28355 : Closed state28355 := by
  apply closeTree state28355 [] cert28355
  · simp
  · decide
def state28356 := stateFrom [26, 9, 31, 4, 2, 0] 4836167716 3472885656
def cert28356 : SearchTree := .node [(5, .node [(3, .node [(27, .node [])]), (10, .node []), (27, .node [])]), (12, .node [(10, .node [])]), (17, .hole 0), (22, .hole 1), (32, .hole 2)]
theorem tree28356 : Closed state28356 := by
  apply closeTree state28356 [state28328, state28341, state28355] cert28356
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree28328
    · exact tree28341
    · exact tree28355
  · decide
def state28386 := stateFrom [33, 9, 31, 4, 2, 0] 4852814884 11978932890
def cert28386 : SearchTree := .node [(5, .node [(17, .node []), (27, .node [])]), (10, .node []), (17, .node [(27, .node [])]), (22, .node [(17, .node [])])]
theorem tree28386 : Closed state28386 := by
  apply closeTree state28386 [] cert28386
  · simp
  · decide
def state28387 := stateFrom [9, 31, 4, 2, 0] 4836036644 3388998296
def cert28387 : SearchTree := .node [(21, .node [(5, .node [(27, .node [])]), (10, .node []), (17, .node [(27, .node [])]), (22, .node [(27, .node [])])]), (26, .hole 0), (33, .hole 1)]
theorem tree28387 : Closed state28387 := by
  apply closeTree state28387 [state28356, state28386] cert28387
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree28356
    · exact tree28386
  · decide
def state28421 := stateFrom [13, 31, 4, 2, 0] 4865720868 3365939352
def cert28421 : SearchTree := .node [(22, .node [(16, .node []), (25, .node [(23, .node [])]), (32, .node [(14, .node [])])])]
theorem tree28421 : Closed state28421 := by
  apply closeTree state28421 [] cert28421
  · simp
  · decide
def state28438 := stateFrom [14, 31, 4, 2, 0] 4848747556 3360706712
def cert28438 : SearchTree := .node [(33, .node [(5, .node [(20, .node []), (22, .node [])])])]
theorem tree28438 : Closed state28438 := by
  apply closeTree state28438 [] cert28438
  · simp
  · decide
def state28450 := stateFrom [16, 31, 4, 2, 0] 4836593700 3356835992
def cert28450 : SearchTree := .node [(33, .node [])]
theorem tree28450 : Closed state28450 := by
  apply closeTree state28450 [] cert28450
  · simp
  · decide
def state28474 := stateFrom [21, 31, 4, 2, 0] 4848747556 3358105752
def cert28474 : SearchTree := .node [(33, .node [(5, .node [(27, .node [])]), (17, .node [(27, .node [])]), (22, .node [])])]
theorem tree28474 : Closed state28474 := by
  apply closeTree state28474 [] cert28474
  · simp
  · decide
def state28478 := stateFrom [22, 31, 4, 2, 0] 4865720868 3360706712
def cert28478 : SearchTree := .node []
theorem tree28478 : Closed state28478 := by
  apply closeTree state28478 [] cert28478
  · simp
  · decide
def state28480 := stateFrom [23, 31, 4, 2, 0] 4899504420 3365939352
def cert28480 : SearchTree := .node []
theorem tree28480 : Closed state28480 := by
  apply closeTree state28480 [] cert28480
  · simp
  · decide
def state28482 := stateFrom [26, 31, 4, 2, 0] 4836036644 3439330712
def cert28482 : SearchTree := .node []
theorem tree28482 : Closed state28482 := by
  apply closeTree state28482 [] cert28482
  · simp
  · decide
def state28483 := stateFrom [30, 31, 4, 2, 0] 13488881958 3623878872
def cert28483 : SearchTree := .node []
theorem tree28483 : Closed state28483 := by
  apply closeTree state28483 [] cert28483
  · simp
  · decide
def state28484 := stateFrom [33, 31, 4, 2, 0] 4831838244 11945377946
def cert28484 : SearchTree := .node []
theorem tree28484 : Closed state28484 := by
  apply closeTree state28484 [] cert28484
  · simp
  · decide
def state28485 := stateFrom [31, 4, 2, 0] 4831838244 3355443352
def cert28485 : SearchTree := .node [(6, .node [(22, .node [(16, .node []), (25, .node [])])]), (9, .hole 0), (10, .node []), (12, .node []), (13, .hole 1), (14, .hole 2), (15, .node []), (16, .hole 3), (18, .node []), (21, .hole 4), (22, .hole 5), (23, .hole 6), (26, .hole 7), (30, .hole 8), (33, .hole 9)]
theorem tree28485 : Closed state28485 := by
  apply closeTree state28485 [state28387, state28421, state28438, state28450, state28474, state28478, state28480, state28482, state28483, state28484] cert28485
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree28387
    · exact tree28421
    · exact tree28438
    · exact tree28450
    · exact tree28474
    · exact tree28478
    · exact tree28480
    · exact tree28482
    · exact tree28483
    · exact tree28484
  · decide
def state28527 := stateFrom [17, 1, 33, 4, 2, 0] 6444883980 10201235506
def cert28527 : SearchTree := .node [(16, .node [(29, .node [])]), (21, .node [(24, .node [])])]
theorem tree28527 : Closed state28527 := by
  apply closeTree state28527 [] cert28527
  · simp
  · decide
def state28543 := stateFrom [1, 33, 4, 2, 0] 6442450956 10200547378
def cert28543 : SearchTree := .node [(7, .node [(26, .node [(18, .node []), (23, .node [])])]), (17, .hole 0), (18, .node [])]
theorem tree28543 : Closed state28543 := by
  apply closeTree state28543 [state28527] cert28543
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree28527
  · decide
def state28606 := stateFrom [21, 33, 4, 2, 0] 6446780428 10203209778
def cert28606 : SearchTree := .node []
theorem tree28606 : Closed state28606 := by
  apply closeTree state28606 [] cert28606
  · simp
  · decide
def state28608 := stateFrom [22, 33, 4, 2, 0] 6451169292 10205810738
def cert28608 : SearchTree := .node []
theorem tree28608 : Closed state28608 := by
  apply closeTree state28608 [] cert28608
  · simp
  · decide
def state28611 := stateFrom [25, 33, 4, 2, 0] 6511665420 10242492978
def cert28611 : SearchTree := .node []
theorem tree28611 : Closed state28611 := by
  apply closeTree state28611 [] cert28611
  · simp
  · decide
def state28612 := stateFrom [26, 33, 4, 2, 0] 6580867212 10284434738
def cert28612 : SearchTree := .node []
theorem tree28612 : Closed state28612 := by
  apply closeTree state28612 [] cert28612
  · simp
  · decide
def state28613 := stateFrom [27, 33, 4, 2, 0] 6719277132 10368320178
def cert28613 : SearchTree := .node []
theorem tree28613 : Closed state28613 := by
  apply closeTree state28613 [] cert28613
  · simp
  · decide
def state28614 := stateFrom [30, 33, 4, 2, 0] 6509560076 10468982898
def cert28614 : SearchTree := .node []
theorem tree28614 : Closed state28614 := by
  apply closeTree state28614 [] cert28614
  · simp
  · decide
end E34C.Sorted34

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state28615 := stateFrom [33, 4, 2, 0] 6442450956 10200547378
def cert28615 : SearchTree := .node [(1, .hole 0), (6, .node []), (7, .node []), (10, .node []), (12, .node []), (15, .node []), (16, .node []), (17, .node []), (18, .node []), (21, .hole 1), (22, .hole 2), (25, .hole 3), (26, .hole 4), (27, .hole 5), (30, .hole 6)]
theorem tree28615 : Closed state28615 := by
  apply closeTree state28615 [state28543, state28606, state28608, state28611, state28612, state28613, state28614] cert28615
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree28543
    · exact tree28606
    · exact tree28608
    · exact tree28611
    · exact tree28612
    · exact tree28613
    · exact tree28614
  · decide
def state28616 := stateFrom [4, 2, 0] 4294967300 1073741840
def cert28616 : SearchTree := .node [(5, .hole 0), (7, .hole 1), (8, .hole 2), (9, .hole 3), (10, .hole 4), (11, .hole 5), (12, .hole 6), (13, .hole 7), (14, .hole 8), (15, .hole 9), (16, .hole 10), (17, .hole 11), (19, .hole 12), (21, .hole 13), (22, .hole 14), (23, .hole 15), (24, .hole 16), (25, .hole 17), (26, .hole 18), (27, .hole 19), (28, .hole 20), (29, .hole 21), (30, .hole 22), (31, .hole 23), (33, .hole 24)]
theorem tree28616 : Closed state28616 := by
  apply closeTree state28616 [state24756, state24884, state25075, state25219, state25333, state25499, state25614, state25743, state26007, state26108, state26261, state26352, state26772, state27070, state27156, state27310, state27414, state27586, state27661, state27775, state27956, state28123, state28250, state28485, state28615] cert28616
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree24756
    · exact tree24884
    · exact tree25075
    · exact tree25219
    · exact tree25333
    · exact tree25499
    · exact tree25614
    · exact tree25743
    · exact tree26007
    · exact tree26108
    · exact tree26261
    · exact tree26352
    · exact tree26772
    · exact tree27070
    · exact tree27156
    · exact tree27310
    · exact tree27414
    · exact tree27586
    · exact tree27661
    · exact tree27775
    · exact tree27956
    · exact tree28123
    · exact tree28250
    · exact tree28485
    · exact tree28615
  · decide
def state28680 := stateFrom [31, 8, 6, 9, 5, 2, 0] 15166603406 1992301424
def cert28680 : SearchTree := .node [(28, .node []), (30, .node [])]
theorem tree28680 : Closed state28680 := by
  apply closeTree state28680 [] cert28680
  · simp
  · decide
def state28681 := stateFrom [8, 6, 9, 5, 2, 0] 15166603406 1979712368
def cert28681 : SearchTree := .node [(27, .node [(25, .node []), (26, .node [(30, .node [])]), (28, .node []), (30, .node [])]), (31, .hole 0)]
theorem tree28681 : Closed state28681 := by
  apply closeTree state28681 [state28680] cert28681
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree28680
  · decide
def state28691 := stateFrom [6, 9, 5, 2, 0] 15166603406 1912603248
def cert28691 : SearchTree := .node [(8, .hole 0)]
theorem tree28691 : Closed state28691 := by
  apply closeTree state28691 [state28681] cert28691
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree28681
  · decide
def state28733 := stateFrom [9, 5, 2, 0] 6576668812 1644167728
def cert28733 : SearchTree := .node [(6, .hole 0), (8, .node []), (11, .node []), (12, .node []), (16, .node []), (24, .node []), (25, .node [])]
theorem tree28733 : Closed state28733 := by
  apply closeTree state28733 [state28691] cert28733
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree28691
  · decide
def state28774 := stateFrom [13, 7, 10, 5, 2, 0] 6777995596 698363040
def cert28774 : SearchTree := .node [(6, .node [(14, .node [])]), (32, .node [(24, .node []), (29, .node [])])]
theorem tree28774 : Closed state28774 := by
  apply closeTree state28774 [] cert28774
  · simp
  · decide
def state28789 := stateFrom [7, 10, 5, 2, 0] 6509560076 687867040
def cert28789 : SearchTree := .node [(9, .node [(30, .node [(29, .node [])])]), (13, .hole 0), (18, .node [])]
theorem tree28789 : Closed state28789 := by
  apply closeTree state28789 [state28774] cert28789
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree28774
  · decide
def state28841 := stateFrom [10, 5, 2, 0] 6509560076 553649184
def cert28841 : SearchTree := .node [(1, .node []), (7, .hole 0), (9, .node [(13, .node [])]), (11, .node []), (12, .node []), (13, .node []), (18, .node []), (21, .node [])]
theorem tree28841 : Closed state28841 := by
  apply closeTree state28841 [state28789] cert28841
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree28789
  · decide
def state28898 := stateFrom [30, 11, 5, 2, 0] 6476562956 1887438960
def cert28898 : SearchTree := .node []
theorem tree28898 : Closed state28898 := by
  apply closeTree state28898 [] cert28898
  · simp
  · decide
def state28899 := stateFrom [11, 5, 2, 0] 6476005900 813697120
def cert28899 : SearchTree := .node [(7, .node [(8, .node [(31, .node [(29, .node [])])])]), (8, .node []), (13, .node []), (14, .node []), (19, .node []), (30, .hole 0)]
theorem tree28899 : Closed state28899 := by
  apply closeTree state28899 [state28898] cert28899
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree28898
  · decide
def state28933 := stateFrom [12, 5, 2, 0] 6459229196 675287200
def cert28933 : SearchTree := .node [(8, .node []), (9, .node []), (15, .node []), (22, .node []), (29, .node [])]
theorem tree28933 : Closed state28933 := by
  apply closeTree state28933 [] cert28933
  · simp
  · decide
def state28977 := stateFrom [13, 5, 2, 0] 6450841612 606085408
def cert28977 : SearchTree := .node [(7, .node []), (9, .node []), (15, .node []), (16, .node []), (28, .node [])]
theorem tree28977 : Closed state28977 := by
  apply closeTree state28977 [] cert28977
  · simp
  · decide
def state29007 := stateFrom [14, 5, 2, 0] 6446649356 571490848
def cert29007 : SearchTree := .node [(11, .node []), (16, .node []), (17, .node []), (29, .node [])]
theorem tree29007 : Closed state29007 := by
  apply closeTree state29007 [] cert29007
  · simp
  · decide
def state29053 := stateFrom [26, 15, 5, 2, 0] 6452946956 621315360
def cert29053 : SearchTree := .node [(28, .node [(11, .node [(9, .node []), (14, .node [])]), (21, .node [(10, .node [(19, .node [])]), (19, .node [])])])]
theorem tree29053 : Closed state29053 := by
  apply closeTree state29053 [] cert29053
  · simp
  · decide
def state29056 := stateFrom [15, 5, 2, 0] 6444556300 554206240
def cert29056 : SearchTree := .node [(7, .node []), (18, .node []), (26, .hole 0), (28, .node [])]
theorem tree29056 : Closed state29056 := by
  apply closeTree state29056 [state29053] cert29056
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree29053
  · decide
def state29079 := stateFrom [16, 5, 2, 0] 6443515916 545589280
def cert29079 : SearchTree := .node [(7, .node []), (18, .node []), (19, .node []), (30, .node [])]
theorem tree29079 : Closed state29079 := by
  apply closeTree state29079 [] cert29079
  · simp
  · decide
def state29135 := stateFrom [17, 5, 2, 0] 6443008012 541200416
def cert29135 : SearchTree := .node [(1, .node []), (7, .node []), (8, .node []), (11, .node []), (18, .node []), (20, .node []), (24, .node [])]
theorem tree29135 : Closed state29135 := by
  apply closeTree state29135 [] cert29135
  · simp
  · decide
def state29215 := stateFrom [16, 19, 5, 2, 0] 6450972684 538820640
def cert29215 : SearchTree := .node []
theorem tree29215 : Closed state29215 := by
  apply closeTree state29215 [] cert29215
  · simp
  · decide
def state29220 := stateFrom [18, 19, 5, 2, 0] 15034621966 538820640
def cert29220 : SearchTree := .node []
theorem tree29220 : Closed state29220 := by
  apply closeTree state29220 [] cert29220
  · simp
  · decide
def state29243 := stateFrom [21, 19, 5, 2, 0] 6442909708 540598304
def cert29243 : SearchTree := .node [(22, .node [(32, .node [(14, .node []), (15, .node [])])])]
theorem tree29243 : Closed state29243 := by
  apply closeTree state29243 [] cert29243
  · simp
  · decide
def state29247 := stateFrom [22, 19, 5, 2, 0] 6442582028 542691360
def cert29247 : SearchTree := .node []
theorem tree29247 : Closed state29247 := by
  apply closeTree state29247 [] cert29247
  · simp
  · decide
def state29250 := stateFrom [23, 19, 5, 2, 0] 7516651548 548988960
def cert29250 : SearchTree := .node []
theorem tree29250 : Closed state29250 := by
  apply closeTree state29250 [] cert29250
  · simp
  · decide
def state29259 := stateFrom [28, 19, 5, 2, 0] 6484527628 874037600
def cert29259 : SearchTree := .node [(30, .node [])]
theorem tree29259 : Closed state29259 := by
  apply closeTree state29259 [] cert29259
  · simp
  · decide
def state29261 := stateFrom [29, 19, 5, 2, 0] 6459360268 672710816
def cert29261 : SearchTree := .node []
theorem tree29261 : Closed state29261 := by
  apply closeTree state29261 [] cert29261
  · simp
  · decide
def state29262 := stateFrom [30, 19, 5, 2, 0] 6484527628 1880670320
def cert29262 : SearchTree := .node []
theorem tree29262 : Closed state29262 := by
  apply closeTree state29262 [] cert29262
  · simp
  · decide
def state29263 := stateFrom [19, 5, 2, 0] 6442582028 538492960
def cert29263 : SearchTree := .node [(1, .node []), (6, .node []), (7, .node [(29, .node [])]), (8, .node []), (11, .node []), (12, .node []), (13, .node []), (16, .hole 0), (18, .hole 1), (21, .hole 2), (22, .hole 3), (23, .hole 4), (28, .hole 5), (29, .hole 6), (30, .hole 7)]
theorem tree29263 : Closed state29263 := by
  apply closeTree state29263 [state29215, state29220, state29243, state29247, state29250, state29259, state29261, state29262] cert29263
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree29215
    · exact tree29220
    · exact tree29243
    · exact tree29247
    · exact tree29250
    · exact tree29259
    · exact tree29261
    · exact tree29262
  · decide
def state29311 := stateFrom [32, 22, 21, 20, 5, 2, 0] 15032844302 1777925296
def cert29311 : SearchTree := .node [(14, .node []), (15, .node [])]
theorem tree29311 : Closed state29311 := by
  apply closeTree state29311 [] cert29311
  · simp
  · decide
end E34C.Sorted34
