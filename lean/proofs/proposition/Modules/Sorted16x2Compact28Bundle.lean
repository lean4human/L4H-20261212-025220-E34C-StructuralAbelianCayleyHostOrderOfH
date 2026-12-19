import Sorted16x2Compact26Bundle

namespace E34C.Sorted16x2
set_option maxRecDepth 10000
def state17240 := stateFrom [24, 8, 5, 0] 538976288 16843008
def cert17240 : SearchTree := .node [(1, .node []), (2, .node []), (6, .node []), (9, .node [])]
theorem tree17240 : Closed state17240 := by
  apply closeTree state17240 [] cert17240
  · simp
  · decide
def state17241 := stateFrom [8, 5, 0] 536870944 16777472
def cert17241 : SearchTree := .node [(9, .hole 0), (12, .node [(1, .node [(17, .node [])]), (10, .node []), (13, .node []), (17, .node [])]), (16, .hole 1), (21, .hole 2), (24, .hole 3)]
theorem tree17241 : Closed state17241 := by
  apply closeTree state17241 [state17107, state17157, state17217, state17240] cert17241
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree17107
    · exact tree17157
    · exact tree17217
    · exact tree17240
  · decide
def state17298 := stateFrom [14, 9, 5, 0] 813697072 168051328
def cert17298 : SearchTree := .node [(12, .node []), (18, .node []), (25, .node []), (30, .node [])]
theorem tree17298 : Closed state17298 := by
  apply closeTree state17298 [] cert17298
  · simp
  · decide
def state17341 := stateFrom [16, 9, 5, 0] 807411760 33620480
def cert17341 : SearchTree := .node [(12, .node [(17, .node []), (20, .node [])]), (17, .node [(20, .node [])]), (20, .node [])]
theorem tree17341 : Closed state17341 := by
  apply closeTree state17341 [] cert17341
  · simp
  · decide
def state17367 := stateFrom [20, 9, 5, 0] 805437488 36712960
def cert17367 : SearchTree := .node [(12, .node []), (24, .node [(25, .node [])]), (25, .node [])]
theorem tree17367 : Closed state17367 := by
  apply closeTree state17367 [] cert17367
  · simp
  · decide
def state17408 := stateFrom [21, 9, 5, 0] 805371952 36712960
def cert17408 : SearchTree := .node [(17, .node [(25, .node [])]), (24, .node [(25, .node [])]), (25, .node [])]
theorem tree17408 : Closed state17408 := by
  apply closeTree state17408 [] cert17408
  · simp
  · decide
def state17427 := stateFrom [24, 9, 5, 0] 807411760 50463488
def cert17427 : SearchTree := .node [(20, .node [(25, .node [])]), (25, .node [])]
theorem tree17427 : Closed state17427 := by
  apply closeTree state17427 [] cert17427
  · simp
  · decide
def state17450 := stateFrom [25, 9, 5, 0] 806359088 33620480
def cert17450 : SearchTree := .node [(13, .node []), (21, .node [(24, .node [])]), (24, .node [])]
theorem tree17450 : Closed state17450 := by
  apply closeTree state17450 [] cert17450
  · simp
  · decide
def state17451 := stateFrom [9, 5, 0] 805306416 33554944
def cert17451 : SearchTree := .node [(10, .node [(2, .node []), (11, .node []), (12, .node []), (14, .node [])]), (14, .hole 0), (16, .hole 1), (17, .node [(13, .node []), (21, .node [])]), (20, .hole 2), (21, .hole 3), (24, .hole 4), (25, .hole 5)]
theorem tree17451 : Closed state17451 := by
  apply closeTree state17451 [state17298, state17341, state17367, state17408, state17427, state17450] cert17451
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree17298
    · exact tree17341
    · exact tree17367
    · exact tree17408
    · exact tree17427
    · exact tree17450
  · decide
def state17527 := stateFrom [17, 13, 12, 5, 0] 855638832 3289090
def cert17527 : SearchTree := .node [(20, .node []), (21, .node [])]
theorem tree17527 : Closed state17527 := by
  apply closeTree state17527 [] cert17527
  · simp
  · decide
def state17528 := stateFrom [20, 13, 12, 5, 0] 587203360 3289090
def cert17528 : SearchTree := .node []
theorem tree17528 : Closed state17528 := by
  apply closeTree state17528 [] cert17528
  · simp
  · decide
def state17529 := stateFrom [21, 13, 12, 5, 0] 587203360 3223554
def cert17529 : SearchTree := .node []
theorem tree17529 : Closed state17529 := by
  apply closeTree state17529 [] cert17529
  · simp
  · decide
def state17530 := stateFrom [13, 12, 5, 0] 587203360 3158018
def cert17530 : SearchTree := .node [(4, .node [(20, .node [(24, .node [])]), (21, .node [(25, .node [])])]), (16, .node [(20, .node []), (21, .node [])]), (17, .hole 0), (20, .hole 1), (21, .hole 2)]
theorem tree17530 : Closed state17530 := by
  apply closeTree state17530 [state17527, state17528, state17529] cert17530
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree17527
    · exact tree17528
    · exact tree17529
  · decide
def state17580 := stateFrom [20, 12, 5, 0] 570556960 17830144
def cert17580 : SearchTree := .node [(1, .node []), (13, .node [(16, .node [])]), (16, .node [(21, .node [])]), (21, .node [])]
theorem tree17580 : Closed state17580 := by
  apply closeTree state17580 [] cert17580
  · simp
  · decide
def state17601 := stateFrom [24, 12, 5, 0] 572531232 17830144
def cert17601 : SearchTree := .node [(1, .node [(17, .node [])]), (17, .node [])]
theorem tree17601 : Closed state17601 := by
  apply closeTree state17601 [] cert17601
  · simp
  · decide
def state17638 := stateFrom [13, 28, 12, 5, 0] 570556962 288436496
def cert17638 : SearchTree := .node []
theorem tree17638 : Closed state17638 := by
  apply closeTree state17638 [] cert17638
  · simp
  · decide
def state17644 := stateFrom [17, 28, 12, 5, 0] 572531232 269684752
def cert17644 : SearchTree := .node [(20, .node [])]
theorem tree17644 : Closed state17644 := by
  apply closeTree state17644 [] cert17644
  · simp
  · decide
def state17650 := stateFrom [20, 28, 12, 5, 0] 587203360 269684752
def cert17650 : SearchTree := .node [(21, .node [])]
theorem tree17650 : Closed state17650 := by
  apply closeTree state17650 [] cert17650
  · simp
  · decide
def state17651 := stateFrom [21, 28, 12, 5, 0] 570425888 271659024
def cert17651 : SearchTree := .node []
theorem tree17651 : Closed state17651 := by
  apply closeTree state17651 [] cert17651
  · simp
  · decide
def state17652 := stateFrom [28, 12, 5, 0] 570425888 269553680
def cert17652 : SearchTree := .node [(1, .node [(4, .node []), (20, .node [])]), (2, .node []), (4, .node [(17, .node []), (21, .node [])]), (10, .node []), (13, .hole 0), (17, .hole 1), (20, .hole 2), (21, .hole 3)]
theorem tree17652 : Closed state17652 := by
  apply closeTree state17652 [state17638, state17644, state17650, state17651] cert17652
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree17638
    · exact tree17644
    · exact tree17650
    · exact tree17651
  · decide
def state17653 := stateFrom [12, 5, 0] 570425888 1052672
def cert17653 : SearchTree := .node [(13, .hole 0), (14, .node [(19, .node []), (21, .node [])]), (16, .node [(1, .node []), (17, .node [])]), (20, .hole 1), (24, .hole 2), (28, .hole 3)]
theorem tree17653 : Closed state17653 := by
  apply closeTree state17653 [state17530, state17580, state17601, state17652] cert17653
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree17530
    · exact tree17580
    · exact tree17601
    · exact tree17652
  · decide
def state17694 := stateFrom [21, 5, 0] 536936480 2105344
def cert17694 : SearchTree := .node []
theorem tree17694 : Closed state17694 := by
  apply closeTree state17694 [] cert17694
  · simp
  · decide
def state17695 := stateFrom [24, 5, 0] 538976288 16777472
def cert17695 : SearchTree := .node []
theorem tree17695 : Closed state17695 := by
  apply closeTree state17695 [] cert17695
  · simp
  · decide
def state17696 := stateFrom [5, 0] 536870944 0
def cert17696 : SearchTree := .node [(1, .hole 0), (2, .hole 1), (4, .hole 2), (6, .hole 3), (8, .hole 4), (9, .hole 5), (12, .hole 6), (13, .node []), (16, .node [(24, .node [(1, .node [(4, .node [])]), (2, .node []), (4, .node []), (6, .node [])])]), (21, .hole 7), (24, .hole 8)]
theorem tree17696 : Closed state17696 := by
  apply closeTree state17696 [state14895, state15828, state16226, state17023, state17241, state17451, state17653, state17694, state17695] cert17696
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree14895
    · exact tree15828
    · exact tree16226
    · exact tree17023
    · exact tree17241
    · exact tree17451
    · exact tree17653
    · exact tree17694
    · exact tree17695
  · decide
def state17755 := stateFrom [6, 1, 8, 0] 1124074244 201326786
def cert17755 : SearchTree := .node [(3, .node []), (22, .node []), (23, .node []), (31, .node [])]
theorem tree17755 : Closed state17755 := by
  apply closeTree state17755 [] cert17755
  · simp
  · decide
def state17774 := stateFrom [12, 1, 8, 0] 318767888 3158018
def cert17774 : SearchTree := .node [(5, .node [(29, .node [])]), (29, .node [])]
theorem tree17774 : Closed state17774 := by
  apply closeTree state17774 [] cert17774
  · simp
  · decide
def state17792 := stateFrom [13, 1, 8, 0] 587203360 3158018
def cert17792 : SearchTree := .node [(4, .node [(28, .node [])]), (28, .node [])]
theorem tree17792 : Closed state17792 := by
  apply closeTree state17792 [] cert17792
  · simp
  · decide
end E34C.Sorted16x2

namespace E34C.Sorted16x2
set_option maxRecDepth 10000
def state17814 := stateFrom [16, 1, 8, 0] 50332416 196610
def cert17814 : SearchTree := .node [(2, .node []), (4, .node []), (5, .node []), (6, .node [])]
theorem tree17814 : Closed state17814 := by
  apply closeTree state17814 [] cert17814
  · simp
  · decide
def state17908 := stateFrom [12, 17, 1, 8, 0] 589308704 269684754
def cert17908 : SearchTree := .node [(20, .node [])]
theorem tree17908 : Closed state17908 := by
  apply closeTree state17908 [] cert17908
  · simp
  · decide
def state17927 := stateFrom [13, 17, 1, 8, 0] 319820560 539172898
def cert17927 : SearchTree := .node [(21, .node [])]
theorem tree17927 : Closed state17927 := by
  apply closeTree state17927 [] cert17927
  · simp
  · decide
def state17928 := stateFrom [17, 1, 8, 0] 50332416 196610
def cert17928 : SearchTree := .node [(2, .node []), (4, .node [(12, .node []), (28, .node [])]), (5, .node [(13, .node []), (29, .node [])]), (6, .node []), (12, .hole 0), (13, .hole 1)]
theorem tree17928 : Closed state17928 := by
  apply closeTree state17928 [state17908, state17927] cert17928
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree17908
    · exact tree17927
  · decide
def state17929 := stateFrom [1, 8, 0] 50332416 2
def cert17929 : SearchTree := .node [(2, .node [(7, .node []), (18, .node []), (19, .node []), (27, .node [])]), (6, .hole 0), (12, .hole 1), (13, .hole 2), (16, .hole 3), (17, .hole 4)]
theorem tree17929 : Closed state17929 := by
  apply closeTree state17929 [state17755, state17774, state17792, state17814, state17928] cert17929
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree17755
    · exact tree17774
    · exact tree17792
    · exact tree17814
    · exact tree17928
  · decide
def state18022 := stateFrom [7, 2, 8, 0] 2231370056 1744830628
def cert18022 : SearchTree := .node [(1, .node []), (13, .node [])]
theorem tree18022 : Closed state18022 := by
  apply closeTree state18022 [] cert18022
  · simp
  · decide
def state18083 := stateFrom [9, 2, 8, 0] 83886402 1241514628
def cert18083 : SearchTree := .node [(3, .node []), (10, .node []), (15, .node []), (17, .node []), (20, .node []), (21, .node []), (25, .node []), (28, .node [])]
theorem tree18083 : Closed state18083 := by
  apply closeTree state18083 [] cert18083
  · simp
  · decide
def state18117 := stateFrom [11, 2, 8, 0] 2231370056 1115687428
def cert18117 : SearchTree := .node [(5, .node []), (10, .node []), (19, .node [])]
theorem tree18117 : Closed state18117 := by
  apply closeTree state18117 [] cert18117
  · simp
  · decide
def state18127 := stateFrom [12, 2, 8, 0] 352321872 1078989828
def cert18127 : SearchTree := .node [(18, .node []), (20, .node []), (30, .node [])]
theorem tree18127 : Closed state18127 := by
  apply closeTree state18127 [] cert18127
  · simp
  · decide
def state18161 := stateFrom [13, 2, 8, 0] 620757344 1084237828
def cert18161 : SearchTree := .node [(7, .node []), (10, .node []), (19, .node []), (21, .node []), (28, .node []), (31, .node [])]
theorem tree18161 : Closed state18161 := by
  apply closeTree state18161 [] cert18161
  · simp
  · decide
def state18227 := stateFrom [30, 14, 2, 8, 0] 352387408 1079268356
def cert18227 : SearchTree := .node []
theorem tree18227 : Closed state18227 := by
  apply closeTree state18227 [] cert18227
  · simp
  · decide
def state18228 := stateFrom [14, 2, 8, 0] 83886400 1075073028
def cert18228 : SearchTree := .node [(3, .node []), (5, .node []), (9, .node []), (10, .node [(18, .node [])]), (13, .node []), (15, .node []), (18, .node []), (30, .hole 0)]
theorem tree18228 : Closed state18228 := by
  apply closeTree state18228 [state18227] cert18228
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree18227
  · decide
def state18254 := stateFrom [15, 2, 8, 0] 218104256 1076404228
def cert18254 : SearchTree := .node [(9, .node []), (20, .node []), (29, .node [])]
theorem tree18254 : Closed state18254 := by
  apply closeTree state18254 [] cert18254
  · simp
  · decide
def state18317 := stateFrom [22, 16, 2, 8, 0] 84939072 1078281220
def cert18317 : SearchTree := .node []
theorem tree18317 : Closed state18317 := by
  apply closeTree state18317 [] cert18317
  · simp
  · decide
def state18318 := stateFrom [16, 2, 8, 0] 83886400 1074085892
def cert18318 : SearchTree := .node [(1, .node []), (3, .node []), (5, .node []), (7, .node []), (10, .node [(22, .node [(6, .node []), (12, .node [])])]), (22, .hole 0)]
theorem tree18318 : Closed state18318 := by
  apply closeTree state18318 [state18317] cert18318
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree18317
  · decide
def state18352 := stateFrom [18, 2, 8, 0] 88081728 1074085892
def cert18352 : SearchTree := .node [(3, .node []), (7, .node []), (11, .node []), (12, .node []), (15, .node []), (28, .node [])]
theorem tree18352 : Closed state18352 := by
  apply closeTree state18352 [] cert18352
  · simp
  · decide
def state18363 := stateFrom [22, 2, 8, 0] 84164928 1078989828
def cert18363 : SearchTree := .node [(28, .node []), (30, .node [])]
theorem tree18363 : Closed state18363 := by
  apply closeTree state18363 [] cert18363
  · simp
  · decide
def state18387 := stateFrom [30, 2, 8, 0] 88081728 1342177300
def cert18387 : SearchTree := .node [(12, .node [(20, .node [])]), (20, .node [])]
theorem tree18387 : Closed state18387 := by
  apply closeTree state18387 [] cert18387
  · simp
  · decide
def state18388 := stateFrom [2, 8, 0] 83886400 1073741828
def cert18388 : SearchTree := .node [(3, .node [(9, .node []), (10, .node []), (11, .node []), (18, .node []), (19, .node []), (28, .node []), (29, .node [])]), (7, .hole 0), (9, .hole 1), (11, .hole 2), (12, .hole 3), (13, .hole 4), (14, .hole 5), (15, .hole 6), (16, .hole 7), (18, .hole 8), (22, .hole 9), (30, .hole 10)]
theorem tree18388 : Closed state18388 := by
  apply closeTree state18388 [state18022, state18083, state18117, state18127, state18161, state18228, state18254, state18318, state18352, state18363, state18387] cert18388
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree18022
    · exact tree18083
    · exact tree18117
    · exact tree18127
    · exact tree18161
    · exact tree18228
    · exact tree18254
    · exact tree18318
    · exact tree18352
    · exact tree18363
    · exact tree18387
  · decide
def state18466 := stateFrom [23, 7, 6, 8, 0] 3238199564 210274498
def cert18466 : SearchTree := .node []
theorem tree18466 : Closed state18466 := by
  apply closeTree state18466 [] cert18466
  · simp
  · decide
def state18472 := stateFrom [7, 6, 8, 0] 3238002956 201326786
def cert18472 : SearchTree := .node [(4, .node [(9, .node [])]), (5, .node [(9, .node [])]), (9, .node []), (14, .node []), (15, .node []), (22, .node []), (23, .hole 0)]
theorem tree18472 : Closed state18472 := by
  apply closeTree state18472 [state18466] cert18472
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree18466
  · decide
def state18551 := stateFrom [9, 6, 8, 0] 1090519302 2248147528
def cert18551 : SearchTree := .node [(4, .node []), (7, .node [(11, .node [])]), (11, .node []), (13, .node []), (14, .node []), (17, .node []), (25, .node [])]
theorem tree18551 : Closed state18551 := by
  apply closeTree state18551 [] cert18551
  · simp
  · decide
def state18620 := stateFrom [26, 10, 6, 8, 0] 1091637508 340018256
def cert18620 : SearchTree := .node []
theorem tree18620 : Closed state18620 := by
  apply closeTree state18620 [] cert18620
  · simp
  · decide
def state18621 := stateFrom [10, 6, 8, 0] 1090519300 339739728
def cert18621 : SearchTree := .node [(5, .node []), (7, .node []), (9, .node []), (11, .node []), (13, .node []), (18, .node [(26, .node [])]), (22, .node []), (26, .hole 0)]
theorem tree18621 : Closed state18621 := by
  apply closeTree state18621 [state18620] cert18621
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree18620
  · decide
end E34C.Sorted16x2
