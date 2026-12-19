import Sorted34Compact76Bundle

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state47059 := stateFrom [26, 2, 17, 0] 34243072 4378854660
def cert47059 : SearchTree := .node [(7, .node []), (11, .node [(27, .node [])]), (14, .node []), (21, .node []), (27, .node []), (31, .node [])]
theorem tree47059 : Closed state47059 := by
  apply closeTree state47059 [] cert47059
  · simp
  · decide
def state47103 := stateFrom [30, 27, 2, 17, 0] 2433385544 5538587284
def cert47103 : SearchTree := .node []
theorem tree47103 : Closed state47103 := by
  apply closeTree state47103 [] cert47103
  · simp
  · decide
def state47106 := stateFrom [27, 2, 17, 0] 17466368 4462740100
def cert47106 : SearchTree := .node [(3, .node []), (6, .node [(23, .node [])]), (8, .node []), (12, .node []), (21, .node []), (23, .node []), (26, .node []), (30, .hole 0)]
theorem tree47106 : Closed state47106 := by
  apply closeTree state47106 [state47103] cert47106
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree47103
  · decide
def state47152 := stateFrom [28, 2, 17, 0] 9078784 4630511940
def cert47152 : SearchTree := .node [(5, .node [(25, .node [(23, .node [])])]), (9, .node []), (13, .node []), (21, .node []), (24, .node []), (25, .node [])]
theorem tree47152 : Closed state47152 := by
  apply closeTree state47152 [] cert47152
  · simp
  · decide
def state47179 := stateFrom [29, 2, 17, 0] 4886528 4966056100
def cert47179 : SearchTree := .node [(10, .node []), (14, .node []), (21, .node []), (26, .node [])]
theorem tree47179 : Closed state47179 := by
  apply closeTree state47179 [] cert47179
  · simp
  · decide
def state47229 := stateFrom [30, 2, 17, 0] 2793472 5637144660
def cert47229 : SearchTree := .node [(3, .node []), (5, .node []), (9, .node []), (11, .node []), (16, .node []), (23, .node []), (33, .node [])]
theorem tree47229 : Closed state47229 := by
  apply closeTree state47229 [] cert47229
  · simp
  · decide
def state47269 := stateFrom [25, 31, 2, 17, 0] 278579264 7079985964
def cert47269 : SearchTree := .node []
theorem tree47269 : Closed state47269 := by
  apply closeTree state47269 [] cert47269
  · simp
  · decide
def state47272 := stateFrom [31, 2, 17, 0] 1753088 6979321900
def cert47272 : SearchTree := .node [(8, .node [(25, .node [])]), (9, .node []), (11, .node []), (12, .node []), (16, .node []), (21, .node []), (22, .node []), (25, .hole 0)]
theorem tree47272 : Closed state47272 := by
  apply closeTree state47272 [state47269] cert47272
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree47269
  · decide
def state47363 := stateFrom [14, 22, 12, 32, 2, 17, 0] 18531328 8124698940
def cert47363 : SearchTree := .node [(4, .node [(33, .node [(23, .node [])])]), (28, .node [(33, .node [(9, .node [])])]), (33, .node [])]
theorem tree47363 : Closed state47363 := by
  apply closeTree state47363 [] cert47363
  · simp
  · decide
def state47371 := stateFrom [20, 22, 12, 32, 2, 17, 0] 18531328 8124698940
def cert47371 : SearchTree := .node [(1, .node [(6, .node [(25, .node [])]), (30, .node [(11, .node [])])]), (6, .node []), (30, .node [])]
theorem tree47371 : Closed state47371 := by
  apply closeTree state47371 [] cert47371
  · simp
  · decide
def state47382 := stateFrom [24, 22, 12, 32, 2, 17, 0] 18531328 6111105460
def cert47382 : SearchTree := .node [(4, .node [(9, .node [(23, .node []), (28, .node [])])]), (9, .node []), (33, .node [])]
theorem tree47382 : Closed state47382 := by
  apply closeTree state47382 [] cert47382
  · simp
  · decide
def state47384 := stateFrom [22, 12, 32, 2, 17, 0] 18531328 5909778484
def cert47384 : SearchTree := .node [(10, .node [(1, .node []), (25, .node [(30, .node [(6, .node []), (11, .node [])])]), (30, .node [])]), (14, .hole 0), (20, .hole 1), (24, .hole 2)]
theorem tree47384 : Closed state47384 := by
  apply closeTree state47384 [state47363, state47371, state47382] cert47384
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree47363
    · exact tree47371
    · exact tree47382
  · decide
def state47388 := stateFrom [12, 32, 2, 17, 0] 18531328 5909778484
def cert47388 : SearchTree := .node [(22, .hole 0)]
theorem tree47388 : Closed state47388 := by
  apply closeTree state47388 [state47384] cert47388
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree47384
  · decide
def state47406 := stateFrom [11, 21, 13, 32, 2, 17, 0] 76187904 5689583188
def cert47406 : SearchTree := .node [(3, .node []), (22, .node [])]
theorem tree47406 : Closed state47406 := by
  apply closeTree state47406 [] cert47406
  · simp
  · decide
def state47416 := stateFrom [23, 21, 13, 32, 2, 17, 0] 76187904 5689583188
def cert47416 : SearchTree := .node [(12, .node []), (31, .node [])]
theorem tree47416 : Closed state47416 := by
  apply closeTree state47416 [] cert47416
  · simp
  · decide
def state47426 := stateFrom [26, 21, 13, 32, 2, 17, 0] 76187904 6226454132
def cert47426 : SearchTree := .node [(3, .node [(7, .node [(22, .node [])])]), (7, .node []), (18, .node [])]
theorem tree47426 : Closed state47426 := by
  apply closeTree state47426 [] cert47426
  · simp
  · decide
def state47429 := stateFrom [21, 13, 32, 2, 17, 0] 76187904 5370814484
def cert47429 : SearchTree := .node [(8, .node [(16, .node []), (27, .node [(31, .node [(12, .node [])])]), (31, .node [])]), (11, .hole 0), (23, .hole 1), (26, .hole 2)]
theorem tree47429 : Closed state47429 := by
  apply closeTree state47429 [state47406, state47416, state47426] cert47429
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree47406
    · exact tree47416
    · exact tree47426
  · decide
def state47436 := stateFrom [13, 32, 2, 17, 0] 9078784 5370814484
def cert47436 : SearchTree := .node [(21, .hole 0)]
theorem tree47436 : Closed state47436 := by
  apply closeTree state47436 [state47429] cert47436
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree47429
  · decide
def state47444 := stateFrom [14, 32, 2, 17, 0] 5214208 7517257756
def cert47444 : SearchTree := .node []
theorem tree47444 : Closed state47444 := by
  apply closeTree state47444 [] cert47444
  · simp
  · decide
def state47449 := stateFrom [20, 32, 2, 17, 0] 5214208 7517257756
def cert47449 : SearchTree := .node []
theorem tree47449 : Closed state47449 := by
  apply closeTree state47449 [] cert47449
  · simp
  · decide
def state47456 := stateFrom [21, 32, 2, 17, 0] 9078784 5370814484
def cert47456 : SearchTree := .node []
theorem tree47456 : Closed state47456 := by
  apply closeTree state47456 [] cert47456
  · simp
  · decide
def state47460 := stateFrom [22, 32, 2, 17, 0] 18531328 5909778484
def cert47460 : SearchTree := .node []
theorem tree47460 : Closed state47460 := by
  apply closeTree state47460 [] cert47460
  · simp
  · decide
def state47463 := stateFrom [23, 32, 2, 17, 0] 36348416 5645535316
def cert47463 : SearchTree := .node []
theorem tree47463 : Closed state47463 := by
  apply closeTree state47463 [] cert47463
  · simp
  · decide
def state47465 := stateFrom [24, 32, 2, 17, 0] 71995648 5519705236
def cert47465 : SearchTree := .node []
theorem tree47465 : Closed state47465 := by
  apply closeTree state47465 [] cert47465
  · simp
  · decide
def state47468 := stateFrom [25, 32, 2, 17, 0] 143296640 5469373204
def cert47468 : SearchTree := .node []
theorem tree47468 : Closed state47468 := by
  apply closeTree state47468 [] cert47468
  · simp
  · decide
def state47471 := stateFrom [26, 32, 2, 17, 0] 285901888 5469373204
def cert47471 : SearchTree := .node []
theorem tree47471 : Closed state47471 := by
  apply closeTree state47471 [] cert47471
  · simp
  · decide
def state47472 := stateFrom [27, 32, 2, 17, 0] 571114016 5519705236
def cert47472 : SearchTree := .node []
theorem tree47472 : Closed state47472 := by
  apply closeTree state47472 [] cert47472
  · simp
  · decide
def state47473 := stateFrom [29, 32, 2, 17, 0] 2282389640 5909778484
def cert47473 : SearchTree := .node []
theorem tree47473 : Closed state47473 := by
  apply closeTree state47473 [] cert47473
  · simp
  · decide
def state47474 := stateFrom [31, 32, 2, 17, 0] 9127493666 7517257756
def cert47474 : SearchTree := .node []
theorem tree47474 : Closed state47474 := by
  apply closeTree state47474 [] cert47474
  · simp
  · decide
def state47475 := stateFrom [32, 2, 17, 0] 688128 5368709140
def cert47475 : SearchTree := .node [(3, .node []), (5, .node [(29, .node [])]), (7, .node []), (8, .node []), (9, .node []), (10, .node []), (11, .node []), (12, .hole 0), (13, .hole 1), (14, .hole 2), (20, .hole 3), (21, .hole 4), (22, .hole 5), (23, .hole 6), (24, .hole 7), (25, .hole 8), (26, .hole 9), (27, .hole 10), (29, .hole 11), (31, .hole 12)]
theorem tree47475 : Closed state47475 := by
  apply closeTree state47475 [state47388, state47436, state47444, state47449, state47456, state47460, state47463, state47465, state47468, state47471, state47472, state47473, state47474] cert47475
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree47388
    · exact tree47436
    · exact tree47444
    · exact tree47449
    · exact tree47456
    · exact tree47460
    · exact tree47463
    · exact tree47465
    · exact tree47468
    · exact tree47471
    · exact tree47472
    · exact tree47473
    · exact tree47474
  · decide
def state47506 := stateFrom [33, 2, 17, 0] 1015808 15032385550
def cert47506 : SearchTree := .node [(14, .node []), (20, .node []), (21, .node []), (24, .node [])]
theorem tree47506 : Closed state47506 := by
  apply closeTree state47506 [] cert47506
  · simp
  · decide
end E34C.Sorted34

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state47507 := stateFrom [2, 17, 0] 688128 4294967300
def cert47507 : SearchTree := .node [(3, .node [(11, .node []), (16, .node []), (21, .node []), (22, .node []), (23, .node [])]), (4, .hole 0), (5, .hole 1), (6, .hole 2), (7, .hole 3), (8, .hole 4), (9, .hole 5), (10, .hole 6), (11, .hole 7), (12, .hole 8), (13, .hole 9), (14, .hole 10), (16, .hole 11), (18, .hole 12), (20, .hole 13), (22, .hole 14), (23, .hole 15), (24, .hole 16), (25, .hole 17), (26, .hole 18), (27, .hole 19), (28, .hole 20), (29, .hole 21), (30, .hole 22), (31, .hole 23), (32, .hole 24), (33, .hole 25)]
theorem tree47507 : Closed state47507 := by
  apply closeTree state47507 [state46311, state46350, state46381, state46411, state46449, state46480, state46519, state46587, state46621, state46659, state46696, state46742, state46810, state46849, state46893, state46918, state46956, state47022, state47059, state47106, state47152, state47179, state47229, state47272, state47475, state47506] cert47507
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree46311
    · exact tree46350
    · exact tree46381
    · exact tree46411
    · exact tree46449
    · exact tree46480
    · exact tree46519
    · exact tree46587
    · exact tree46621
    · exact tree46659
    · exact tree46696
    · exact tree46742
    · exact tree46810
    · exact tree46849
    · exact tree46893
    · exact tree46918
    · exact tree46956
    · exact tree47022
    · exact tree47059
    · exact tree47106
    · exact tree47152
    · exact tree47179
    · exact tree47229
    · exact tree47272
    · exact tree47475
    · exact tree47506
  · decide
def state47508 := stateFrom [17, 0] 131072 0
def cert47508 : SearchTree := .node [(1, .hole 0), (2, .hole 1)]
theorem tree47508 : Closed state47508 := by
  apply closeTree state47508 [state46206, state47507] cert47508
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree46206
    · exact tree47507
  · decide
def state47509 := stateFrom [0] 0 0
def cert47509 : SearchTree := .node [(1, .hole 0), (2, .hole 1), (17, .hole 2)]
theorem tree47509 : Closed state47509 := by
  apply closeTree state47509 [state22837, state44744, state47508] cert47509
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree22837
    · exact tree44744
    · exact tree47508
  · decide
end E34C.Sorted34
