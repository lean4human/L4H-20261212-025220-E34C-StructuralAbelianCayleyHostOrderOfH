import Sorted34Compact56Bundle

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state34531 := stateFrom [19, 29, 9, 2, 0] 4445963396 572178976
def cert34531 : SearchTree := .node [(31, .node [(10, .node [(20, .node [])]), (32, .node [(20, .node [])])])]
theorem tree34531 : Closed state34531 := by
  apply closeTree state34531 [] cert34531
  · simp
  · decide
def state34537 := stateFrom [22, 29, 9, 2, 0] 4431290500 575689248
def cert34537 : SearchTree := .node []
theorem tree34537 : Closed state34537 := by
  apply closeTree state34537 [] cert34537
  · simp
  · decide
def state34542 := stateFrom [25, 29, 9, 2, 0] 5503254676 579881504
def cert34542 : SearchTree := .node []
theorem tree34542 : Closed state34542 := by
  apply closeTree state34542 [] cert34542
  · simp
  · decide
def state34544 := stateFrom [26, 29, 9, 2, 0] 6576799884 655378208
def cert34544 : SearchTree := .node []
theorem tree34544 : Closed state34544 := by
  apply closeTree state34544 [] cert34544
  · simp
  · decide
def state34547 := stateFrom [30, 29, 9, 2, 0] 13021225094 1913668208
def cert34547 : SearchTree := .node []
theorem tree34547 : Closed state34547 := by
  apply closeTree state34547 [] cert34547
  · simp
  · decide
def state34549 := stateFrom [31, 29, 9, 2, 0] 4433383556 2718974504
def cert34549 : SearchTree := .node []
theorem tree34549 : Closed state34549 := by
  apply closeTree state34549 [] cert34549
  · simp
  · decide
def state34550 := stateFrom [33, 29, 9, 2, 0] 5519705236 11308909098
def cert34550 : SearchTree := .node []
theorem tree34550 : Closed state34550 := by
  apply closeTree state34550 [] cert34550
  · simp
  · decide
def state34551 := stateFrom [29, 9, 2, 0] 4429185156 571490848
def cert34551 : SearchTree := .node [(1, .node [(3, .node [])]), (3, .node []), (5, .node []), (6, .node []), (8, .node []), (11, .node [(13, .node [])]), (12, .hole 0), (13, .hole 1), (16, .hole 2), (19, .hole 3), (22, .hole 4), (25, .hole 5), (26, .hole 6), (30, .hole 7), (31, .hole 8), (33, .hole 9)]
theorem tree34551 : Closed state34551 := by
  apply closeTree state34551 [state34492, state34499, state34506, state34531, state34537, state34542, state34544, state34547, state34549, state34550] cert34551
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree34492
    · exact tree34499
    · exact tree34506
    · exact tree34531
    · exact tree34537
    · exact tree34542
    · exact tree34544
    · exact tree34547
    · exact tree34549
    · exact tree34550
  · decide
def state34579 := stateFrom [30, 9, 2, 0] 4697620676 1109402128
def cert34579 : SearchTree := .node [(3, .node []), (11, .node []), (23, .node []), (24, .node [])]
theorem tree34579 : Closed state34579 := by
  apply closeTree state34579 [] cert34579
  · simp
  · decide
def state34655 := stateFrom [24, 31, 9, 2, 0] 4966613156 2202015240
def cert34655 : SearchTree := .node [(26, .node [(15, .node [(13, .node [])]), (27, .node [(10, .node [])]), (32, .node [(30, .node [])])])]
theorem tree34655 : Closed state34655 := by
  apply closeTree state34655 [] cert34655
  · simp
  · decide
def state34660 := stateFrom [31, 9, 2, 0] 4966056100 2185237000
def cert34660 : SearchTree := .node [(3, .node []), (11, .node []), (14, .node [(16, .node [])]), (16, .node []), (20, .node []), (24, .hole 0), (26, .node []), (33, .node [])]
theorem tree34660 : Closed state34660 := by
  apply closeTree state34660 [state34655] cert34660
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree34655
  · decide
def state34700 := stateFrom [33, 9, 2, 0] 6576668812 8640267778
def cert34700 : SearchTree := .node [(1, .node []), (6, .node []), (16, .node []), (26, .node [])]
theorem tree34700 : Closed state34700 := by
  apply closeTree state34700 [] cert34700
  · simp
  · decide
def state34701 := stateFrom [9, 2, 0] 4429185156 33554944
def cert34701 : SearchTree := .node [(10, .node [(3, .node []), (16, .node []), (17, .node [])]), (12, .hole 0), (13, .hole 1), (14, .hole 2), (15, .hole 3), (17, .hole 4), (19, .hole 5), (20, .node [(13, .node []), (22, .node []), (25, .node [])]), (21, .hole 6), (22, .hole 7), (23, .hole 8), (24, .hole 9), (25, .hole 10), (26, .hole 11), (28, .hole 12), (29, .hole 13), (30, .hole 14), (31, .hole 15), (33, .hole 16)]
theorem tree34701 : Closed state34701 := by
  apply closeTree state34701 [state33762, state33795, state33861, state33913, state33964, state34076, state34145, state34174, state34221, state34254, state34287, state34378, state34408, state34551, state34579, state34660, state34700] cert34701
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree33762
    · exact tree33795
    · exact tree33861
    · exact tree33913
    · exact tree33964
    · exact tree34076
    · exact tree34145
    · exact tree34174
    · exact tree34221
    · exact tree34254
    · exact tree34287
    · exact tree34378
    · exact tree34408
    · exact tree34551
    · exact tree34579
    · exact tree34660
    · exact tree34700
  · decide
def state34771 := stateFrom [13, 10, 2, 0] 4370467076 2166367240
def cert34771 : SearchTree := .node [(12, .node []), (15, .node []), (18, .node []), (21, .node []), (24, .node [])]
theorem tree34771 : Closed state34771 := by
  apply closeTree state34771 [] cert34771
  · simp
  · decide
def state34837 := stateFrom [15, 10, 2, 0] 4364181764 554206240
def cert34837 : SearchTree := .node [(7, .node []), (12, .node []), (17, .node []), (18, .node []), (31, .node [(33, .node [])]), (33, .node [])]
theorem tree34837 : Closed state34837 := by
  apply closeTree state34837 [] cert34837
  · simp
  · decide
def state34886 := stateFrom [16, 10, 2, 0] 4363141380 285541440
def cert34886 : SearchTree := .node [(12, .node []), (18, .node [(30, .node [])]), (24, .node []), (30, .node [])]
theorem tree34886 : Closed state34886 := by
  apply closeTree state34886 [] cert34886
  · simp
  · decide
def state34931 := stateFrom [17, 10, 2, 0] 4362633476 151127168
def cert34931 : SearchTree := .node [(1, .node []), (9, .node []), (12, .node []), (18, .node []), (25, .node []), (29, .node [])]
theorem tree34931 : Closed state34931 := by
  apply closeTree state34931 [] cert34931
  · simp
  · decide
def state34984 := stateFrom [27, 11, 19, 10, 2, 0] 12952469766 193498752
def cert34984 : SearchTree := .node [(16, .node []), (33, .node [(15, .node [])])]
theorem tree34984 : Closed state34984 := by
  apply closeTree state34984 [] cert34984
  · simp
  · decide
def state34986 := stateFrom [11, 19, 10, 2, 0] 12952142086 59280896
def cert34986 : SearchTree := .node [(12, .node [(7, .node [(6, .node [])])]), (18, .node [(33, .node [])]), (27, .hole 0)]
theorem tree34986 : Closed state34986 := by
  apply closeTree state34986 [state34984] cert34986
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree34984
  · decide
def state35029 := stateFrom [19, 10, 2, 0] 4362207492 50890240
def cert35029 : SearchTree := .node [(3, .node []), (11, .hole 0), (12, .node []), (18, .node []), (21, .node [(27, .node [(6, .node [(14, .node [])])])]), (27, .node [])]
theorem tree35029 : Closed state35029 := by
  apply closeTree state35029 [state34986] cert35029
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree34986
  · decide
def state35095 := stateFrom [31, 20, 10, 2, 0] 4372900100 2702197800
def cert35095 : SearchTree := .node []
theorem tree35095 : Closed state35095 := by
  apply closeTree state35095 [] cert35095
  · simp
  · decide
def state35096 := stateFrom [33, 20, 10, 2, 0] 4372900100 10755261450
def cert35096 : SearchTree := .node []
theorem tree35096 : Closed state35096 := by
  apply closeTree state35096 [] cert35096
  · simp
  · decide
def state35097 := stateFrom [20, 10, 2, 0] 4362404100 17843200
def cert35097 : SearchTree := .node [(1, .node []), (3, .node []), (7, .node []), (12, .node [(14, .node [])]), (14, .node []), (15, .node []), (19, .node []), (31, .hole 0), (33, .hole 1)]
theorem tree35097 : Closed state35097 := by
  apply closeTree state35097 [state35095, state35096] cert35097
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree35095
    · exact tree35096
  · decide
def state35127 := stateFrom [21, 10, 2, 0] 4362633476 27274240
def cert35127 : SearchTree := .node [(25, .node [(29, .node [(15, .node [(11, .node [])]), (30, .node [(11, .node [])])])]), (27, .node []), (29, .node [])]
theorem tree35127 : Closed state35127 := by
  apply closeTree state35127 [] cert35127
  · simp
  · decide
end E34C.Sorted34

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state35167 := stateFrom [22, 10, 2, 0] 4363141380 20976640
def cert35167 : SearchTree := .node [(18, .node [(24, .node [])]), (24, .node []), (30, .node []), (33, .node [])]
theorem tree35167 : Closed state35167 := by
  apply closeTree state35167 [] cert35167
  · simp
  · decide
def state35211 := stateFrom [24, 10, 2, 0] 4366274820 17843200
def cert35211 : SearchTree := .node [(16, .node [(18, .node [])]), (17, .node []), (18, .node [])]
theorem tree35211 : Closed state35211 := by
  apply closeTree state35211 [] cert35211
  · simp
  · decide
def state35246 := stateFrom [21, 25, 10, 2, 0] 5444208916 52995584
def cert35246 : SearchTree := .node []
theorem tree35246 : Closed state35246 := by
  apply closeTree state35246 [] cert35246
  · simp
  · decide
def state35251 := stateFrom [27, 25, 10, 2, 0] 4370598148 185108096
def cert35251 : SearchTree := .node []
theorem tree35251 : Closed state35251 := by
  apply closeTree state35251 [] cert35251
  · simp
  · decide
def state35254 := stateFrom [33, 25, 10, 2, 0] 4370467076 10788308490
def cert35254 : SearchTree := .node []
theorem tree35254 : Closed state35254 := by
  apply closeTree state35254 [] cert35254
  · simp
  · decide
def state35255 := stateFrom [25, 10, 2, 0] 4370467076 50890240
def cert35255 : SearchTree := .node [(12, .node [(33, .node [(26, .node [(3, .node []), (5, .node [(24, .node [])]), (24, .node [])])])]), (14, .node []), (21, .hole 0), (27, .hole 1), (33, .hole 2)]
theorem tree35255 : Closed state35255 := by
  apply closeTree state35255 [state35246, state35251, state35254] cert35255
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree35246
    · exact tree35251
    · exact tree35254
  · decide
def state35317 := stateFrom [18, 27, 10, 2, 0] 4395631364 151454848
def cert35317 : SearchTree := .node [(19, .node [(33, .node [(7, .node []), (24, .node [])])])]
theorem tree35317 : Closed state35317 := by
  apply closeTree state35317 [] cert35317
  · simp
  · decide
def state35336 := stateFrom [19, 27, 10, 2, 0] 4395631364 151684224
def cert35336 : SearchTree := .node [(21, .node [(6, .node [])])]
theorem tree35336 : Closed state35336 := by
  apply closeTree state35336 [] cert35336
  · simp
  · decide
def state35348 := stateFrom [27, 10, 2, 0] 4395631364 151127168
def cert35348 : SearchTree := .node [(1, .node [(19, .node [(16, .node [(7, .node []), (24, .node [])])])]), (12, .node []), (18, .hole 0), (19, .hole 1), (21, .node []), (29, .node [])]
theorem tree35348 : Closed state35348 := by
  apply closeTree state35348 [state35317, state35336] cert35348
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree35317
    · exact tree35336
  · decide
def state35386 := stateFrom [11, 28, 10, 2, 0] 12952142086 327487040
def cert35386 : SearchTree := .node []
theorem tree35386 : Closed state35386 := by
  apply closeTree state35386 [] cert35386
  · simp
  · decide
def state35393 := stateFrom [19, 28, 10, 2, 0] 4395631364 286229568
def cert35393 : SearchTree := .node []
theorem tree35393 : Closed state35393 := by
  apply closeTree state35393 [] cert35393
  · simp
  · decide
def state35398 := stateFrom [24, 28, 10, 2, 0] 5436883220 289739840
def cert35398 : SearchTree := .node []
theorem tree35398 : Closed state35398 := by
  apply closeTree state35398 [] cert35398
  · simp
  · decide
def state35402 := stateFrom [27, 28, 10, 2, 0] 12952142086 453314240
def cert35402 : SearchTree := .node []
theorem tree35402 : Closed state35402 := by
  apply closeTree state35402 [] cert35402
  · simp
  · decide
def state35404 := stateFrom [30, 28, 10, 2, 0] 4363141380 1359283280
def cert35404 : SearchTree := .node []
theorem tree35404 : Closed state35404 := by
  apply closeTree state35404 [] cert35404
  · simp
  · decide
def state35405 := stateFrom [33, 28, 10, 2, 0] 4907338020 11022959690
def cert35405 : SearchTree := .node []
theorem tree35405 : Closed state35405 := by
  apply closeTree state35405 [] cert35405
  · simp
  · decide
def state35406 := stateFrom [28, 10, 2, 0] 4362076420 285541440
def cert35406 : SearchTree := .node [(1, .node [(3, .node [(7, .node []), (25, .node [(16, .node []), (23, .node [])])])]), (3, .node []), (7, .node []), (11, .hole 0), (19, .hole 1), (24, .hole 2), (27, .hole 3), (30, .hole 4), (33, .hole 5)]
theorem tree35406 : Closed state35406 := by
  apply closeTree state35406 [state35386, state35393, state35398, state35402, state35404, state35405] cert35406
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree35386
    · exact tree35393
    · exact tree35398
    · exact tree35402
    · exact tree35404
    · exact tree35405
  · decide
def state35437 := stateFrom [29, 10, 2, 0] 4496294276 554206240
def cert35437 : SearchTree := .node [(3, .node []), (12, .node []), (17, .node []), (31, .node [])]
theorem tree35437 : Closed state35437 := by
  apply closeTree state35437 [] cert35437
  · simp
  · decide
def state35471 := stateFrom [30, 10, 2, 0] 4630511940 1091585040
def cert35471 : SearchTree := .node [(3, .node []), (12, .node []), (18, .node [])]
theorem tree35471 : Closed state35471 := by
  apply closeTree state35471 [] cert35471
  · simp
  · decide
def state35505 := stateFrom [31, 10, 2, 0] 4898947364 2166367240
def cert35505 : SearchTree := .node [(12, .node []), (15, .node [(33, .node [])]), (27, .node []), (33, .node [])]
theorem tree35505 : Closed state35505 := by
  apply closeTree state35505 [] cert35505
  · simp
  · decide
def state35551 := stateFrom [33, 10, 2, 0] 6509560076 8615103490
def cert35551 : SearchTree := .node [(1, .node []), (7, .node []), (12, .node []), (15, .node []), (30, .node [])]
theorem tree35551 : Closed state35551 := by
  apply closeTree state35551 [] cert35551
  · simp
  · decide
def state35552 := stateFrom [10, 2, 0] 4362076420 16778240
def cert35552 : SearchTree := .node [(11, .node [(3, .node [(19, .node [])]), (18, .node []), (19, .node [])]), (13, .hole 0), (14, .node [(16, .node []), (29, .node [])]), (15, .hole 1), (16, .hole 2), (17, .hole 3), (19, .hole 4), (20, .hole 5), (21, .hole 6), (22, .hole 7), (24, .hole 8), (25, .hole 9), (27, .hole 10), (28, .hole 11), (29, .hole 12), (30, .hole 13), (31, .hole 14), (33, .hole 15)]
theorem tree35552 : Closed state35552 := by
  apply closeTree state35552 [state34771, state34837, state34886, state34931, state35029, state35097, state35127, state35167, state35211, state35255, state35348, state35406, state35437, state35471, state35505, state35551] cert35552
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree34771
    · exact tree34837
    · exact tree34886
    · exact tree34931
    · exact tree35029
    · exact tree35097
    · exact tree35127
    · exact tree35167
    · exact tree35211
    · exact tree35255
    · exact tree35348
    · exact tree35406
    · exact tree35437
    · exact tree35471
    · exact tree35505
    · exact tree35551
  · decide
def state35637 := stateFrom [14, 11, 2, 0] 4332720644 2156939272
def cert35637 : SearchTree := .node [(1, .node []), (5, .node []), (13, .node [(23, .node [])]), (20, .node []), (23, .node [])]
theorem tree35637 : Closed state35637 := by
  apply closeTree state35637 [] cert35637
  · simp
  · decide
def state35673 := stateFrom [15, 11, 2, 0] 4330627588 1082689552
def cert35673 : SearchTree := .node [(6, .node []), (17, .node []), (20, .node []), (24, .node []), (28, .node []), (29, .node []), (31, .node [])]
theorem tree35673 : Closed state35673 := by
  apply closeTree state35673 [] cert35673
  · simp
  · decide
def state35711 := stateFrom [16, 11, 2, 0] 4329587204 545589280
def cert35711 : SearchTree := .node [(7, .node []), (13, .node []), (18, .node [])]
theorem tree35711 : Closed state35711 := by
  apply closeTree state35711 [] cert35711
  · simp
  · decide
def state35751 := stateFrom [17, 11, 2, 0] 4329079300 276957248
def cert35751 : SearchTree := .node [(8, .node []), (13, .node []), (14, .node []), (26, .node []), (30, .node [])]
theorem tree35751 : Closed state35751 := by
  apply closeTree state35751 [] cert35751
  · simp
  · decide
def state35803 := stateFrom [10, 19, 11, 2, 0] 12918587910 92835072
def cert35803 : SearchTree := .node [(12, .node []), (28, .node [(25, .node [(7, .node [])]), (33, .node [(15, .node [])])])]
theorem tree35803 : Closed state35803 := by
  apply closeTree state35803 [] cert35803
  · simp
  · decide
def state35856 := stateFrom [20, 19, 11, 2, 0] 12918587910 77449472
def cert35856 : SearchTree := .node []
theorem tree35856 : Closed state35856 := by
  apply closeTree state35856 [] cert35856
  · simp
  · decide
def state35861 := stateFrom [21, 19, 11, 2, 0] 4345431556 78162176
def cert35861 : SearchTree := .node []
theorem tree35861 : Closed state35861 := by
  apply closeTree state35861 [] cert35861
  · simp
  · decide
def state35866 := stateFrom [28, 19, 11, 2, 0] 4328653316 344492352
def cert35866 : SearchTree := .node []
theorem tree35866 : Closed state35866 := by
  apply closeTree state35866 [] cert35866
  · simp
  · decide
def state35869 := stateFrom [29, 19, 11, 2, 0] 4345759236 747145632
def cert35869 : SearchTree := .node []
theorem tree35869 : Closed state35869 := by
  apply closeTree state35869 [] cert35869
  · simp
  · decide
end E34C.Sorted34
