import Sorted33Compact20Bundle

namespace E34C.Sorted33
set_option maxRecDepth 10000
def state13283 := stateFrom [26, 19, 1, 0] 4328816898 67649664
def cert13283 : SearchTree := .node [(3, .node []), (4, .node []), (6, .node []), (11, .hole 0), (17, .node []), (20, .node []), (23, .node []), (27, .node [])]
theorem tree13283 : Closed state13283 := by
  apply closeTree state13283 [state13253] cert13283
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree13253
  · decide
def state13318 := stateFrom [27, 19, 1, 0] 4362371202 168313152
def cert13318 : SearchTree := .node [(3, .node []), (9, .node []), (12, .node []), (20, .node []), (23, .node []), (28, .node [])]
theorem tree13318 : Closed state13318 := by
  apply closeTree state13318 [] cert13318
  · simp
  · decide
def state13338 := stateFrom [28, 19, 1, 0] 4429480002 285753888
def cert13338 : SearchTree := .node [(13, .node []), (22, .node []), (25, .node [])]
theorem tree13338 : Closed state13338 := by
  apply closeTree state13338 [] cert13338
  · simp
  · decide
def state13363 := stateFrom [29, 19, 1, 0] 4563697698 545801232
def cert13363 : SearchTree := .node [(14, .node []), (20, .node []), (24, .node []), (30, .node [])]
theorem tree13363 : Closed state13363 := by
  apply closeTree state13363 [] cert13363
  · simp
  · decide
def state13392 := stateFrom [30, 19, 1, 0] 4832133138 1078478856
def cert13392 : SearchTree := .node [(12, .node []), (20, .node []), (23, .node []), (31, .node [])]
theorem tree13392 : Closed state13392 := by
  apply closeTree state13392 [] cert13392
  · simp
  · decide
def state13415 := stateFrom [31, 19, 1, 0] 5369004042 2150125572
def cert13415 : SearchTree := .node [(13, .node []), (20, .node []), (22, .node []), (25, .node []), (28, .node [])]
theorem tree13415 : Closed state13415 := by
  apply closeTree state13415 [] cert13415
  · simp
  · decide
def state13416 := stateFrom [19, 1, 0] 4295262210 540672
def cert13416 : SearchTree := .node [(21, .hole 0), (22, .hole 1), (23, .node [(8, .node []), (20, .node []), (21, .node []), (24, .node []), (30, .node [])]), (24, .hole 2), (25, .hole 3), (26, .hole 4), (27, .hole 5), (28, .hole 6), (29, .hole 7), (30, .hole 8), (31, .hole 9)]
theorem tree13416 : Closed state13416 := by
  apply closeTree state13416 [state13079, state13123, state13181, state13206, state13283, state13318, state13338, state13363, state13392, state13415] cert13416
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree13079
    · exact tree13123
    · exact tree13181
    · exact tree13206
    · exact tree13283
    · exact tree13318
    · exact tree13338
    · exact tree13363
    · exact tree13392
    · exact tree13415
  · decide
def state13484 := stateFrom [23, 20, 1, 0] 4299704322 1083188232
def cert13484 : SearchTree := .node [(4, .node []), (5, .node []), (9, .node []), (21, .node []), (31, .node [])]
theorem tree13484 : Closed state13484 := by
  apply closeTree state13484 [] cert13484
  · simp
  · decide
def state13528 := stateFrom [24, 20, 1, 0] 4303897602 554705424
def cert13528 : SearchTree := .node [(5, .node [(6, .node [])]), (6, .node []), (21, .node []), (22, .node []), (25, .node [])]
theorem tree13528 : Closed state13528 := by
  apply closeTree state13528 [] cert13528
  · simp
  · decide
def state13564 := stateFrom [25, 20, 1, 0] 4312285698 303046944
def cert13564 : SearchTree := .node [(6, .node [(16, .node [])]), (11, .node []), (16, .node []), (21, .node []), (26, .node [])]
theorem tree13564 : Closed state13564 := by
  apply closeTree state13564 [] cert13564
  · simp
  · decide
def state13591 := stateFrom [26, 20, 1, 0] 4329062658 202383552
def cert13591 : SearchTree := .node [(12, .node []), (21, .node []), (28, .node [])]
theorem tree13591 : Closed state13591 := by
  apply closeTree state13591 [] cert13591
  · simp
  · decide
def state13616 := stateFrom [28, 20, 1, 0] 4429725762 303046944
def cert13616 : SearchTree := .node [(9, .node []), (21, .node []), (26, .node []), (29, .node [])]
theorem tree13616 : Closed state13616 := by
  apply closeTree state13616 [] cert13616
  · simp
  · decide
def state13629 := stateFrom [29, 20, 1, 0] 4563943458 554705424
def cert13629 : SearchTree := .node [(30, .node [])]
theorem tree13629 : Closed state13629 := by
  apply closeTree state13629 [] cert13629
  · simp
  · decide
def state13666 := stateFrom [30, 20, 1, 0] 4832378898 1083188232
def cert13666 : SearchTree := .node [(6, .node []), (11, .node []), (16, .node []), (25, .node [])]
theorem tree13666 : Closed state13666 := by
  apply closeTree state13666 [] cert13666
  · simp
  · decide
def state13695 := stateFrom [31, 20, 1, 0] 5369249802 2152736772
def cert13695 : SearchTree := .node [(6, .node []), (12, .node []), (17, .node []), (21, .node []), (23, .node []), (26, .node []), (28, .node [])]
theorem tree13695 : Closed state13695 := by
  apply closeTree state13695 [] cert13695
  · simp
  · decide
def state13696 := stateFrom [20, 1, 0] 4295507970 1056768
def cert13696 : SearchTree := .node [(22, .node [(3, .node [(4, .node [])]), (4, .node []), (5, .node []), (6, .node []), (8, .node [])]), (23, .hole 0), (24, .hole 1), (25, .hole 2), (26, .hole 3), (28, .hole 4), (29, .hole 5), (30, .hole 6), (31, .hole 7)]
theorem tree13696 : Closed state13696 := by
  apply closeTree state13696 [state13484, state13528, state13564, state13591, state13616, state13629, state13666, state13695] cert13696
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree13484
    · exact tree13528
    · exact tree13564
    · exact tree13591
    · exact tree13616
    · exact tree13629
    · exact tree13666
    · exact tree13695
  · decide
def state13752 := stateFrom [24, 21, 1, 0] 4304413698 1092620808
def cert13752 : SearchTree := .node [(4, .node []), (8, .node []), (22, .node []), (25, .node []), (31, .node [])]
theorem tree13752 : Closed state13752 := by
  apply closeTree state13752 [] cert13752
  · simp
  · decide
def state13796 := stateFrom [25, 21, 1, 0] 4312801794 572526864
def cert13796 : SearchTree := .node [(5, .node []), (8, .node []), (12, .node []), (23, .node []), (26, .node []), (30, .node [])]
theorem tree13796 : Closed state13796 := by
  apply closeTree state13796 [] cert13796
  · simp
  · decide
def state13845 := stateFrom [27, 21, 1, 0] 4363133058 136319040
def cert13845 : SearchTree := .node [(22, .node []), (24, .node []), (28, .node [])]
theorem tree13845 : Closed state13845 := by
  apply closeTree state13845 [] cert13845
  · simp
  · decide
def state13874 := stateFrom [19, 22, 8, 28, 21, 1, 0] 4430782530 3613694892
def cert13874 : SearchTree := .node [(5, .node [])]
theorem tree13874 : Closed state13874 := by
  apply closeTree state13874 [] cert13874
  · simp
  · decide
def state13887 := stateFrom [32, 22, 8, 28, 21, 1, 0] 4430782530 3084918708
def cert13887 : SearchTree := .node [(12, .node []), (18, .node []), (26, .node [])]
theorem tree13887 : Closed state13887 := by
  apply closeTree state13887 [] cert13887
  · simp
  · decide
def state13888 := stateFrom [22, 8, 28, 21, 1, 0] 4430782530 375396768
def cert13888 : SearchTree := .node [(6, .node [(5, .node []), (12, .node []), (25, .node []), (26, .node [])]), (13, .node [(12, .node []), (26, .node [])]), (19, .hole 0), (32, .hole 1)]
theorem tree13888 : Closed state13888 := by
  apply closeTree state13888 [state13874, state13887] cert13888
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree13874
    · exact tree13887
  · decide
def state13892 := stateFrom [8, 28, 21, 1, 0] 4430241858 371200416
def cert13892 : SearchTree := .node [(22, .hole 0)]
theorem tree13892 : Closed state13892 := by
  apply closeTree state13892 [state13888] cert13892
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree13888
  · decide
end E34C.Sorted33

namespace E34C.Sorted33
set_option maxRecDepth 10000
def state13912 := stateFrom [28, 21, 1, 0] 4430241858 337645728
def cert13912 : SearchTree := .node [(8, .hole 0), (15, .node []), (22, .node []), (29, .node [])]
theorem tree13912 : Closed state13912 := by
  apply closeTree state13912 [state13892] cert13912
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree13892
  · decide
def state13933 := stateFrom [29, 21, 1, 0] 4564459554 572526864
def cert13933 : SearchTree := .node [(16, .node []), (22, .node []), (30, .node [])]
theorem tree13933 : Closed state13933 := by
  apply closeTree state13933 [] cert13933
  · simp
  · decide
def state13976 := stateFrom [25, 30, 21, 1, 0] 5101330482 1126175496
def cert13976 : SearchTree := .node [(26, .node [(4, .node [(3, .node [(9, .node [])]), (9, .node [])]), (28, .node [(15, .node [])])])]
theorem tree13976 : Closed state13976 := by
  apply closeTree state13976 [] cert13976
  · simp
  · decide
def state13981 := stateFrom [30, 21, 1, 0] 4832894994 1092620808
def cert13981 : SearchTree := .node [(10, .node []), (17, .node []), (22, .node []), (25, .hole 0), (26, .node []), (31, .node [])]
theorem tree13981 : Closed state13981 := by
  apply closeTree state13981 [state13976] cert13981
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree13976
  · decide
def state13999 := stateFrom [31, 21, 1, 0] 5369765898 2157974532
def cert13999 : SearchTree := .node [(18, .node []), (24, .node []), (28, .node [])]
theorem tree13999 : Closed state13999 := by
  apply closeTree state13999 [] cert13999
  · simp
  · decide
def state14000 := stateFrom [21, 1, 0] 4296024066 2101248
def cert14000 : SearchTree := .node [(23, .node [(3, .node []), (10, .node []), (24, .node [])]), (24, .hole 0), (25, .hole 1), (26, .node [(7, .node []), (17, .node []), (22, .node [])]), (27, .hole 2), (28, .hole 3), (29, .hole 4), (30, .hole 5), (31, .hole 6)]
theorem tree14000 : Closed state14000 := by
  apply closeTree state14000 [state13752, state13796, state13845, state13912, state13933, state13981, state13999] cert14000
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree13752
    · exact tree13796
    · exact tree13845
    · exact tree13912
    · exact tree13933
    · exact tree13981
    · exact tree13999
  · decide
def state14063 := stateFrom [25, 22, 1, 0] 4313846274 1111492872
def cert14063 : SearchTree := .node [(4, .node []), (5, .node []), (7, .node []), (16, .node []), (23, .node []), (26, .node []), (31, .node [])]
theorem tree14063 : Closed state14063 := by
  apply closeTree state14063 [] cert14063
  · simp
  · decide
def state14092 := stateFrom [26, 22, 1, 0] 4330623234 608176272
def cert14092 : SearchTree := .node [(5, .node []), (10, .node []), (14, .node []), (24, .node [])]
theorem tree14092 : Closed state14092 := by
  apply closeTree state14092 [] cert14092
  · simp
  · decide
def state14124 := stateFrom [27, 22, 1, 0] 4364177538 406849632
def cert14124 : SearchTree := .node [(6, .node []), (15, .node []), (20, .node []), (29, .node [])]
theorem tree14124 : Closed state14124 := by
  apply closeTree state14124 [] cert14124
  · simp
  · decide
def state14156 := stateFrom [29, 22, 1, 0] 4565504034 608176272
def cert14156 : SearchTree := .node [(9, .node []), (17, .node [(23, .node [])]), (23, .node []), (27, .node [])]
theorem tree14156 : Closed state14156 := by
  apply closeTree state14156 [] cert14156
  · simp
  · decide
def state14205 := stateFrom [26, 30, 22, 1, 0] 4833939474 1178601864
def cert14205 : SearchTree := .node []
theorem tree14205 : Closed state14205 := by
  apply closeTree state14205 [] cert14205
  · simp
  · decide
def state14206 := stateFrom [31, 30, 22, 1, 0] 4850717202 3258976524
def cert14206 : SearchTree := .node []
theorem tree14206 : Closed state14206 := by
  apply closeTree state14206 [] cert14206
  · simp
  · decide
def state14207 := stateFrom [30, 22, 1, 0] 4833939474 1111492872
def cert14207 : SearchTree := .node [(9, .node [(10, .node [(12, .node [(25, .node [])]), (32, .node [(19, .node [])])])]), (10, .node []), (18, .node []), (26, .hole 0), (31, .hole 1)]
theorem tree14207 : Closed state14207 := by
  apply closeTree state14207 [state14205, state14206] cert14207
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree14205
    · exact tree14206
  · decide
def state14240 := stateFrom [25, 31, 22, 1, 0] 5505028170 2202012420
def cert14240 : SearchTree := .node []
theorem tree14240 : Closed state14240 := by
  apply closeTree state14240 [] cert14240
  · simp
  · decide
def state14243 := stateFrom [31, 22, 1, 0] 5370810378 2168457732
def cert14243 : SearchTree := .node [(10, .node []), (19, .node [(25, .node [(3, .node [(9, .node []), (15, .node [])]), (27, .node [(15, .node [])])])]), (25, .hole 0)]
theorem tree14243 : Closed state14243 := by
  apply closeTree state14243 [state14240] cert14243
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree14240
  · decide
def state14244 := stateFrom [22, 1, 0] 4297068546 4196352
def cert14244 : SearchTree := .node [(24, .node [(3, .node []), (14, .node []), (25, .node [])]), (25, .hole 0), (26, .hole 1), (27, .hole 2), (29, .hole 3), (30, .hole 4), (31, .hole 5)]
theorem tree14244 : Closed state14244 := by
  apply closeTree state14244 [state14063, state14092, state14124, state14156, state14207, state14243] cert14244
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree14063
    · exact tree14092
    · exact tree14124
    · exact tree14156
    · exact tree14207
    · exact tree14243
  · decide
def state14302 := stateFrom [26, 23, 1, 0] 4332718338 1149240456
def cert14302 : SearchTree := .node [(4, .node []), (15, .node []), (24, .node []), (27, .node [])]
theorem tree14302 : Closed state14302 := by
  apply closeTree state14302 [] cert14302
  · simp
  · decide
def state14321 := stateFrom [27, 23, 1, 0] 4366272642 679478352
def cert14321 : SearchTree := .node [(5, .node []), (16, .node []), (24, .node []), (25, .node [])]
theorem tree14321 : Closed state14321 := by
  apply closeTree state14321 [] cert14321
  · simp
  · decide
def state14372 := stateFrom [24, 28, 23, 1, 0] 4970252370 293602848
def cert14372 : SearchTree := .node []
theorem tree14372 : Closed state14372 := by
  apply closeTree state14372 [] cert14372
  · simp
  · decide
def state14375 := stateFrom [26, 28, 23, 1, 0] 7654606926 377488800
def cert14375 : SearchTree := .node []
theorem tree14375 : Closed state14375 := by
  apply closeTree state14375 [] cert14375
  · simp
  · decide
def state14377 := stateFrom [29, 28, 23, 1, 0] 4433381442 813696048
def cert14377 : SearchTree := .node []
theorem tree14377 : Closed state14377 := by
  apply closeTree state14377 [] cert14377
  · simp
  · decide
def state14379 := stateFrom [28, 23, 1, 0] 4433381442 276825120
def cert14379 : SearchTree := .node [(9, .node []), (17, .node [(29, .node [(21, .node [(9, .node []), (10, .node [])]), (32, .node [(10, .node [])])])]), (24, .hole 0), (26, .hole 1), (29, .hole 2)]
theorem tree14379 : Closed state14379 := by
  apply closeTree state14379 [state14372, state14375, state14377] cert14379
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree14372
    · exact tree14375
    · exact tree14377
  · decide
def state14407 := stateFrom [16, 24, 7, 29, 23, 1, 0] 4567795746 798271440
def cert14407 : SearchTree := .node [(27, .node [])]
theorem tree14407 : Closed state14407 := by
  apply closeTree state14407 [] cert14407
  · simp
  · decide
def state14410 := stateFrom [24, 7, 29, 23, 1, 0] 4567795746 763365072
def cert14410 : SearchTree := .node [(5, .node [(21, .node [(27, .node [])]), (27, .node [])]), (11, .node [(10, .node []), (27, .node [])]), (16, .hole 0)]
theorem tree14410 : Closed state14410 := by
  apply closeTree state14410 [state14407] cert14410
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree14407
  · decide
def state14412 := stateFrom [7, 29, 23, 1, 0] 4567795746 746587344
def cert14412 : SearchTree := .node [(24, .hole 0)]
theorem tree14412 : Closed state14412 := by
  apply closeTree state14412 [state14410] cert14412
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree14410
  · decide
def state14428 := stateFrom [29, 23, 1, 0] 4567599138 679478352
def cert14428 : SearchTree := .node [(7, .hole 0), (18, .node []), (24, .node []), (26, .node []), (30, .node [])]
theorem tree14428 : Closed state14428 := by
  apply closeTree state14428 [state14412] cert14428
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree14412
  · decide
def state14452 := stateFrom [30, 23, 1, 0] 4836034578 1149240456
def cert14452 : SearchTree := .node [(8, .node []), (19, .node []), (31, .node [])]
theorem tree14452 : Closed state14452 := by
  apply closeTree state14452 [] cert14452
  · simp
  · decide
end E34C.Sorted33
