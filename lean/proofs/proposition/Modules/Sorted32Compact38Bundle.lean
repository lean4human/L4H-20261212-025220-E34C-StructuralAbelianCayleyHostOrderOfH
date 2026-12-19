import Sorted32Compact36Bundle

namespace E34C.Sorted32
set_option maxRecDepth 10000
def state24463 := stateFrom [6, 8, 0] 1090519300 67108928
def cert24463 : SearchTree := .node [(9, .node [(4, .node []), (5, .node []), (11, .node []), (13, .node []), (14, .node [])]), (10, .hole 0), (11, .hole 1), (12, .hole 2), (13, .node [(11, .node [])]), (15, .hole 3), (16, .hole 4), (18, .hole 5), (22, .hole 6), (26, .hole 7), (28, .hole 8)]
theorem tree24463 : Closed state24463 := by
  apply closeTree state24463 [state24280, state24304, state24320, state24360, state24406, state24414, state24424, state24448, state24462] cert24463
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree24280
    · exact tree24304
    · exact tree24320
    · exact tree24360
    · exact tree24406
    · exact tree24414
    · exact tree24424
    · exact tree24448
    · exact tree24462
  · decide
def state24475 := stateFrom [8, 0] 16777472 0
def cert24475 : SearchTree := .node [(1, .hole 0), (2, .hole 1), (3, .hole 2), (6, .hole 3), (12, .node [(14, .node [(18, .node []), (20, .node [])])]), (16, .node [])]
theorem tree24475 : Closed state24475 := by
  apply closeTree state24475 [state23291, state23589, state24218, state24463] cert24475
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree23291
    · exact tree23589
    · exact tree24218
    · exact tree24463
  · decide
def state24540 := stateFrom [3, 1, 16, 0] 761856 3758096398
def cert24540 : SearchTree := .node [(14, .node []), (18, .node []), (20, .node []), (22, .node [])]
theorem tree24540 : Closed state24540 := by
  apply closeTree state24540 [] cert24540
  · simp
  · decide
def state24564 := stateFrom [4, 1, 16, 0] 1282048 2952790042
def cert24564 : SearchTree := .node [(13, .node []), (19, .node []), (21, .node []), (24, .node [])]
theorem tree24564 : Closed state24564 := by
  apply closeTree state24564 [] cert24564
  · simp
  · decide
def state24601 := stateFrom [5, 1, 16, 0] 2328576 2550136882
def cert24601 : SearchTree := .node [(3, .node []), (12, .node []), (18, .node []), (19, .node []), (20, .node []), (22, .node []), (26, .node [])]
theorem tree24601 : Closed state24601 := by
  apply closeTree state24601 [] cert24601
  · simp
  · decide
def state24624 := stateFrom [6, 1, 16, 0] 4424704 2348810338
def cert24624 : SearchTree := .node [(18, .node []), (21, .node []), (23, .node [])]
theorem tree24624 : Closed state24624 := by
  apply closeTree state24624 [] cert24624
  · simp
  · decide
def state24657 := stateFrom [7, 1, 16, 0] 8618496 2248147138
def cert24657 : SearchTree := .node [(4, .node []), (10, .node []), (18, .node []), (22, .node []), (24, .node []), (30, .node [])]
theorem tree24657 : Closed state24657 := by
  apply closeTree state24657 [] cert24657
  · simp
  · decide
def state24701 := stateFrom [29, 7, 4, 10, 1, 16, 0] 604209224 2463643282
def cert24701 : SearchTree := .node [(14, .node [])]
theorem tree24701 : Closed state24701 := by
  apply closeTree state24701 [] cert24701
  · simp
  · decide
def state24702 := stateFrom [7, 4, 10, 1, 16, 0] 604209224 2463110802
def cert24702 : SearchTree := .node [(3, .node [(9, .node [])]), (6, .node [(9, .node []), (12, .node [])]), (15, .node [(9, .node []), (12, .node [])]), (29, .hole 0)]
theorem tree24702 : Closed state24702 := by
  apply closeTree state24702 [state24701] cert24702
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree24701
  · decide
def state24706 := stateFrom [4, 10, 1, 16, 0] 604209224 2429556242
def cert24706 : SearchTree := .node [(7, .hole 0)]
theorem tree24706 : Closed state24706 := by
  apply closeTree state24706 [state24702] cert24706
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree24702
  · decide
def state24726 := stateFrom [10, 1, 16, 0] 67338304 2160068098
def cert24726 : SearchTree := .node [(4, .hole 0), (7, .node []), (18, .node []), (25, .node []), (27, .node [])]
theorem tree24726 : Closed state24726 := by
  apply closeTree state24726 [state24706] cert24726
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree24706
  · decide
def state24760 := stateFrom [11, 1, 16, 0] 134447136 2153778178
def cert24760 : SearchTree := .node [(6, .node []), (18, .node []), (26, .node []), (28, .node [])]
theorem tree24760 : Closed state24760 := by
  apply closeTree state24760 [] cert24760
  · simp
  · decide
def state24784 := stateFrom [12, 1, 16, 0] 268664848 2150635522
def cert24784 : SearchTree := .node [(5, .node []), (8, .node []), (18, .node []), (27, .node []), (29, .node [])]
theorem tree24784 : Closed state24784 := by
  apply closeTree state24784 [] cert24784
  · simp
  · decide
def state24820 := stateFrom [13, 1, 16, 0] 537100296 2149068802
def cert24820 : SearchTree := .node [(4, .node []), (7, .node []), (10, .node []), (18, .node []), (23, .node []), (28, .node []), (30, .node [])]
theorem tree24820 : Closed state24820 := by
  apply closeTree state24820 [] cert24820
  · simp
  · decide
def state24844 := stateFrom [14, 1, 16, 0] 1073971204 2148294658
def cert24844 : SearchTree := .node [(3, .node []), (12, .node []), (29, .node [])]
theorem tree24844 : Closed state24844 := by
  apply closeTree state24844 [] cert24844
  · simp
  · decide
def state24877 := stateFrom [19, 1, 16, 0] 537100296 2148294658
def cert24877 : SearchTree := .node [(4, .node []), (10, .node []), (22, .node []), (26, .node []), (30, .node [])]
theorem tree24877 : Closed state24877 := by
  apply closeTree state24877 [] cert24877
  · simp
  · decide
def state24897 := stateFrom [28, 5, 3, 20, 1, 16, 0] 1342406676 2880977834
def cert24897 : SearchTree := .node [(11, .node []), (13, .node [(26, .node [])]), (26, .node [])]
theorem tree24897 : Closed state24897 := by
  apply closeTree state24897 [] cert24897
  · simp
  · decide
def state24903 := stateFrom [30, 5, 3, 20, 1, 16, 0] 1342406676 2860285098
def cert24903 : SearchTree := .node [(13, .node [(26, .node [])]), (26, .node [])]
theorem tree24903 : Closed state24903 := by
  apply closeTree state24903 [] cert24903
  · simp
  · decide
def state24904 := stateFrom [5, 3, 20, 1, 16, 0] 1342406676 2822256682
def cert24904 : SearchTree := .node [(2, .node [(6, .node [])]), (15, .node [(11, .node []), (13, .node [])]), (28, .hole 0), (30, .hole 1)]
theorem tree24904 : Closed state24904 := by
  apply closeTree state24904 [state24897, state24903] cert24904
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree24897
    · exact tree24903
  · decide
def state24911 := stateFrom [3, 20, 1, 16, 0] 1342406676 2685939722
def cert24911 : SearchTree := .node [(5, .hole 0)]
theorem tree24911 : Closed state24911 := by
  apply closeTree state24911 [state24904] cert24911
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree24904
  · decide
def state24931 := stateFrom [20, 1, 16, 0] 268664848 2149068802
def cert24931 : SearchTree := .node [(3, .hole 0), (5, .node []), (24, .node []), (29, .node [])]
theorem tree24931 : Closed state24931 := by
  apply closeTree state24931 [state24911] cert24931
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree24911
  · decide
def state24969 := stateFrom [21, 1, 16, 0] 134447136 2150635522
def cert24969 : SearchTree := .node [(4, .node []), (6, .node []), (18, .node []), (19, .node []), (26, .node []), (28, .node [])]
theorem tree24969 : Closed state24969 := by
  apply closeTree state24969 [] cert24969
  · simp
  · decide
def state24998 := stateFrom [22, 1, 16, 0] 67338304 2153778178
def cert24998 : SearchTree := .node [(5, .node []), (7, .node []), (18, .node []), (28, .node [])]
theorem tree24998 : Closed state24998 := by
  apply closeTree state24998 [] cert24998
  · simp
  · decide
end E34C.Sorted32

namespace E34C.Sorted32
set_option maxRecDepth 10000
def state25029 := stateFrom [23, 1, 16, 0] 33783936 2160068098
def cert25029 : SearchTree := .node [(6, .node []), (8, .node []), (18, .node []), (26, .node []), (28, .node []), (30, .node [])]
theorem tree25029 : Closed state25029 := by
  apply closeTree state25029 [] cert25029
  · simp
  · decide
def state25052 := stateFrom [25, 1, 16, 0] 8618496 2197815682
def cert25052 : SearchTree := .node [(10, .node [])]
theorem tree25052 : Closed state25052 := by
  apply closeTree state25052 [] cert25052
  · simp
  · decide
def state25081 := stateFrom [26, 1, 16, 0] 4424704 2248147138
def cert25081 : SearchTree := .node [(4, .node []), (9, .node []), (11, .node []), (18, .node []), (23, .node [])]
theorem tree25081 : Closed state25081 := by
  apply closeTree state25081 [] cert25081
  · simp
  · decide
def state25111 := stateFrom [27, 1, 16, 0] 2328576 2348810338
def cert25111 : SearchTree := .node [(10, .node []), (12, .node []), (14, .node []), (18, .node []), (30, .node [])]
theorem tree25111 : Closed state25111 := by
  apply closeTree state25111 [] cert25111
  · simp
  · decide
def state25138 := stateFrom [28, 1, 16, 0] 1282048 2550136882
def cert25138 : SearchTree := .node [(8, .node []), (11, .node []), (13, .node []), (18, .node []), (21, .node [])]
theorem tree25138 : Closed state25138 := by
  apply closeTree state25138 [] cert25138
  · simp
  · decide
def state25175 := stateFrom [29, 1, 16, 0] 761856 2952790042
def cert25175 : SearchTree := .node [(7, .node []), (10, .node []), (12, .node []), (14, .node []), (18, .node []), (20, .node [])]
theorem tree25175 : Closed state25175 := by
  apply closeTree state25175 [] cert25175
  · simp
  · decide
def state25202 := stateFrom [30, 1, 16, 0] 507904 3758096398
def cert25202 : SearchTree := .node [(12, .node []), (13, .node []), (19, .node [])]
theorem tree25202 : Closed state25202 := by
  apply closeTree state25202 [] cert25202
  · simp
  · decide
def state25294 := stateFrom [21, 11, 31, 1, 16, 0] 5477376 3357542438
def cert25294 : SearchTree := .node [(10, .node [(25, .node [(30, .node [])]), (30, .node [])]), (22, .node [(2, .node [(7, .node [])]), (7, .node [])])]
theorem tree25294 : Closed state25294 := by
  apply closeTree state25294 [] cert25294
  · simp
  · decide
def state25299 := stateFrom [11, 31, 1, 16, 0] 5477376 3357542438
def cert25299 : SearchTree := .node [(21, .hole 0)]
theorem tree25299 : Closed state25299 := by
  apply closeTree state25299 [state25294] cert25299
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree25294
  · decide
def state25327 := stateFrom [13, 18, 14, 31, 1, 16, 0] 269197328 3893645358
def cert25327 : SearchTree := .node [(9, .node []), (26, .node [])]
theorem tree25327 : Closed state25327 := by
  apply closeTree state25327 [] cert25327
  · simp
  · decide
def state25333 := stateFrom [19, 18, 14, 31, 1, 16, 0] 269197328 3893645358
def cert25333 : SearchTree := .node [(6, .node []), (23, .node [])]
theorem tree25333 : Closed state25333 := by
  apply closeTree state25333 [] cert25333
  · simp
  · decide
def state25341 := stateFrom [28, 18, 14, 31, 1, 16, 0] 269197328 3897840686
def cert25341 : SearchTree := .node [(9, .node [(11, .node [(26, .node [])])]), (11, .node []), (24, .node [])]
theorem tree25341 : Closed state25341 := by
  apply closeTree state25341 [] cert25341
  · simp
  · decide
def state25342 := stateFrom [18, 14, 31, 1, 16, 0] 269197328 3221504006
def cert25342 : SearchTree := .node [(4, .node [(8, .node []), (21, .node [(23, .node [(6, .node [])])]), (23, .node [])]), (13, .hole 0), (19, .hole 1), (28, .hole 2)]
theorem tree25342 : Closed state25342 := by
  apply closeTree state25342 [state25327, state25333, state25341] cert25342
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree25327
    · exact tree25333
    · exact tree25341
  · decide
def state25350 := stateFrom [14, 31, 1, 16, 0] 761856 3221504006
def cert25350 : SearchTree := .node [(18, .hole 0)]
theorem tree25350 : Closed state25350 := by
  apply closeTree state25350 [state25342] cert25350
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree25342
  · decide
def state25358 := stateFrom [18, 31, 1, 16, 0] 761856 3221504006
def cert25358 : SearchTree := .node []
theorem tree25358 : Closed state25358 := by
  apply closeTree state25358 [] cert25358
  · simp
  · decide
def state25364 := stateFrom [19, 31, 1, 16, 0] 1560576 3758628878
def cert25364 : SearchTree := .node []
theorem tree25364 : Closed state25364 := by
  apply closeTree state25364 [] cert25364
  · simp
  · decide
def state25368 := stateFrom [20, 31, 1, 16, 0] 2861056 3490713622
def cert25368 : SearchTree := .node []
theorem tree25368 : Closed state25368 := by
  apply closeTree state25368 [] cert25368
  · simp
  · decide
def state25372 := stateFrom [21, 31, 1, 16, 0] 5477376 3357542438
def cert25372 : SearchTree := .node []
theorem tree25372 : Closed state25372 := by
  apply closeTree state25372 [] cert25372
  · simp
  · decide
def state25374 := stateFrom [22, 31, 1, 16, 0] 10717696 3292529734
def cert25374 : SearchTree := .node []
theorem tree25374 : Closed state25374 := by
  apply closeTree state25374 [] cert25374
  · simp
  · decide
def state25377 := stateFrom [23, 31, 1, 16, 0] 21202176 3263169158
def cert25377 : SearchTree := .node []
theorem tree25377 : Closed state25377 := by
  apply closeTree state25377 [] cert25377
  · simp
  · decide
def state25379 := stateFrom [24, 31, 1, 16, 0] 42173056 3238002950
def cert25379 : SearchTree := .node []
theorem tree25379 : Closed state25379 := by
  apply closeTree state25379 [] cert25379
  · simp
  · decide
def state25381 := stateFrom [25, 31, 1, 16, 0] 84115776 3263169158
def cert25381 : SearchTree := .node []
theorem tree25381 : Closed state25381 := by
  apply closeTree state25381 [] cert25381
  · simp
  · decide
def state25382 := stateFrom [26, 31, 1, 16, 0] 168001696 3292529734
def cert25382 : SearchTree := .node []
theorem tree25382 : Closed state25382 := by
  apply closeTree state25382 [] cert25382
  · simp
  · decide
def state25385 := stateFrom [31, 1, 16, 0] 229376 3221225478
def cert25385 : SearchTree := .node [(6, .node []), (7, .node []), (8, .node [(24, .node [])]), (9, .node []), (10, .node []), (11, .hole 0), (12, .node []), (13, .node []), (14, .hole 1), (18, .hole 2), (19, .hole 3), (20, .hole 4), (21, .hole 5), (22, .hole 6), (23, .hole 7), (24, .hole 8), (25, .hole 9), (26, .hole 10)]
theorem tree25385 : Closed state25385 := by
  apply closeTree state25385 [state25299, state25350, state25358, state25364, state25368, state25372, state25374, state25377, state25379, state25381, state25382] cert25385
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree25299
    · exact tree25350
    · exact tree25358
    · exact tree25364
    · exact tree25368
    · exact tree25372
    · exact tree25374
    · exact tree25377
    · exact tree25379
    · exact tree25381
    · exact tree25382
  · decide
def state25386 := stateFrom [1, 16, 0] 229376 2147483650
def cert25386 : SearchTree := .node [(2, .node [(10, .node []), (19, .node []), (20, .node []), (26, .node [])]), (3, .hole 0), (4, .hole 1), (5, .hole 2), (6, .hole 3), (7, .hole 4), (9, .node [(26, .node [])]), (10, .hole 5), (11, .hole 6), (12, .hole 7), (13, .hole 8), (14, .hole 9), (19, .hole 10), (20, .hole 11), (21, .hole 12), (22, .hole 13), (23, .hole 14), (25, .hole 15), (26, .hole 16), (27, .hole 17), (28, .hole 18), (29, .hole 19), (30, .hole 20), (31, .hole 21)]
theorem tree25386 : Closed state25386 := by
  apply closeTree state25386 [state24540, state24564, state24601, state24624, state24657, state24726, state24760, state24784, state24820, state24844, state24877, state24931, state24969, state24998, state25029, state25052, state25081, state25111, state25138, state25175, state25202, state25385] cert25386
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree24540
    · exact tree24564
    · exact tree24601
    · exact tree24624
    · exact tree24657
    · exact tree24726
    · exact tree24760
    · exact tree24784
    · exact tree24820
    · exact tree24844
    · exact tree24877
    · exact tree24931
    · exact tree24969
    · exact tree24998
    · exact tree25029
    · exact tree25052
    · exact tree25081
    · exact tree25111
    · exact tree25138
    · exact tree25175
    · exact tree25202
    · exact tree25385
  · decide
def state25445 := stateFrom [4, 2, 16, 0] 1396736 1342177300
def cert25445 : SearchTree := .node [(3, .node [(19, .node [])]), (11, .node [(27, .node [])]), (22, .node []), (24, .node [])]
theorem tree25445 : Closed state25445 := by
  apply closeTree state25445 [] cert25445
  · simp
  · decide
def state25468 := stateFrom [5, 2, 16, 0] 2443264 1744830508
def cert25468 : SearchTree := .node [(13, .node []), (19, .node []), (20, .node []), (23, .node []), (26, .node [])]
theorem tree25468 : Closed state25468 := by
  apply closeTree state25468 [] cert25468
  · simp
  · decide
def state25503 := stateFrom [7, 2, 16, 0] 8733184 1241514148
def cert25503 : SearchTree := .node [(11, .node []), (20, .node []), (21, .node [])]
theorem tree25503 : Closed state25503 := by
  apply closeTree state25503 [] cert25503
  · simp
  · decide
def state25509 := stateFrom [10, 2, 16, 0] 67452992 1094714628
def cert25509 : SearchTree := .node [(28, .node [])]
theorem tree25509 : Closed state25509 := by
  apply closeTree state25509 [] cert25509
  · simp
  · decide
def state25535 := stateFrom [11, 2, 16, 0] 134561824 1084230148
def cert25535 : SearchTree := .node [(6, .node []), (7, .node []), (29, .node [])]
theorem tree25535 : Closed state25535 := by
  apply closeTree state25535 [] cert25535
  · simp
  · decide
def state25553 := stateFrom [12, 2, 16, 0] 268779536 1078989828
def cert25553 : SearchTree := .node [(7, .node []), (8, .node []), (26, .node [])]
theorem tree25553 : Closed state25553 := by
  apply closeTree state25553 [] cert25553
  · simp
  · decide
def state25593 := stateFrom [25, 27, 20, 13, 2, 16, 0] 570769544 1488468532
def cert25593 : SearchTree := .node [(22, .node [])]
theorem tree25593 : Closed state25593 := by
  apply closeTree state25593 [] cert25593
  · simp
  · decide
end E34C.Sorted32
