import Sorted30Compact10Bundle

namespace E34C.Sorted30
set_option maxRecDepth 10000
def state8207 := stateFrom [11, 5, 2, 0] 404750860 50858080
def cert8207 : SearchTree := .node [(8, .node []), (14, .node []), (20, .node []), (26, .node [])]
theorem tree8207 : Closed state8207 := by
  apply closeTree state8207 [] cert8207
  · simp
  · decide
def state8239 := stateFrom [13, 5, 2, 0] 403179532 37888288
def cert8239 : SearchTree := .node [(16, .node []), (24, .node [])]
theorem tree8239 : Closed state8239 := by
  apply closeTree state8239 [] cert8239
  · simp
  · decide
def state8251 := stateFrom [14, 5, 2, 0] 402919436 35734048
def cert8251 : SearchTree := .node [(17, .node [])]
theorem tree8251 : Closed state8251 := by
  apply closeTree state8251 [] cert8251
  · simp
  · decide
def state8274 := stateFrom [15, 5, 2, 0] 402792460 34636832
def cert8274 : SearchTree := .node [(12, .node []), (18, .node []), (22, .node [])]
theorem tree8274 : Closed state8274 := by
  apply closeTree state8274 [] cert8274
  · simp
  · decide
def state8317 := stateFrom [17, 5, 2, 0] 402685964 33959968
def cert8317 : SearchTree := .node [(7, .node []), (8, .node []), (11, .node []), (14, .node []), (19, .node [(20, .node [])]), (20, .node []), (26, .node [])]
theorem tree8317 : Closed state8317 := by
  apply closeTree state8317 [] cert8317
  · simp
  · decide
def state8335 := stateFrom [18, 5, 2, 0] 402735116 33959968
def cert8335 : SearchTree := .node [(19, .node [(20, .node [])]), (20, .node []), (21, .node [])]
theorem tree8335 : Closed state8335 := by
  apply closeTree state8335 [] cert8335
  · simp
  · decide
def state8356 := stateFrom [19, 5, 2, 0] 402792460 34162720
def cert8356 : SearchTree := .node [(18, .node [(20, .node [])]), (20, .node [])]
theorem tree8356 : Closed state8356 := by
  apply closeTree state8356 [] cert8356
  · simp
  · decide
def state8382 := stateFrom [20, 5, 2, 0] 402919436 34636832
def cert8382 : SearchTree := .node [(8, .node []), (17, .node []), (19, .node []), (23, .node [])]
theorem tree8382 : Closed state8382 := by
  apply closeTree state8382 [] cert8382
  · simp
  · decide
def state8396 := stateFrom [21, 5, 2, 0] 403179532 35734048
def cert8396 : SearchTree := .node [(24, .node [])]
theorem tree8396 : Closed state8396 := by
  apply closeTree state8396 [] cert8396
  · simp
  · decide
def state8414 := stateFrom [22, 5, 2, 0] 403702796 37888288
def cert8414 : SearchTree := .node [(7, .node []), (25, .node [])]
theorem tree8414 : Closed state8414 := by
  apply closeTree state8414 [] cert8414
  · simp
  · decide
def state8437 := stateFrom [23, 5, 2, 0] 404750860 42209440
def cert8437 : SearchTree := .node [(8, .node []), (14, .node []), (20, .node []), (26, .node [])]
theorem tree8437 : Closed state8437 := by
  apply closeTree state8437 [] cert8437
  · simp
  · decide
def state8452 := stateFrom [24, 5, 2, 0] 406847756 50858080
def cert8452 : SearchTree := .node [(21, .node [])]
theorem tree8452 : Closed state8452 := by
  apply closeTree state8452 [] cert8452
  · simp
  · decide
def state8473 := stateFrom [25, 5, 2, 0] 411041932 34604064
def cert8473 : SearchTree := .node [(12, .node []), (22, .node [])]
theorem tree8473 : Closed state8473 := by
  apply closeTree state8473 [] cert8473
  · simp
  · decide
def state8490 := stateFrom [26, 5, 2, 0] 419430476 102761008
def cert8490 : SearchTree := .node [(11, .node []), (20, .node []), (23, .node [])]
theorem tree8490 : Closed state8490 := by
  apply closeTree state8490 [] cert8490
  · simp
  · decide
def state8546 := stateFrom [29, 5, 2, 0] 402653196 587202658
def cert8546 : SearchTree := .node [(1, .node []), (7, .node []), (8, .node []), (14, .node []), (17, .node []), (20, .node []), (26, .node [])]
theorem tree8546 : Closed state8546 := by
  apply closeTree state8546 [] cert8546
  · simp
  · decide
def state8547 := stateFrom [5, 2, 0] 402653196 33554464
def cert8547 : SearchTree := .node [(6, .node [(8, .node []), (9, .node [])]), (9, .hole 0), (10, .node [(7, .node []), (13, .node [])]), (11, .hole 1), (12, .node [(15, .node [])]), (13, .hole 2), (14, .hole 3), (15, .hole 4), (17, .hole 5), (18, .hole 6), (19, .hole 7), (20, .hole 8), (21, .hole 9), (22, .hole 10), (23, .hole 11), (24, .hole 12), (25, .hole 13), (26, .hole 14), (29, .hole 15)]
theorem tree8547 : Closed state8547 := by
  apply closeTree state8547 [state8162, state8207, state8239, state8251, state8274, state8317, state8335, state8356, state8382, state8396, state8414, state8437, state8452, state8473, state8490, state8546] cert8547
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree8162
    · exact tree8207
    · exact tree8239
    · exact tree8251
    · exact tree8274
    · exact tree8317
    · exact tree8335
    · exact tree8356
    · exact tree8382
    · exact tree8396
    · exact tree8414
    · exact tree8437
    · exact tree8452
    · exact tree8473
    · exact tree8490
    · exact tree8546
  · decide
def state8615 := stateFrom [9, 6, 2, 0] 343933076 153092680
def cert8615 : SearchTree := .node [(5, .node []), (8, .node []), (10, .node []), (11, .node []), (13, .node [])]
theorem tree8615 : Closed state8615 := by
  apply closeTree state8615 [] cert8615
  · simp
  · decide
def state8677 := stateFrom [12, 6, 2, 0] 336593940 17043520
def cert8677 : SearchTree := .node [(8, .node []), (14, .node [(16, .node [])]), (16, .node [])]
theorem tree8677 : Closed state8677 := by
  apply closeTree state8677 [] cert8677
  · simp
  · decide
def state8704 := stateFrom [13, 6, 2, 0] 336070676 25305280
def cert8704 : SearchTree := .node [(15, .node [(17, .node [])]), (17, .node [])]
theorem tree8704 : Closed state8704 := by
  apply closeTree state8704 [] cert8704
  · simp
  · decide
def state8733 := stateFrom [14, 6, 2, 0] 335810580 21053760
def cert8733 : SearchTree := .node [(10, .node []), (16, .node []), (24, .node [])]
theorem tree8733 : Closed state8733 := by
  apply closeTree state8733 [] cert8733
  · simp
  · decide
def state8754 := stateFrom [15, 6, 2, 0] 335683604 18907712
def cert8754 : SearchTree := .node [(8, .node []), (10, .node []), (23, .node [])]
theorem tree8754 : Closed state8754 := by
  apply closeTree state8754 [] cert8754
  · simp
  · decide
def state8788 := stateFrom [17, 6, 2, 0] 335577108 17442880
def cert8788 : SearchTree := .node [(8, .node []), (10, .node []), (13, .node []), (21, .node [])]
theorem tree8788 : Closed state8788 := by
  apply closeTree state8788 [] cert8788
  · simp
  · decide
def state8828 := stateFrom [18, 6, 2, 0] 335626260 17043520
def cert8828 : SearchTree := .node [(8, .node []), (20, .node [(22, .node [])]), (22, .node [])]
theorem tree8828 : Closed state8828 := by
  apply closeTree state8828 [] cert8828
  · simp
  · decide
def state8851 := stateFrom [20, 6, 2, 0] 335810580 17908800
def cert8851 : SearchTree := .node [(8, .node []), (24, .node [])]
theorem tree8851 : Closed state8851 := by
  apply closeTree state8851 [] cert8851
  · simp
  · decide
def state8899 := stateFrom [10, 21, 6, 2, 0] 336070676 24151872
def cert8899 : SearchTree := .node [(23, .node [(11, .node []), (26, .node [])])]
theorem tree8899 : Closed state8899 := by
  apply closeTree state8899 [] cert8899
  · simp
  · decide
def state8925 := stateFrom [23, 21, 6, 2, 0] 336209940 27296448
def cert8925 : SearchTree := .node [(25, .node [(11, .node []), (26, .node [])])]
theorem tree8925 : Closed state8925 := by
  apply closeTree state8925 [] cert8925
  · simp
  · decide
def state8927 := stateFrom [25, 21, 6, 2, 0] 336070676 60850912
def cert8927 : SearchTree := .node []
theorem tree8927 : Closed state8927 := by
  apply closeTree state8927 [] cert8927
  · simp
  · decide
def state8929 := stateFrom [21, 6, 2, 0] 336070676 18907712
def cert8929 : SearchTree := .node [(8, .node [(10, .node [(11, .node []), (26, .node [])]), (25, .node [(11, .node []), (26, .node [])])]), (10, .hole 0), (17, .node []), (23, .hole 1), (25, .hole 2)]
theorem tree8929 : Closed state8929 := by
  apply closeTree state8929 [state8899, state8925, state8927] cert8929
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree8899
    · exact tree8925
    · exact tree8927
  · decide
end E34C.Sorted30

namespace E34C.Sorted30
set_option maxRecDepth 10000
def state8944 := stateFrom [22, 6, 2, 0] 336593940 21053760
def cert8944 : SearchTree := .node [(24, .node [])]
theorem tree8944 : Closed state8944 := by
  apply closeTree state8944 [] cert8944
  · simp
  · decide
def state8960 := stateFrom [23, 6, 2, 0] 337642004 25305280
def cert8960 : SearchTree := .node [(8, .node []), (25, .node []), (27, .node [])]
theorem tree8960 : Closed state8960 := by
  apply closeTree state8960 [] cert8960
  · simp
  · decide
def state8998 := stateFrom [24, 6, 2, 0] 339738900 17043520
def cert8998 : SearchTree := .node [(14, .node [(16, .node [])]), (16, .node []), (20, .node [])]
theorem tree8998 : Closed state8998 := by
  apply closeTree state8998 [] cert8998
  · simp
  · decide
def state9023 := stateFrom [25, 6, 2, 0] 343933076 50858080
def cert9023 : SearchTree := .node [(8, .node []), (10, .node []), (21, .node []), (27, .node []), (29, .node [])]
theorem tree9023 : Closed state9023 := by
  apply closeTree state9023 [] cert9023
  · simp
  · decide
def state9045 := stateFrom [27, 6, 2, 0] 369098804 153092680
def cert9045 : SearchTree := .node [(1, .node []), (29, .node [])]
theorem tree9045 : Closed state9045 := by
  apply closeTree state9045 [] cert9045
  · simp
  · decide
def state9068 := stateFrom [29, 6, 2, 0] 469762076 562036930
def cert9068 : SearchTree := .node [(1, .node [])]
theorem tree9068 : Closed state9068 := by
  apply closeTree state9068 [] cert9068
  · simp
  · decide
def state9069 := stateFrom [6, 2, 0] 335544340 16777280
def cert9069 : SearchTree := .node [(7, .node [(9, .node [(11, .node [])]), (10, .node []), (11, .node [])]), (9, .hole 0), (11, .node [(13, .node []), (15, .node [])]), (12, .hole 1), (13, .hole 2), (14, .hole 3), (15, .hole 4), (17, .hole 5), (18, .hole 6), (20, .hole 7), (21, .hole 8), (22, .hole 9), (23, .hole 10), (24, .hole 11), (25, .hole 12), (27, .hole 13), (29, .hole 14)]
theorem tree9069 : Closed state9069 := by
  apply closeTree state9069 [state8615, state8677, state8704, state8733, state8754, state8788, state8828, state8851, state8929, state8944, state8960, state8998, state9023, state9045, state9068] cert9069
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree8615
    · exact tree8677
    · exact tree8704
    · exact tree8733
    · exact tree8754
    · exact tree8788
    · exact tree8828
    · exact tree8851
    · exact tree8929
    · exact tree8944
    · exact tree8960
    · exact tree8998
    · exact tree9023
    · exact tree9045
    · exact tree9068
  · decide
def state9166 := stateFrom [14, 7, 2, 0] 302256164 8470656
def cert9166 : SearchTree := .node [(9, .node []), (16, .node []), (19, .node [])]
theorem tree9166 : Closed state9166 := by
  apply closeTree state9166 [] cert9166
  · simp
  · decide
def state9192 := stateFrom [15, 7, 2, 0] 302129188 12616064
def cert9192 : SearchTree := .node [(10, .node []), (11, .node []), (12, .node []), (20, .node []), (26, .node [])]
theorem tree9192 : Closed state9192 := by
  apply closeTree state9192 [] cert9192
  · simp
  · decide
def state9223 := stateFrom [17, 7, 2, 0] 302022692 9577600
def cert9223 : SearchTree := .node [(9, .node []), (12, .node []), (19, .node []), (22, .node [])]
theorem tree9223 : Closed state9223 := by
  apply closeTree state9223 [] cert9223
  · simp
  · decide
def state9235 := stateFrom [18, 7, 2, 0] 302071844 9181312
def cert9235 : SearchTree := .node [(23, .node [])]
theorem tree9235 : Closed state9235 := by
  apply closeTree state9235 [] cert9235
  · simp
  · decide
def state9248 := stateFrom [19, 7, 2, 0] 302129188 9181312
def cert9248 : SearchTree := .node []
theorem tree9248 : Closed state9248 := by
  apply closeTree state9248 [] cert9248
  · simp
  · decide
def state9261 := stateFrom [20, 7, 2, 0] 302256164 9577600
def cert9261 : SearchTree := .node [(22, .node [])]
theorem tree9261 : Closed state9261 := by
  apply closeTree state9261 [] cert9261
  · simp
  · decide
def state9276 := stateFrom [21, 7, 2, 0] 302516260 10568320
def cert9276 : SearchTree := .node [(26, .node [])]
theorem tree9276 : Closed state9276 := by
  apply closeTree state9276 [] cert9276
  · simp
  · decide
def state9296 := stateFrom [22, 7, 2, 0] 303039524 12616064
def cert9296 : SearchTree := .node [(9, .node []), (17, .node []), (24, .node [])]
theorem tree9296 : Closed state9296 := by
  apply closeTree state9296 [] cert9296
  · simp
  · decide
def state9317 := stateFrom [23, 7, 2, 0] 304087588 8470656
def cert9317 : SearchTree := .node [(18, .node [])]
theorem tree9317 : Closed state9317 := by
  apply closeTree state9317 [] cert9317
  · simp
  · decide
def state9328 := stateFrom [24, 7, 2, 0] 306184484 25305280
def cert9328 : SearchTree := .node [(29, .node [])]
theorem tree9328 : Closed state9328 := by
  apply closeTree state9328 [] cert9328
  · simp
  · decide
def state9344 := stateFrom [26, 7, 2, 0] 318767204 76023952
def cert9344 : SearchTree := .node [(1, .node [])]
theorem tree9344 : Closed state9344 := by
  apply closeTree state9344 [] cert9344
  · simp
  · decide
def state9376 := stateFrom [27, 7, 2, 0] 301989924 143656072
def cert9376 : SearchTree := .node [(9, .node []), (12, .node []), (22, .node []), (29, .node [])]
theorem tree9376 : Closed state9376 := by
  apply closeTree state9376 [] cert9376
  · simp
  · decide
def state9400 := stateFrom [29, 7, 2, 0] 436207660 549454210
def cert9400 : SearchTree := .node [(1, .node [])]
theorem tree9400 : Closed state9400 := by
  apply closeTree state9400 [] cert9400
  · simp
  · decide
def state9401 := stateFrom [7, 2, 0] 301989924 8388736
def cert9401 : SearchTree := .node [(8, .node [(3, .node [])]), (10, .node [(12, .node []), (15, .node [])]), (11, .node [(16, .node [])]), (13, .node []), (14, .hole 0), (15, .hole 1), (17, .hole 2), (18, .hole 3), (19, .hole 4), (20, .hole 5), (21, .hole 6), (22, .hole 7), (23, .hole 8), (24, .hole 9), (26, .hole 10), (27, .hole 11), (29, .hole 12)]
theorem tree9401 : Closed state9401 := by
  apply closeTree state9401 [state9166, state9192, state9223, state9235, state9248, state9261, state9276, state9296, state9317, state9328, state9344, state9376, state9400] cert9401
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree9166
    · exact tree9192
    · exact tree9223
    · exact tree9235
    · exact tree9248
    · exact tree9261
    · exact tree9276
    · exact tree9296
    · exact tree9317
    · exact tree9328
    · exact tree9344
    · exact tree9376
    · exact tree9400
  · decide
def state9468 := stateFrom [13, 8, 2, 0] 285739076 37888288
def cert9468 : SearchTree := .node [(10, .node [])]
theorem tree9468 : Closed state9468 := by
  apply closeTree state9468 [] cert9468
  · simp
  · decide
def state9481 := stateFrom [15, 8, 2, 0] 285352004 12616064
def cert9481 : SearchTree := .node [(21, .node [])]
theorem tree9481 : Closed state9481 := by
  apply closeTree state9481 [] cert9481
  · simp
  · decide
def state9506 := stateFrom [17, 8, 2, 0] 285245508 6431488
def cert9506 : SearchTree := .node [(10, .node []), (11, .node []), (14, .node []), (23, .node [])]
theorem tree9506 : Closed state9506 := by
  apply closeTree state9506 [] cert9506
  · simp
  · decide
def state9528 := stateFrom [18, 8, 2, 0] 285294660 5510400
def cert9528 : SearchTree := .node [(12, .node []), (22, .node [])]
theorem tree9528 : Closed state9528 := by
  apply closeTree state9528 [] cert9528
  · simp
  · decide
def state9560 := stateFrom [19, 8, 2, 0] 285352004 4720896
def cert9560 : SearchTree := .node [(21, .node [(23, .node []), (25, .node [])]), (23, .node [(25, .node [])]), (25, .node [])]
theorem tree9560 : Closed state9560 := by
  apply closeTree state9560 [] cert9560
  · simp
  · decide
def state9576 := stateFrom [21, 8, 2, 0] 285739076 6431488
def cert9576 : SearchTree := .node [(10, .node []), (23, .node []), (27, .node [])]
theorem tree9576 : Closed state9576 := by
  apply closeTree state9576 [] cert9576
  · simp
  · decide
def state9592 := stateFrom [22, 8, 2, 0] 286262340 4276480
def cert9592 : SearchTree := .node [(18, .node [])]
theorem tree9592 : Closed state9592 := by
  apply closeTree state9592 [] cert9592
  · simp
  · decide
def state9613 := stateFrom [23, 8, 2, 0] 287310404 12616064
def cert9613 : SearchTree := .node [(14, .node []), (17, .node []), (29, .node [])]
theorem tree9613 : Closed state9613 := by
  apply closeTree state9613 [] cert9613
  · simp
  · decide
def state9629 := stateFrom [25, 8, 2, 0] 293601476 37888288
def cert9629 : SearchTree := .node [(1, .node [])]
theorem tree9629 : Closed state9629 := by
  apply closeTree state9629 [] cert9629
  · simp
  · decide
def state9652 := stateFrom [26, 8, 2, 0] 285212740 71569680
def cert9652 : SearchTree := .node [(10, .node []), (11, .node []), (17, .node []), (23, .node [])]
theorem tree9652 : Closed state9652 := by
  apply closeTree state9652 [] cert9652
  · simp
  · decide
def state9676 := stateFrom [27, 8, 2, 0] 318767204 138938632
def cert9676 : SearchTree := .node [(3, .node [])]
theorem tree9676 : Closed state9676 := by
  apply closeTree state9676 [] cert9676
  · simp
  · decide
def state9691 := stateFrom [29, 8, 2, 0] 419430476 543163138
def cert9691 : SearchTree := .node [(14, .node []), (23, .node [])]
theorem tree9691 : Closed state9691 := by
  apply closeTree state9691 [] cert9691
  · simp
  · decide
def state9692 := stateFrom [8, 2, 0] 285212740 4194560
def cert9692 : SearchTree := .node [(9, .node [(3, .node [])]), (11, .node [(17, .node [])]), (12, .node [(14, .node []), (18, .node [])]), (13, .hole 0), (15, .hole 1), (17, .hole 2), (18, .hole 3), (19, .hole 4), (21, .hole 5), (22, .hole 6), (23, .hole 7), (25, .hole 8), (26, .hole 9), (27, .hole 10), (29, .hole 11)]
theorem tree9692 : Closed state9692 := by
  apply closeTree state9692 [state9468, state9481, state9506, state9528, state9560, state9576, state9592, state9613, state9629, state9652, state9676, state9691] cert9692
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree9468
    · exact tree9481
    · exact tree9506
    · exact tree9528
    · exact tree9560
    · exact tree9576
    · exact tree9592
    · exact tree9613
    · exact tree9629
    · exact tree9652
    · exact tree9676
    · exact tree9691
  · decide
end E34C.Sorted30
