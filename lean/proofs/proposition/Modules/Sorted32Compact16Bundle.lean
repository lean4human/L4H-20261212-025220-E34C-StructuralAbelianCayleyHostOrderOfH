import Sorted32Compact14Bundle

namespace E34C.Sorted32
set_option maxRecDepth 10000
def state10180 := stateFrom [7, 18, 10, 26, 17, 1, 0] 2197881218 619638344
def cert10180 : SearchTree := .node [(6, .node [(15, .node []), (23, .node [(30, .node [])])]), (14, .node [(23, .node [(22, .node [])])]), (15, .node []), (23, .hole 0)]
theorem tree10180 : Closed state10180 := by
  apply closeTree state10180 [state10179] cert10180
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree10179
  · decide
def state10199 := stateFrom [30, 31, 18, 10, 26, 17, 1, 0] 2197881218 2097086076
def cert10199 : SearchTree := .node []
theorem tree10199 : Closed state10199 := by
  apply closeTree state10199 [] cert10199
  · simp
  · decide
def state10200 := stateFrom [31, 18, 10, 26, 17, 1, 0] 2197881218 1290727012
def cert10200 : SearchTree := .node [(6, .node [(15, .node [(14, .node [])]), (23, .node [])]), (15, .node [(30, .node [(22, .node [])])]), (23, .node []), (30, .hole 0)]
theorem tree10200 : Closed state10200 := by
  apply closeTree state10200 [state10199] cert10200
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree10199
  · decide
def state10201 := stateFrom [18, 10, 26, 17, 1, 0] 2197881218 80135744
def cert10201 : SearchTree := .node [(7, .hole 0), (31, .hole 1)]
theorem tree10201 : Closed state10201 := by
  apply closeTree state10201 [state10180, state10200] cert10201
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree10180
    · exact tree10200
  · decide
def state10206 := stateFrom [10, 26, 17, 1, 0] 2181103746 79857216
def cert10206 : SearchTree := .node [(18, .hole 0)]
theorem tree10206 : Closed state10206 := by
  apply closeTree state10206 [state10201] cert10206
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree10201
  · decide
def state10234 := stateFrom [26, 17, 1, 0] 2181103746 75661888
def cert10234 : SearchTree := .node [(10, .hole 0), (18, .node [(19, .node [])]), (19, .node []), (24, .node []), (27, .node [])]
theorem tree10234 : Closed state10234 := by
  apply closeTree state10234 [state10206] cert10234
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree10206
  · decide
def state10265 := stateFrom [27, 17, 1, 0] 2214658114 138576928
def cert10265 : SearchTree := .node [(11, .node []), (18, .node []), (21, .node []), (23, .node []), (28, .node [])]
theorem tree10265 : Closed state10265 := by
  apply closeTree state10265 [] cert10265
  · simp
  · decide
def state10315 := stateFrom [31, 23, 22, 28, 17, 1, 0] 2348875874 1910951708
def cert10315 : SearchTree := .node [(25, .node []), (30, .node [])]
theorem tree10315 : Closed state10315 := by
  apply closeTree state10315 [] cert10315
  · simp
  · decide
def state10316 := stateFrom [23, 22, 28, 17, 1, 0] 2348875874 283282960
def cert10316 : SearchTree := .node [(5, .node [(4, .node []), (10, .node [])]), (26, .node [(10, .node []), (20, .node []), (25, .node [])]), (31, .hole 0)]
theorem tree10316 : Closed state10316 := by
  apply closeTree state10316 [state10315] cert10316
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree10315
  · decide
def state10318 := stateFrom [22, 28, 17, 1, 0] 2348875874 274893840
def cert10318 : SearchTree := .node [(23, .hole 0)]
theorem tree10318 : Closed state10318 := by
  apply closeTree state10318 [state10316] cert10318
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree10316
  · decide
def state10323 := stateFrom [28, 17, 1, 0] 2281766946 270698512
def cert10323 : SearchTree := .node [(12, .node [(18, .node [(5, .node [(21, .node [])])])]), (18, .node []), (22, .hole 0), (23, .node []), (29, .node [])]
theorem tree10323 : Closed state10323 := by
  apply closeTree state10323 [state10318] cert10323
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree10318
  · decide
def state10368 := stateFrom [21, 29, 17, 1, 0] 2432762130 540186632
def cert10368 : SearchTree := .node []
theorem tree10368 : Closed state10368 := by
  apply closeTree state10368 [] cert10368
  · simp
  · decide
def state10373 := stateFrom [30, 29, 17, 1, 0] 2416517138 1611829260
def cert10373 : SearchTree := .node []
theorem tree10373 : Closed state10373 := by
  apply closeTree state10373 [] cert10373
  · simp
  · decide
def state10374 := stateFrom [29, 17, 1, 0] 2415984658 538087432
def cert10374 : SearchTree := .node [(13, .node [(21, .node [(4, .node [(3, .node [])]), (8, .node []), (24, .node [(23, .node [])])])]), (18, .node []), (21, .hole 0), (30, .hole 1)]
theorem tree10374 : Closed state10374 := by
  apply closeTree state10374 [state10368, state10373] cert10374
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree10368
    · exact tree10373
  · decide
def state10404 := stateFrom [30, 17, 1, 0] 2684420106 1074438148
def cert10404 : SearchTree := .node [(14, .node []), (18, .node []), (20, .node []), (27, .node [])]
theorem tree10404 : Closed state10404 := by
  apply closeTree state10404 [] cert10404
  · simp
  · decide
def state10405 := stateFrom [17, 1, 0] 2147549186 163840
def cert10405 : SearchTree := .node [(19, .node [(3, .node []), (5, .node []), (20, .node [])]), (20, .hole 0), (21, .hole 1), (22, .hole 2), (23, .hole 3), (24, .hole 4), (26, .hole 5), (27, .hole 6), (28, .hole 7), (29, .hole 8), (30, .hole 9)]
theorem tree10405 : Closed state10405 := by
  apply closeTree state10405 [state9969, state10033, state10071, state10114, state10157, state10234, state10265, state10323, state10374, state10404] cert10405
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree9969
    · exact tree10033
    · exact tree10071
    · exact tree10114
    · exact tree10157
    · exact tree10234
    · exact tree10265
    · exact tree10323
    · exact tree10374
    · exact tree10404
  · decide
def state10455 := stateFrom [21, 18, 1, 0] 2148700162 539248648
def cert10455 : SearchTree := .node [(5, .node []), (6, .node []), (19, .node [])]
theorem tree10455 : Closed state10455 := by
  apply closeTree state10455 [] cert10455
  · simp
  · decide
def state10487 := stateFrom [22, 18, 1, 0] 2149746690 272909328
def cert10487 : SearchTree := .node [(3, .node []), (7, .node [(23, .node [])]), (19, .node []), (20, .node []), (23, .node [])]
theorem tree10487 : Closed state10487 := by
  apply closeTree state10487 [] cert10487
  · simp
  · decide
def state10525 := stateFrom [24, 18, 1, 0] 2156036610 84164928
def cert10525 : SearchTree := .node [(8, .node []), (27, .node [])]
theorem tree10525 : Closed state10525 := by
  apply closeTree state10525 [] cert10525
  · simp
  · decide
def state10559 := stateFrom [15, 26, 10, 25, 18, 1, 0] 2164490498 786714344
def cert10559 : SearchTree := .node [(7, .node [(14, .node []), (30, .node [])]), (14, .node [(23, .node [])]), (23, .node [(30, .node [])]), (30, .node [])]
theorem tree10559 : Closed state10559 := by
  apply closeTree state10559 [] cert10559
  · simp
  · decide
def state10579 := stateFrom [31, 26, 10, 25, 18, 1, 0] 2164490498 1324117732
def cert10579 : SearchTree := .node [(7, .node [(14, .node []), (30, .node [])]), (14, .node [(23, .node [])]), (23, .node [(30, .node [])]), (30, .node [])]
theorem tree10579 : Closed state10579 := by
  apply closeTree state10579 [] cert10579
  · simp
  · decide
def state10580 := stateFrom [26, 10, 25, 18, 1, 0] 2164490498 113526464
def cert10580 : SearchTree := .node [(15, .hole 0), (31, .hole 1)]
theorem tree10580 : Closed state10580 := by
  apply closeTree state10580 [state10559, state10579] cert10580
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree10559
    · exact tree10579
  · decide
def state10582 := stateFrom [10, 25, 18, 1, 0] 2164424962 46417536
def cert10582 : SearchTree := .node [(26, .hole 0)]
theorem tree10582 : Closed state10582 := by
  apply closeTree state10582 [state10580] cert10582
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree10580
  · decide
def state10604 := stateFrom [25, 18, 1, 0] 2164424962 33833088
def cert10604 : SearchTree := .node [(3, .node []), (10, .hole 0), (19, .node []), (26, .node []), (27, .node [])]
theorem tree10604 : Closed state10604 := by
  apply closeTree state10604 [state10582] cert10604
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree10582
  · decide
def state10643 := stateFrom [26, 18, 1, 0] 2181202050 84164928
def cert10643 : SearchTree := .node [(3, .node [(19, .node [])]), (11, .node [(27, .node [])]), (19, .node []), (27, .node [])]
theorem tree10643 : Closed state10643 := by
  apply closeTree state10643 [] cert10643
  · simp
  · decide
def state10664 := stateFrom [27, 18, 1, 0] 2214756418 142885408
def cert10664 : SearchTree := .node [(10, .node []), (12, .node []), (21, .node [])]
theorem tree10664 : Closed state10664 := by
  apply closeTree state10664 [] cert10664
  · simp
  · decide
end E34C.Sorted32

namespace E34C.Sorted32
set_option maxRecDepth 10000
def state10696 := stateFrom [28, 18, 1, 0] 2281865250 272909328
def cert10696 : SearchTree := .node [(7, .node [(23, .node [])]), (12, .node []), (13, .node []), (19, .node []), (23, .node [])]
theorem tree10696 : Closed state10696 := by
  apply closeTree state10696 [] cert10696
  · simp
  · decide
def state10715 := stateFrom [29, 18, 1, 0] 2416082962 539248648
def cert10715 : SearchTree := .node [(14, .node [])]
theorem tree10715 : Closed state10715 := by
  apply closeTree state10715 [] cert10715
  · simp
  · decide
def state10736 := stateFrom [30, 18, 1, 0] 2684518410 1075073028
def cert10736 : SearchTree := .node [(14, .node []), (19, .node []), (24, .node [])]
theorem tree10736 : Closed state10736 := by
  apply closeTree state10736 [] cert10736
  · simp
  · decide
def state10737 := stateFrom [18, 1, 0] 2147647490 278528
def cert10737 : SearchTree := .node [(20, .node [(3, .node []), (5, .node [(21, .node [])]), (21, .node [])]), (21, .hole 0), (22, .hole 1), (23, .node [(7, .node []), (8, .node [])]), (24, .hole 2), (25, .hole 3), (26, .hole 4), (27, .hole 5), (28, .hole 6), (29, .hole 7), (30, .hole 8)]
theorem tree10737 : Closed state10737 := by
  apply closeTree state10737 [state10455, state10487, state10525, state10604, state10643, state10664, state10696, state10715, state10736] cert10737
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree10455
    · exact tree10487
    · exact tree10525
    · exact tree10604
    · exact tree10643
    · exact tree10664
    · exact tree10696
    · exact tree10715
    · exact tree10736
  · decide
def state10813 := stateFrom [22, 19, 1, 0] 2149861378 541598728
def cert10813 : SearchTree := .node [(4, .node []), (5, .node []), (8, .node []), (20, .node []), (23, .node [])]
theorem tree10813 : Closed state10813 := by
  apply closeTree state10813 [] cert10813
  · simp
  · decide
def state10849 := stateFrom [23, 19, 1, 0] 2151957506 277357072
def cert10849 : SearchTree := .node [(5, .node []), (9, .node []), (21, .node []), (24, .node [])]
theorem tree10849 : Closed state10849 := by
  apply closeTree state10849 [] cert10849
  · simp
  · decide
def state10864 := stateFrom [24, 19, 1, 0] 2156151298 151527712
def cert10864 : SearchTree := .node [(20, .node []), (25, .node [])]
theorem tree10864 : Closed state10864 := by
  apply closeTree state10864 [] cert10864
  · simp
  · decide
def state10901 := stateFrom [25, 19, 1, 0] 2164539650 101195968
def cert10901 : SearchTree := .node [(7, .node []), (11, .node []), (17, .node []), (20, .node [])]
theorem tree10901 : Closed state10901 := by
  apply closeTree state10901 [] cert10901
  · simp
  · decide
def state10932 := stateFrom [27, 19, 1, 0] 2214871106 151527712
def cert10932 : SearchTree := .node [(13, .node [(20, .node [])]), (20, .node [])]
theorem tree10932 : Closed state10932 := by
  apply closeTree state10932 [] cert10932
  · simp
  · decide
def state10949 := stateFrom [28, 19, 1, 0] 2281979938 277357072
def cert10949 : SearchTree := .node [(20, .node []), (29, .node [])]
theorem tree10949 : Closed state10949 := by
  apply closeTree state10949 [] cert10949
  · simp
  · decide
def state10973 := stateFrom [29, 19, 1, 0] 2416197650 541598728
def cert10973 : SearchTree := .node [(8, .node []), (20, .node []), (24, .node []), (30, .node [])]
theorem tree10973 : Closed state10973 := by
  apply closeTree state10973 [] cert10973
  · simp
  · decide
def state10994 := stateFrom [30, 19, 1, 0] 2684633098 1076373508
def cert10994 : SearchTree := .node [(5, .node []), (16, .node [])]
theorem tree10994 : Closed state10994 := by
  apply closeTree state10994 [] cert10994
  · simp
  · decide
def state10995 := stateFrom [19, 1, 0] 2147762178 532480
def cert10995 : SearchTree := .node [(21, .node [(3, .node [(4, .node [])]), (4, .node [(5, .node [])]), (5, .node []), (7, .node []), (9, .node [])]), (22, .hole 0), (23, .hole 1), (24, .hole 2), (25, .hole 3), (27, .hole 4), (28, .hole 5), (29, .hole 6), (30, .hole 7)]
theorem tree10995 : Closed state10995 := by
  apply closeTree state10995 [state10813, state10849, state10864, state10901, state10932, state10949, state10973, state10994] cert10995
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree10813
    · exact tree10849
    · exact tree10864
    · exact tree10901
    · exact tree10932
    · exact tree10949
    · exact tree10973
    · exact tree10994
  · decide
def state11048 := stateFrom [23, 20, 1, 0] 2152211458 546312712
def cert11048 : SearchTree := .node [(4, .node []), (7, .node []), (21, .node []), (24, .node [])]
theorem tree11048 : Closed state11048 := by
  apply closeTree state11048 [] cert11048
  · simp
  · decide
def state11079 := stateFrom [24, 20, 1, 0] 2156405250 286265616
def cert11079 : SearchTree := .node [(6, .node []), (11, .node []), (15, .node []), (29, .node [])]
theorem tree11079 : Closed state11079 := by
  apply closeTree state11079 [] cert11079
  · simp
  · decide
def state11124 := stateFrom [21, 25, 20, 1, 0] 2433229074 170924192
def cert11124 : SearchTree := .node []
theorem tree11124 : Closed state11124 := by
  apply closeTree state11124 [] cert11124
  · simp
  · decide
def state11128 := stateFrom [25, 20, 1, 0] 2164793602 168824992
def cert11128 : SearchTree := .node [(6, .node [(7, .node [(13, .node [(27, .node [])]), (18, .node [(10, .node [])])])]), (7, .node []), (12, .node []), (21, .hole 0)]
theorem tree11128 : Closed state11128 := by
  apply closeTree state11128 [state11124] cert11128
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree11124
  · decide
def state11172 := stateFrom [27, 20, 1, 0] 2215125058 168824992
def cert11172 : SearchTree := .node [(21, .node []), (28, .node [])]
theorem tree11172 : Closed state11172 := by
  apply closeTree state11172 [] cert11172
  · simp
  · decide
def state11192 := stateFrom [28, 20, 1, 0] 2282233890 286265616
def cert11192 : SearchTree := .node [(15, .node []), (21, .node []), (29, .node [])]
theorem tree11192 : Closed state11192 := by
  apply closeTree state11192 [] cert11192
  · simp
  · decide
def state11213 := stateFrom [29, 20, 1, 0] 2416451602 546312712
def cert11213 : SearchTree := .node [(16, .node []), (21, .node []), (24, .node []), (25, .node [])]
theorem tree11213 : Closed state11213 := by
  apply closeTree state11213 [] cert11213
  · simp
  · decide
def state11235 := stateFrom [30, 20, 1, 0] 2684887050 1078989828
def cert11235 : SearchTree := .node [(11, .node []), (17, .node []), (27, .node [])]
theorem tree11235 : Closed state11235 := by
  apply closeTree state11235 [] cert11235
  · simp
  · decide
def state11236 := stateFrom [20, 1, 0] 2148016130 1052672
def cert11236 : SearchTree := .node [(22, .node [(3, .node []), (9, .node []), (23, .node [])]), (23, .hole 0), (24, .hole 1), (25, .hole 2), (26, .node [(21, .node []), (23, .node []), (27, .node [])]), (27, .hole 3), (28, .hole 4), (29, .hole 5), (30, .hole 6)]
theorem tree11236 : Closed state11236 := by
  apply closeTree state11236 [state11048, state11079, state11128, state11172, state11192, state11213, state11235] cert11236
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree11048
    · exact tree11079
    · exact tree11128
    · exact tree11172
    · exact tree11192
    · exact tree11213
    · exact tree11235
  · decide
def state11296 := stateFrom [25, 21, 1, 0] 2165313794 304089232
def cert11296 : SearchTree := .node [(5, .node []), (23, .node []), (26, .node [])]
theorem tree11296 : Closed state11296 := by
  apply closeTree state11296 [] cert11296
  · simp
  · decide
def state11315 := stateFrom [26, 21, 1, 0] 2182090882 203425888
def cert11315 : SearchTree := .node [(14, .node [])]
theorem tree11315 : Closed state11315 := by
  apply closeTree state11315 [] cert11315
  · simp
  · decide
def state11342 := stateFrom [28, 21, 1, 0] 2282754082 304089232
def cert11342 : SearchTree := .node [(8, .node []), (9, .node []), (16, .node []), (22, .node []), (29, .node [])]
theorem tree11342 : Closed state11342 := by
  apply closeTree state11342 [] cert11342
  · simp
  · decide
def state11387 := stateFrom [25, 29, 21, 1, 0] 2416971794 589302152
def cert11387 : SearchTree := .node []
theorem tree11387 : Closed state11387 := by
  apply closeTree state11387 [] cert11387
  · simp
  · decide
def state11388 := stateFrom [30, 29, 21, 1, 0] 2425360914 1629489420
def cert11388 : SearchTree := .node []
theorem tree11388 : Closed state11388 := by
  apply closeTree state11388 [] cert11388
  · simp
  · decide
end E34C.Sorted32
