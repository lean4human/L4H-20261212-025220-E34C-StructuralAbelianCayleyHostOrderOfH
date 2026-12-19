import Sorted34Compact16Bundle

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state10416 := stateFrom [19, 18, 7, 1, 0] 8862699586 143493248
def cert10416 : SearchTree := .node [(24, .node [(5, .node [(11, .node [])]), (22, .node []), (28, .node [(11, .node []), (16, .node [])])])]
theorem tree10416 : Closed state10416 := by
  apply closeTree state10416 [] cert10416
  · simp
  · decide
def state10425 := stateFrom [18, 7, 1, 0] 8858501186 142936192
def cert10425 : SearchTree := .node [(8, .node [(13, .node [])]), (12, .hole 0), (13, .node []), (19, .hole 1), (24, .node [])]
theorem tree10425 : Closed state10425 := by
  apply closeTree state10425 [state10381, state10416] cert10425
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree10381
    · exact tree10416
  · decide
def state10484 := stateFrom [24, 19, 7, 1, 0] 9395699810 164142208
def cert10484 : SearchTree := .node [(25, .node [])]
theorem tree10484 : Closed state10484 := by
  apply closeTree state10484 [] cert10484
  · simp
  · decide
def state10485 := stateFrom [25, 19, 7, 1, 0] 8858697794 189306496
def cert10485 : SearchTree := .node []
theorem tree10485 : Closed state10485 := by
  apply closeTree state10485 [] cert10485
  · simp
  · decide
def state10486 := stateFrom [30, 19, 7, 1, 0] 8867088450 1749586096
def cert10486 : SearchTree := .node []
theorem tree10486 : Closed state10486 := by
  apply closeTree state10486 [] cert10486
  · simp
  · decide
def state10488 := stateFrom [19, 7, 1, 0] 8858697794 138973312
def cert10488 : SearchTree := .node [(3, .node []), (8, .node [(25, .node [])]), (13, .node [(30, .node [(11, .node []), (28, .node [])])]), (20, .node []), (24, .hole 0), (25, .hole 1), (30, .hole 2)]
theorem tree10488 : Closed state10488 := by
  apply closeTree state10488 [state10484, state10485, state10486] cert10488
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree10484
    · exact tree10485
    · exact tree10486
  · decide
def state10528 := stateFrom [20, 7, 1, 0] 8858927170 137388160
def cert10528 : SearchTree := .node [(5, .node []), (8, .node []), (22, .node []), (26, .node [])]
theorem tree10528 : Closed state10528 := by
  apply closeTree state10528 [] cert10528
  · simp
  · decide
def state10580 := stateFrom [22, 7, 1, 0] 8860475458 138973312
def cert10580 : SearchTree := .node [(5, .node []), (8, .node []), (9, .node []), (16, .node []), (20, .node []), (23, .node []), (27, .node [])]
theorem tree10580 : Closed state10580 := by
  apply closeTree state10580 [] cert10580
  · simp
  · decide
def state10621 := stateFrom [23, 7, 1, 0] 8862568514 142936192
def cert10621 : SearchTree := .node [(8, .node []), (11, .node []), (15, .node []), (17, .node []), (20, .node []), (24, .node [])]
theorem tree10621 : Closed state10621 := by
  apply closeTree state10621 [] cert10621
  · simp
  · decide
def state10668 := stateFrom [11, 18, 13, 24, 7, 1, 0] 9403631714 5526467732
def cert10668 : SearchTree := .node [(10, .node [(22, .node [])]), (16, .node []), (22, .node [])]
theorem tree10668 : Closed state10668 := by
  apply closeTree state10668 [] cert10668
  · simp
  · decide
def state10685 := stateFrom [33, 18, 13, 24, 7, 1, 0] 9403631714 4555011972
def cert10685 : SearchTree := .node [(4, .node []), (22, .node []), (27, .node [])]
theorem tree10685 : Closed state10685 := by
  apply closeTree state10685 [] cert10685
  · simp
  · decide
def state10686 := stateFrom [18, 13, 24, 7, 1, 0] 9403631714 157758592
def cert10686 : SearchTree := .node [(5, .node [(4, .node []), (10, .node []), (16, .node [])]), (11, .hole 0), (28, .node [(22, .node []), (27, .node [])]), (33, .hole 1)]
theorem tree10686 : Closed state10686 := by
  apply closeTree state10686 [state10668, state10685] cert10686
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree10668
    · exact tree10685
  · decide
def state10690 := stateFrom [13, 24, 7, 1, 0] 8866760770 157430912
def cert10690 : SearchTree := .node [(18, .hole 0)]
theorem tree10690 : Closed state10690 := by
  apply closeTree state10690 [state10686] cert10690
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree10686
  · decide
def state10743 := stateFrom [28, 30, 18, 24, 7, 1, 0] 8870959170 6059140276
def cert10743 : SearchTree := .node [(5, .node []), (16, .node []), (27, .node [])]
theorem tree10743 : Closed state10743 := by
  apply closeTree state10743 [] cert10743
  · simp
  · decide
def state10755 := stateFrom [33, 30, 18, 24, 7, 1, 0] 8870959170 8305739708
def cert10755 : SearchTree := .node [(5, .node [(10, .node [])]), (10, .node []), (21, .node []), (32, .node [])]
theorem tree10755 : Closed state10755 := by
  apply closeTree state10755 [] cert10755
  · simp
  · decide
def state10756 := stateFrom [30, 18, 24, 7, 1, 0] 8870959170 1762067632
def cert10756 : SearchTree := .node [(11, .node [(5, .node [(10, .node [])]), (10, .node [])]), (22, .node [(10, .node []), (16, .node []), (21, .node [])]), (28, .hole 0), (33, .hole 1)]
theorem tree10756 : Closed state10756 := by
  apply closeTree state10756 [state10743, state10755] cert10756
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree10743
    · exact tree10755
  · decide
def state10758 := stateFrom [18, 24, 7, 1, 0] 8866760770 151454848
def cert10758 : SearchTree := .node [(19, .node [(5, .node []), (11, .node []), (22, .node []), (28, .node [])]), (30, .hole 0)]
theorem tree10758 : Closed state10758 := by
  apply closeTree state10758 [state10756] cert10758
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree10756
  · decide
def state10771 := stateFrom [24, 7, 1, 0] 8866760770 151127168
def cert10771 : SearchTree := .node [(8, .node [(13, .node []), (30, .node [])]), (13, .hole 0), (18, .hole 1), (19, .node []), (25, .node []), (30, .node [])]
theorem tree10771 : Closed state10771 := by
  apply closeTree state10771 [state10690, state10758] cert10771
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree10690
    · exact tree10758
  · decide
def state10801 := stateFrom [25, 7, 1, 0] 8875148354 168100480
def cert10801 : SearchTree := .node [(8, .node []), (15, .node []), (17, .node []), (19, .node []), (26, .node []), (31, .node [])]
theorem tree10801 : Closed state10801 := by
  apply closeTree state10801 [] cert10801
  · simp
  · decide
def state10841 := stateFrom [33, 17, 16, 26, 7, 1, 0] 8908703298 4497310084
def cert10841 : SearchTree := .node [(5, .node [])]
theorem tree10841 : Closed state10841 := by
  apply closeTree state10841 [] cert10841
  · simp
  · decide
def state10842 := stateFrom [17, 16, 26, 7, 1, 0] 8908703298 202342784
def cert10842 : SearchTree := .node [(9, .node [(3, .node [(19, .node [])]), (19, .node [])]), (24, .node [(14, .node []), (30, .node [])]), (33, .hole 0)]
theorem tree10842 : Closed state10842 := by
  apply closeTree state10842 [state10841] cert10842
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree10841
  · decide
def state10845 := stateFrom [16, 26, 7, 1, 0] 8908703298 202211712
def cert10845 : SearchTree := .node [(17, .hole 0)]
theorem tree10845 : Closed state10845 := by
  apply closeTree state10845 [state10842] cert10845
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree10842
  · decide
def state10861 := stateFrom [26, 7, 1, 0] 8891925058 201884032
def cert10861 : SearchTree := .node [(8, .node []), (16, .hole 0), (17, .node []), (20, .node []), (27, .node []), (32, .node [])]
theorem tree10861 : Closed state10861 := by
  apply closeTree state10861 [state10845] cert10861
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree10845
  · decide
def state10892 := stateFrom [27, 7, 1, 0] 8925479234 135282816
def cert10892 : SearchTree := .node [(15, .node []), (17, .node []), (19, .node [])]
theorem tree10892 : Closed state10892 := by
  apply closeTree state10892 [] cert10892
  · simp
  · decide
def state10961 := stateFrom [13, 29, 7, 1, 0] 8858697794 677392544
def cert10961 : SearchTree := .node [(23, .node [(18, .node [])]), (30, .node [])]
theorem tree10961 : Closed state10961 := by
  apply closeTree state10961 [] cert10961
  · simp
  · decide
end E34C.Sorted34

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state10979 := stateFrom [23, 29, 7, 1, 0] 8858697794 683677856
def cert10979 : SearchTree := .node []
theorem tree10979 : Closed state10979 := by
  apply closeTree state10979 [] cert10979
  · simp
  · decide
def state10982 := stateFrom [25, 29, 7, 1, 0] 9932439634 725620384
def cert10982 : SearchTree := .node []
theorem tree10982 : Closed state10982 := by
  apply closeTree state10982 [] cert10982
  · simp
  · decide
def state10985 := stateFrom [27, 29, 7, 1, 0] 13154402374 742396320
def cert10985 : SearchTree := .node []
theorem tree10985 : Closed state10985 := by
  apply closeTree state10985 [] cert10985
  · simp
  · decide
def state10987 := stateFrom [30, 29, 7, 1, 0] 8866760770 1749029040
def cert10987 : SearchTree := .node []
theorem tree10987 : Closed state10987 := by
  apply closeTree state10987 [] cert10987
  · simp
  · decide
def state10988 := stateFrom [31, 29, 7, 1, 0] 13170115654 3896512696
def cert10988 : SearchTree := .node []
theorem tree10988 : Closed state10988 := by
  apply closeTree state10988 [] cert10988
  · simp
  · decide
def state10989 := stateFrom [29, 7, 1, 0] 8858370114 675287200
def cert10989 : SearchTree := .node [(3, .node []), (5, .node []), (8, .node []), (9, .node []), (11, .node []), (13, .hole 0), (16, .node []), (18, .node []), (20, .node []), (23, .hole 1), (25, .hole 2), (27, .hole 3), (30, .hole 4), (31, .hole 5)]
theorem tree10989 : Closed state10989 := by
  apply closeTree state10989 [state10961, state10979, state10982, state10985, state10987, state10988] cert10989
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree10961
    · exact tree10979
    · exact tree10982
    · exact tree10985
    · exact tree10987
    · exact tree10988
  · decide
def state11032 := stateFrom [12, 30, 7, 1, 0] 9395568738 1220548752
def cert11032 : SearchTree := .node [(13, .node [(5, .node [(22, .node [])]), (16, .node [(15, .node [])]), (33, .node [(32, .node [])])])]
theorem tree11032 : Closed state11032 := by
  apply closeTree state11032 [] cert11032
  · simp
  · decide
def state11056 := stateFrom [30, 7, 1, 0] 9395241058 1216350352
def cert11056 : SearchTree := .node [(8, .node []), (12, .hole 0), (13, .node []), (24, .node [(25, .node [])]), (25, .node []), (31, .node [])]
theorem tree11056 : Closed state11056 := by
  apply closeTree state11056 [state11032] cert11056
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree11032
  · decide
def state11092 := stateFrom [31, 7, 1, 0] 9932111954 2298479752
def cert11092 : SearchTree := .node [(3, .node []), (11, .node []), (27, .node []), (32, .node [])]
theorem tree11092 : Closed state11092 := by
  apply closeTree state11092 [] cert11092
  · simp
  · decide
def state11126 := stateFrom [32, 7, 1, 0] 11005853770 4462740100
def cert11126 : SearchTree := .node [(8, .node []), (10, .node []), (13, .node []), (20, .node []), (26, .node [])]
theorem tree11126 : Closed state11126 := by
  apply closeTree state11126 [] cert11126
  · simp
  · decide
def state11127 := stateFrom [7, 1, 0] 8858370114 134217856
def cert11127 : SearchTree := .node [(9, .node [(3, .node []), (10, .node []), (13, .node []), (15, .node []), (17, .node []), (25, .node [])]), (10, .hole 0), (11, .hole 1), (12, .hole 2), (14, .hole 3), (15, .hole 4), (16, .hole 5), (17, .hole 6), (18, .hole 7), (19, .hole 8), (20, .hole 9), (22, .hole 10), (23, .hole 11), (24, .hole 12), (25, .hole 13), (26, .hole 14), (27, .hole 15), (29, .hole 16), (30, .hole 17), (31, .hole 18), (32, .hole 19)]
theorem tree11127 : Closed state11127 := by
  apply closeTree state11127 [state10016, state10098, state10149, state10211, state10243, state10283, state10314, state10425, state10488, state10528, state10580, state10621, state10771, state10801, state10861, state10892, state10989, state11056, state11092, state11126] cert11127
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree10016
    · exact tree10098
    · exact tree10149
    · exact tree10211
    · exact tree10243
    · exact tree10283
    · exact tree10314
    · exact tree10425
    · exact tree10488
    · exact tree10528
    · exact tree10580
    · exact tree10621
    · exact tree10771
    · exact tree10801
    · exact tree10861
    · exact tree10892
    · exact tree10989
    · exact tree11056
    · exact tree11092
    · exact tree11126
  · decide
def state11187 := stateFrom [11, 8, 1, 0] 8740930690 2222983432
def cert11187 : SearchTree := .node [(9, .node []), (12, .node []), (15, .node []), (18, .node []), (32, .node [])]
theorem tree11187 : Closed state11187 := by
  apply closeTree state11187 [] cert11187
  · simp
  · decide
def state11239 := stateFrom [12, 8, 1, 0] 8732543106 1145049360
def cert11239 : SearchTree := .node [(5, .node []), (9, .node []), (10, .node []), (13, .node []), (15, .node []), (19, .node []), (31, .node [])]
theorem tree11239 : Closed state11239 := by
  apply closeTree state11239 [] cert11239
  · simp
  · decide
def state11284 := stateFrom [14, 13, 8, 1, 0] 8996786370 607150368
def cert11284 : SearchTree := .node [(20, .node [(22, .node [(10, .node []), (16, .node [])]), (33, .node [(5, .node []), (11, .node [])])])]
theorem tree11284 : Closed state11284 := by
  apply closeTree state11284 [] cert11284
  · simp
  · decide
def state11303 := stateFrom [13, 8, 1, 0] 8728350850 606085408
def cert11303 : SearchTree := .node [(6, .node []), (9, .node []), (14, .hole 0), (15, .node []), (19, .node []), (20, .node []), (25, .node []), (30, .node [])]
theorem tree11303 : Closed state11303 := by
  apply closeTree state11303 [state11284] cert11303
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree11284
  · decide
def state11342 := stateFrom [14, 8, 1, 0] 8726257794 336609600
def cert11342 : SearchTree := .node [(9, .node []), (11, .node []), (15, .node []), (29, .node [])]
theorem tree11342 : Closed state11342 := by
  apply closeTree state11342 [] cert11342
  · simp
  · decide
def state11404 := stateFrom [22, 16, 8, 1, 0] 8994209986 73740544
def cert11404 : SearchTree := .node [(23, .node [])]
theorem tree11404 : Closed state11404 := by
  apply closeTree state11404 [] cert11404
  · simp
  · decide
def state11405 := stateFrom [23, 16, 8, 1, 0] 8724709506 80025856
def cert11405 : SearchTree := .node []
theorem tree11405 : Closed state11405 := by
  apply closeTree state11405 [] cert11405
  · simp
  · decide
def state11408 := stateFrom [29, 16, 8, 1, 0] 8726814850 872743264
def cert11408 : SearchTree := .node []
theorem tree11408 : Closed state11408 := by
  apply closeTree state11408 [] cert11408
  · simp
  · decide
def state11410 := stateFrom [31, 16, 8, 1, 0] 8733100162 3288662296
def cert11410 : SearchTree := .node []
theorem tree11410 : Closed state11410 := by
  apply closeTree state11410 [] cert11410
  · simp
  · decide
def state11411 := stateFrom [16, 8, 1, 0] 8724709506 67436800
def cert11411 : SearchTree := .node [(5, .node []), (9, .node [(23, .node [(14, .node [(13, .node [])])]), (29, .node [])]), (12, .node []), (17, .node []), (22, .hole 0), (23, .hole 1), (29, .hole 2), (31, .hole 3)]
theorem tree11411 : Closed state11411 := by
  apply closeTree state11411 [state11404, state11405, state11408, state11410] cert11411
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree11404
    · exact tree11405
    · exact tree11408
    · exact tree11410
  · decide
def state11441 := stateFrom [17, 8, 1, 0] 8724480130 100795136
def cert11441 : SearchTree := .node [(10, .node []), (15, .node []), (24, .node [])]
theorem tree11441 : Closed state11441 := by
  apply closeTree state11441 [] cert11441
  · simp
  · decide
def state11479 := stateFrom [18, 8, 1, 0] 8724283522 84215040
def cert11479 : SearchTree := .node [(11, .node []), (13, .node []), (15, .node []), (19, .node []), (25, .node []), (30, .node [])]
theorem tree11479 : Closed state11479 := by
  apply closeTree state11479 [] cert11479
  · simp
  · decide
def state11517 := stateFrom [19, 8, 1, 0] 8724480130 76056832
def cert11517 : SearchTree := .node [(9, .node [(26, .node [])]), (12, .node []), (25, .node []), (26, .node [])]
theorem tree11517 : Closed state11517 := by
  apply closeTree state11517 [] cert11517
  · simp
  · decide
def state11552 := stateFrom [20, 8, 1, 0] 8724709506 72372480
def cert11552 : SearchTree := .node [(5, .node []), (9, .node []), (13, .node []), (14, .node []), (31, .node [])]
theorem tree11552 : Closed state11552 := by
  apply closeTree state11552 [] cert11552
  · simp
  · decide
def state11590 := stateFrom [21, 8, 1, 0] 8725217410 69214464
def cert11590 : SearchTree := .node [(9, .node []), (18, .node []), (22, .node []), (23, .node []), (32, .node [])]
theorem tree11590 : Closed state11590 := by
  apply closeTree state11590 [] cert11590
  · simp
  · decide
end E34C.Sorted34
