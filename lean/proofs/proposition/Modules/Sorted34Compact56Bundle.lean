import Sorted34Compact54Bundle

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state33127 := stateFrom [20, 8, 2, 0] 4563730500 72372480
def cert33127 : SearchTree := .node [(14, .node []), (24, .node [(26, .node [])]), (26, .node [])]
theorem tree33127 : Closed state33127 := by
  apply closeTree state33127 [] cert33127
  · simp
  · decide
def state33212 := stateFrom [27, 23, 21, 8, 2, 0] 5637701716 245377920
def cert33212 : SearchTree := .node [(28, .node [(11, .node []), (13, .node [(26, .node [])]), (24, .node []), (26, .node [])])]
theorem tree33212 : Closed state33212 := by
  apply closeTree state33212 [] cert33212
  · simp
  · decide
def state33214 := stateFrom [23, 21, 8, 2, 0] 4563959876 77605120
def cert33214 : SearchTree := .node [(25, .node [(28, .node [(9, .node []), (11, .node []), (13, .node [(26, .node [])]), (26, .node [])])]), (27, .hole 0)]
theorem tree33214 : Closed state33214 := by
  apply closeTree state33214 [state33212] cert33214
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree33212
  · decide
def state33239 := stateFrom [25, 21, 8, 2, 0] 5637832788 111160064
def cert33239 : SearchTree := .node [(27, .node [(28, .node [(11, .node []), (13, .node [(26, .node [])]), (26, .node [])])])]
theorem tree33239 : Closed state33239 := by
  apply closeTree state33239 [] cert33239
  · simp
  · decide
def state33245 := stateFrom [21, 8, 2, 0] 4563959876 69214464
def cert33245 : SearchTree := .node [(1, .node []), (10, .node [(27, .node [])]), (12, .node []), (14, .node []), (23, .hole 0), (25, .hole 1), (27, .node [])]
theorem tree33245 : Closed state33245 := by
  apply closeTree state33245 [state33214, state33239] cert33245
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree33214
    · exact tree33239
  · decide
def state33287 := stateFrom [23, 8, 2, 0] 4565508164 76056832
def cert33287 : SearchTree := .node [(10, .node []), (14, .node []), (17, .node []), (25, .node [(29, .node [(13, .node [])])]), (29, .node [])]
theorem tree33287 : Closed state33287 := by
  apply closeTree state33287 [] cert33287
  · simp
  · decide
def state33315 := stateFrom [24, 8, 2, 0] 4567601220 84215040
def cert33315 : SearchTree := .node [(10, .node []), (20, .node [])]
theorem tree33315 : Closed state33315 := by
  apply closeTree state33315 [] cert33315
  · simp
  · decide
def state33372 := stateFrom [27, 25, 8, 2, 0] 4572350532 235012992
def cert33372 : SearchTree := .node [(29, .node [])]
theorem tree33372 : Closed state33372 := by
  apply closeTree state33372 [] cert33372
  · simp
  · decide
def state33375 := stateFrom [31, 25, 8, 2, 0] 4571793476 2785149736
def cert33375 : SearchTree := .node []
theorem tree33375 : Closed state33375 := by
  apply closeTree state33375 [] cert33375
  · simp
  · decide
def state33376 := stateFrom [25, 8, 2, 0] 4571793476 100795136
def cert33376 : SearchTree := .node [(10, .node [(12, .node []), (29, .node [])]), (12, .node [(27, .node [])]), (14, .node []), (19, .node []), (27, .hole 0), (29, .node []), (31, .hole 1)]
theorem tree33376 : Closed state33376 := by
  apply closeTree state33376 [state33372, state33375] cert33376
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree33372
    · exact tree33375
  · decide
def state33416 := stateFrom [27, 8, 2, 0] 4596957764 201884032
def cert33416 : SearchTree := .node [(10, .node []), (29, .node []), (33, .node [])]
theorem tree33416 : Closed state33416 := by
  apply closeTree state33416 [] cert33416
  · simp
  · decide
def state33475 := stateFrom [29, 8, 2, 0] 4697620676 606085408
def cert33475 : SearchTree := .node [(1, .node [(15, .node [(20, .node [])])]), (10, .node []), (14, .node []), (15, .node []), (23, .node []), (25, .node [])]
theorem tree33475 : Closed state33475 := by
  apply closeTree state33475 [] cert33475
  · simp
  · decide
def state33542 := stateFrom [10, 30, 8, 2, 0] 4564467780 1161827600
def cert33542 : SearchTree := .node [(24, .node [])]
theorem tree33542 : Closed state33542 := by
  apply closeTree state33542 [] cert33542
  · simp
  · decide
def state33549 := stateFrom [11, 30, 8, 2, 0] 6711443532 1186994960
def cert33549 : SearchTree := .node []
theorem tree33549 : Closed state33549 := by
  apply closeTree state33549 [] cert33549
  · simp
  · decide
def state33553 := stateFrom [13, 30, 8, 2, 0] 5100404836 1155545360
def cert33553 : SearchTree := .node []
theorem tree33553 : Closed state33553 := by
  apply closeTree state33553 [] cert33553
  · simp
  · decide
def state33560 := stateFrom [14, 30, 8, 2, 0] 4563730500 1146114320
def cert33560 : SearchTree := .node []
theorem tree33560 : Closed state33560 := by
  apply closeTree state33560 [] cert33560
  · simp
  · decide
def state33564 := stateFrom [17, 30, 8, 2, 0] 4599063108 1145737488
def cert33564 : SearchTree := .node []
theorem tree33564 : Closed state33564 := by
  apply closeTree state33564 [] cert33564
  · simp
  · decide
def state33567 := stateFrom [19, 30, 8, 2, 0] 4571793476 1145737488
def cert33567 : SearchTree := .node []
theorem tree33567 : Closed state33567 := by
  apply closeTree state33567 [] cert33567
  · simp
  · decide
def state33570 := stateFrom [23, 30, 8, 2, 0] 4698177732 1155545360
def cert33570 : SearchTree := .node []
theorem tree33570 : Closed state33570 := by
  apply closeTree state33570 [] cert33570
  · simp
  · decide
def state33574 := stateFrom [24, 30, 8, 2, 0] 4563730500 1161827600
def cert33574 : SearchTree := .node []
theorem tree33574 : Closed state33574 := by
  apply closeTree state33574 [] cert33574
  · simp
  · decide
def state33576 := stateFrom [25, 30, 8, 2, 0] 5100404836 1186994960
def cert33576 : SearchTree := .node []
theorem tree33576 : Closed state33576 := by
  apply closeTree state33576 [] cert33576
  · simp
  · decide
def state33578 := stateFrom [27, 30, 8, 2, 0] 6711443532 1312822160
def cert33578 : SearchTree := .node []
theorem tree33578 : Closed state33578 := by
  apply closeTree state33578 [] cert33578
  · simp
  · decide
def state33580 := stateFrom [29, 30, 8, 2, 0] 13155442758 1816138160
def cert33580 : SearchTree := .node []
theorem tree33580 : Closed state33580 := by
  apply closeTree state33580 [] cert33580
  · simp
  · decide
def state33581 := stateFrom [31, 30, 8, 2, 0] 13161728070 3829403960
def cert33581 : SearchTree := .node []
theorem tree33581 : Closed state33581 := by
  apply closeTree state33581 [] cert33581
  · simp
  · decide
def state33582 := stateFrom [30, 8, 2, 0] 4563402820 1145049360
def cert33582 : SearchTree := .node [(1, .node [(3, .node [(27, .node [(20, .node []), (22, .node [])])])]), (3, .node []), (7, .node []), (9, .node []), (10, .hole 0), (11, .hole 1), (13, .hole 2), (14, .hole 3), (17, .hole 4), (19, .hole 5), (23, .hole 6), (24, .hole 7), (25, .hole 8), (27, .hole 9), (29, .hole 10), (31, .hole 11)]
theorem tree33582 : Closed state33582 := by
  apply closeTree state33582 [state33542, state33549, state33553, state33560, state33564, state33567, state33570, state33574, state33576, state33578, state33580, state33581] cert33582
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree33542
    · exact tree33549
    · exact tree33553
    · exact tree33560
    · exact tree33564
    · exact tree33567
    · exact tree33570
    · exact tree33574
    · exact tree33576
    · exact tree33578
    · exact tree33580
    · exact tree33581
  · decide
def state33629 := stateFrom [31, 8, 2, 0] 5100273764 2222983432
def cert33629 : SearchTree := .node [(3, .node []), (10, .node []), (13, .node []), (14, .node []), (25, .node []), (26, .node []), (33, .node [])]
theorem tree33629 : Closed state33629 := by
  apply closeTree state33629 [] cert33629
  · simp
  · decide
def state33672 := stateFrom [33, 8, 2, 0] 6710886476 8690598658
def cert33672 : SearchTree := .node [(1, .node []), (10, .node []), (11, .node []), (13, .node []), (19, .node [])]
theorem tree33672 : Closed state33672 := by
  apply closeTree state33672 [] cert33672
  · simp
  · decide
def state33673 := stateFrom [8, 2, 0] 4563402820 67109120
def cert33673 : SearchTree := .node [(9, .node [(3, .node []), (11, .node []), (12, .node []), (14, .node []), (15, .node [])]), (11, .hole 0), (12, .hole 1), (13, .hole 2), (15, .hole 3), (16, .hole 4), (17, .hole 5), (19, .hole 6), (20, .hole 7), (21, .hole 8), (23, .hole 9), (24, .hole 10), (25, .hole 11), (26, .node [(20, .node [])]), (27, .hole 12), (29, .hole 13), (30, .hole 14), (31, .hole 15), (33, .hole 16)]
theorem tree33673 : Closed state33673 := by
  apply closeTree state33673 [state32825, state32859, state32897, state32949, state33011, state33047, state33085, state33127, state33245, state33287, state33315, state33376, state33416, state33475, state33582, state33629, state33672] cert33673
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree32825
    · exact tree32859
    · exact tree32897
    · exact tree32949
    · exact tree33011
    · exact tree33047
    · exact tree33085
    · exact tree33127
    · exact tree33245
    · exact tree33287
    · exact tree33315
    · exact tree33376
    · exact tree33416
    · exact tree33475
    · exact tree33582
    · exact tree33629
    · exact tree33672
  · decide
def state33744 := stateFrom [14, 12, 9, 2, 0] 4982834340 2186301960
def cert33744 : SearchTree := .node [(19, .node [(27, .node [(3, .node []), (20, .node [])]), (32, .node [(3, .node [])])])]
theorem tree33744 : Closed state33744 := by
  apply closeTree state33744 [] cert33744
  · simp
  · decide
def state33762 := stateFrom [12, 9, 2, 0] 4445963396 2185237000
def cert33762 : SearchTree := .node [(5, .node []), (11, .node []), (14, .hole 0), (16, .node []), (19, .node [])]
theorem tree33762 : Closed state33762 := by
  apply closeTree state33762 [state33744] cert33762
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree33744
  · decide
end E34C.Sorted34

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state33795 := stateFrom [13, 9, 2, 0] 4437575812 1109402128
def cert33795 : SearchTree := .node [(6, .node []), (15, .node []), (16, .node []), (20, .node []), (24, .node []), (28, .node [])]
theorem tree33795 : Closed state33795 := by
  apply closeTree state33795 [] cert33795
  · simp
  · decide
def state33851 := stateFrom [27, 31, 21, 14, 9, 2, 0] 4450292868 4064141944
def cert33851 : SearchTree := .node [(5, .node [])]
theorem tree33851 : Closed state33851 := by
  apply closeTree state33851 [] cert33851
  · simp
  · decide
def state33854 := stateFrom [31, 21, 14, 9, 2, 0] 4450292868 2721636904
def cert33854 : SearchTree := .node [(10, .node [(20, .node [])]), (17, .node [(5, .node []), (15, .node [])]), (22, .node [(5, .node [])]), (27, .hole 0)]
theorem tree33854 : Closed state33854 := by
  apply closeTree state33854 [state33851] cert33854
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree33851
  · decide
def state33855 := stateFrom [21, 14, 9, 2, 0] 4433383556 574153248
def cert33855 : SearchTree := .node [(31, .hole 0)]
theorem tree33855 : Closed state33855 := by
  apply closeTree state33855 [state33854] cert33855
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree33854
  · decide
def state33861 := stateFrom [14, 9, 2, 0] 4433383556 571490848
def cert33861 : SearchTree := .node [(11, .node []), (16, .node [(31, .node [])]), (21, .hole 0), (26, .node []), (31, .node [])]
theorem tree33861 : Closed state33861 := by
  apply closeTree state33861 [state33855] cert33861
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree33855
  · decide
def state33913 := stateFrom [15, 9, 2, 0] 4431290500 302547520
def cert33913 : SearchTree := .node [(1, .node []), (8, .node []), (11, .node []), (16, .node []), (17, .node []), (22, .node [])]
theorem tree33913 : Closed state33913 := by
  apply closeTree state33913 [] cert33913
  · simp
  · decide
def state33962 := stateFrom [31, 17, 9, 2, 0] 4435005572 2785149736
def cert33962 : SearchTree := .node []
theorem tree33962 : Closed state33962 := by
  apply closeTree state33962 [] cert33962
  · simp
  · decide
def state33964 := stateFrom [17, 9, 2, 0] 4429742212 100795136
def cert33964 : SearchTree := .node [(10, .node []), (11, .node []), (13, .node []), (14, .node []), (16, .node []), (24, .node []), (28, .node []), (30, .node []), (31, .hole 0)]
theorem tree33964 : Closed state33964 := by
  apply closeTree state33964 [state33962] cert33964
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree33962
  · decide
def state34035 := stateFrom [15, 19, 9, 2, 0] 5771493588 52995584
def cert34035 : SearchTree := .node []
theorem tree34035 : Closed state34035 := by
  apply closeTree state34035 [] cert34035
  · simp
  · decide
def state34039 := stateFrom [16, 19, 9, 2, 0] 6576799884 52282880
def cert34039 : SearchTree := .node []
theorem tree34039 : Closed state34039 := by
  apply closeTree state34039 [] cert34039
  · simp
  · decide
def state34069 := stateFrom [21, 19, 9, 2, 0] 4433514628 52995584
def cert34069 : SearchTree := .node [(26, .node [(5, .node [(10, .node [])]), (22, .node [(10, .node []), (15, .node [])]), (27, .node [(10, .node [])])])]
theorem tree34069 : Closed state34069 := by
  apply closeTree state34069 [] cert34069
  · simp
  · decide
def state34073 := stateFrom [26, 19, 9, 2, 0] 4429316228 117999360
def cert34073 : SearchTree := .node []
theorem tree34073 : Closed state34073 := by
  apply closeTree state34073 [] cert34073
  · simp
  · decide
def state34075 := stateFrom [31, 19, 9, 2, 0] 4433514628 2735244840
def cert34075 : SearchTree := .node []
theorem tree34075 : Closed state34075 := by
  apply closeTree state34075 [] cert34075
  · simp
  · decide
def state34076 := stateFrom [19, 9, 2, 0] 4429316228 50890240
def cert34076 : SearchTree := .node [(1, .node []), (11, .node []), (12, .node [(14, .node [(27, .node [])])]), (13, .node []), (14, .node [(16, .node [])]), (15, .hole 0), (16, .hole 1), (21, .hole 2), (26, .hole 3), (31, .hole 4)]
theorem tree34076 : Closed state34076 := by
  apply closeTree state34076 [state34035, state34039, state34069, state34073, state34075] cert34076
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree34035
    · exact tree34039
    · exact tree34069
    · exact tree34073
    · exact tree34075
  · decide
def state34145 := stateFrom [21, 9, 2, 0] 4429742212 39858688
def cert34145 : SearchTree := .node [(14, .node [(16, .node [])]), (16, .node []), (23, .node []), (26, .node [(28, .node [])]), (28, .node [])]
theorem tree34145 : Closed state34145 := by
  apply closeTree state34145 [] cert34145
  · simp
  · decide
def state34174 := stateFrom [22, 9, 2, 0] 4430250116 39858688
def cert34174 : SearchTree := .node [(8, .node []), (15, .node []), (23, .node []), (24, .node [])]
theorem tree34174 : Closed state34174 := by
  apply closeTree state34174 [] cert34174
  · simp
  · decide
def state34221 := stateFrom [23, 9, 2, 0] 4431290500 43010560
def cert34221 : SearchTree := .node [(10, .node []), (11, .node []), (16, .node []), (22, .node []), (25, .node []), (30, .node [])]
theorem tree34221 : Closed state34221 := by
  apply closeTree state34221 [] cert34221
  · simp
  · decide
def state34254 := stateFrom [24, 9, 2, 0] 4433383556 50890240
def cert34254 : SearchTree := .node [(11, .node []), (16, .node []), (17, .node []), (21, .node [(26, .node [])]), (26, .node []), (31, .node [])]
theorem tree34254 : Closed state34254 := by
  apply closeTree state34254 [] cert34254
  · simp
  · decide
def state34287 := stateFrom [25, 9, 2, 0] 4437575812 33882624
def cert34287 : SearchTree := .node [(14, .node []), (20, .node [])]
theorem tree34287 : Closed state34287 := by
  apply closeTree state34287 [] cert34287
  · simp
  · decide
def state34351 := stateFrom [19, 26, 9, 2, 0] 4445963396 101352192
def cert34351 : SearchTree := .node [(21, .node [(5, .node []), (10, .node []), (22, .node []), (27, .node [])])]
theorem tree34351 : Closed state34351 := by
  apply closeTree state34351 [] cert34351
  · simp
  · decide
def state34371 := stateFrom [21, 26, 9, 2, 0] 4987032740 103457536
def cert34371 : SearchTree := .node [(33, .node [(5, .node [(17, .node [])]), (22, .node [(17, .node [])])])]
theorem tree34371 : Closed state34371 := by
  apply closeTree state34371 [] cert34371
  · simp
  · decide
def state34377 := stateFrom [33, 26, 9, 2, 0] 4445963396 10838213386
def cert34377 : SearchTree := .node []
theorem tree34377 : Closed state34377 := by
  apply closeTree state34377 [] cert34377
  · simp
  · decide
def state34378 := stateFrom [26, 9, 2, 0] 4445963396 100795136
def cert34378 : SearchTree := .node [(11, .node []), (16, .node [(21, .node [(5, .node [(17, .node [])]), (22, .node [(17, .node [])])])]), (19, .hole 0), (21, .hole 1), (28, .node []), (33, .hole 2)]
theorem tree34378 : Closed state34378 := by
  apply closeTree state34378 [state34351, state34371, state34377] cert34378
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree34351
    · exact tree34371
    · exact tree34377
  · decide
def state34408 := stateFrom [28, 9, 2, 0] 4496294276 302547520
def cert34408 : SearchTree := .node [(1, .node []), (11, .node []), (30, .node [])]
theorem tree34408 : Closed state34408 := by
  apply closeTree state34408 [] cert34408
  · simp
  · decide
def state34492 := stateFrom [12, 29, 9, 2, 0] 6576799884 592467488
def cert34492 : SearchTree := .node []
theorem tree34492 : Closed state34492 := by
  apply closeTree state34492 [] cert34492
  · simp
  · decide
def state34499 := stateFrom [13, 29, 9, 2, 0] 5503254676 581986848
def cert34499 : SearchTree := .node []
theorem tree34499 : Closed state34499 := by
  apply closeTree state34499 [] cert34499
  · simp
  · decide
def state34506 := stateFrom [16, 29, 9, 2, 0] 4431290500 571818528
def cert34506 : SearchTree := .node []
theorem tree34506 : Closed state34506 := by
  apply closeTree state34506 [] cert34506
  · simp
  · decide
end E34C.Sorted34
