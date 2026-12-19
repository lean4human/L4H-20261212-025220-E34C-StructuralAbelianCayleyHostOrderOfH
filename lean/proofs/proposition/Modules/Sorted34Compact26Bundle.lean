import Sorted34Compact24Bundle

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state15403 := stateFrom [27, 12, 1, 0] 8665434370 138973312
def cert15403 : SearchTree := .node [(4, .node []), (13, .node []), (16, .node []), (28, .node [])]
theorem tree15403 : Closed state15403 := by
  apply closeTree state15403 [] cert15403
  · simp
  · decide
def state15445 := stateFrom [28, 12, 1, 0] 8732543106 272961600
def cert15445 : SearchTree := .node [(3, .node []), (5, .node []), (13, .node []), (17, .node []), (19, .node []), (20, .node []), (29, .node [])]
theorem tree15445 : Closed state15445 := by
  apply closeTree state15445 [] cert15445
  · simp
  · decide
def state15504 := stateFrom [29, 12, 1, 0] 8866760770 541200416
def cert15504 : SearchTree := .node [(5, .node []), (13, .node []), (18, .node [(19, .node [(33, .node [])])]), (19, .node []), (22, .node []), (30, .node [])]
theorem tree15504 : Closed state15504 := by
  apply closeTree state15504 [] cert15504
  · simp
  · decide
def state15546 := stateFrom [30, 12, 1, 0] 9135196194 1078267920
def cert15546 : SearchTree := .node [(7, .node []), (13, .node [(19, .node [])]), (17, .node []), (19, .node []), (25, .node []), (31, .node [])]
theorem tree15546 : Closed state15546 := by
  apply closeTree state15546 [] cert15546
  · simp
  · decide
def state15584 := stateFrom [31, 12, 1, 0] 9672067090 2152239112
def cert15584 : SearchTree := .node [(8, .node []), (13, .node []), (14, .node []), (20, .node []), (32, .node [])]
theorem tree15584 : Closed state15584 := by
  apply closeTree state15584 [] cert15584
  · simp
  · decide
def state15624 := stateFrom [32, 12, 1, 0] 10745808906 4300230660
def cert15624 : SearchTree := .node [(5, .node []), (9, .node []), (13, .node []), (15, .node []), (21, .node []), (22, .node []), (29, .node [])]
theorem tree15624 : Closed state15624 := by
  apply closeTree state15624 [] cert15624
  · simp
  · decide
def state15625 := stateFrom [12, 1, 0] 8598325250 4198400
def cert15625 : SearchTree := .node [(14, .node [(3, .node []), (15, .node []), (25, .node []), (27, .node [])]), (15, .hole 0), (16, .hole 1), (17, .hole 2), (18, .hole 3), (19, .hole 4), (20, .hole 5), (21, .hole 6), (22, .hole 7), (24, .hole 8), (25, .hole 9), (26, .hole 10), (27, .hole 11), (28, .hole 12), (29, .hole 13), (30, .hole 14), (31, .hole 15), (32, .hole 16)]
theorem tree15625 : Closed state15625 := by
  apply closeTree state15625 [state14781, state14828, state14854, state14915, state14964, state14996, state15046, state15079, state15293, state15332, state15363, state15403, state15445, state15504, state15546, state15584, state15624] cert15625
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree14781
    · exact tree14828
    · exact tree14854
    · exact tree14915
    · exact tree14964
    · exact tree14996
    · exact tree15046
    · exact tree15079
    · exact tree15293
    · exact tree15332
    · exact tree15363
    · exact tree15403
    · exact tree15445
    · exact tree15504
    · exact tree15546
    · exact tree15584
    · exact tree15624
  · decide
def state15664 := stateFrom [29, 15, 13, 1, 0] 8595525634 5102936164
def cert15664 : SearchTree := .node []
theorem tree15664 : Closed state15664 := by
  apply closeTree state15664 [] cert15664
  · simp
  · decide
def state15665 := stateFrom [31, 15, 13, 1, 0] 8595525634 7518855196
def cert15665 : SearchTree := .node []
theorem tree15665 : Closed state15665 := by
  apply closeTree state15665 [] cert15665
  · simp
  · decide
def state15666 := stateFrom [15, 13, 1, 0] 8595197954 4297629700
def cert15666 : SearchTree := .node [(3, .node [(27, .node [(22, .node [(32, .node [])]), (24, .node [])])]), (4, .node []), (16, .node []), (27, .node []), (29, .hole 0), (31, .hole 1)]
theorem tree15666 : Closed state15666 := by
  apply closeTree state15666 [state15664, state15665] cert15666
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree15664
    · exact tree15665
  · decide
def state15736 := stateFrom [17, 13, 1, 0] 8594460674 1075978256
def cert15736 : SearchTree := .node [(5, .node []), (6, .node []), (14, .node []), (15, .node []), (25, .node []), (29, .node []), (31, .node []), (32, .node [])]
theorem tree15736 : Closed state15736 := by
  apply closeTree state15736 [] cert15736
  · simp
  · decide
def state15792 := stateFrom [19, 18, 13, 1, 0] 8862699586 539861024
def cert15792 : SearchTree := .node [(30, .node [(11, .node [(5, .node [])]), (22, .node [(5, .node [])]), (28, .node [(5, .node []), (16, .node [])])])]
theorem tree15792 : Closed state15792 := by
  apply closeTree state15792 [] cert15792
  · simp
  · decide
def state15801 := stateFrom [18, 13, 1, 0] 8594264066 539303968
def cert15801 : SearchTree := .node [(6, .node []), (14, .node []), (15, .node []), (16, .node []), (19, .hole 0), (25, .node []), (30, .node [])]
theorem tree15801 : Closed state15801 := by
  apply closeTree state15801 [state15792] cert15801
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree15792
  · decide
def state15824 := stateFrom [19, 13, 1, 0] 8594460674 271097920
def cert15824 : SearchTree := .node [(29, .node []), (30, .node [(31, .node [])]), (31, .node [])]
theorem tree15824 : Closed state15824 := by
  apply closeTree state15824 [] cert15824
  · simp
  · decide
def state15855 := stateFrom [20, 13, 1, 0] 8594690050 137388160
def cert15855 : SearchTree := .node [(14, .node []), (21, .node []), (28, .node []), (32, .node [])]
theorem tree15855 : Closed state15855 := by
  apply closeTree state15855 [] cert15855
  · simp
  · decide
def state15894 := stateFrom [21, 13, 1, 0] 8595197954 69214464
def cert15894 : SearchTree := .node [(6, .node []), (9, .node []), (10, .node []), (17, .node []), (25, .node []), (27, .node [])]
theorem tree15894 : Closed state15894 := by
  apply closeTree state15894 [] cert15894
  · simp
  · decide
def state15963 := stateFrom [14, 23, 13, 1, 0] 8627687938 28339200
def cert15963 : SearchTree := .node []
theorem tree15963 : Closed state15963 := by
  apply closeTree state15963 [] cert15963
  · simp
  · decide
def state15971 := stateFrom [15, 23, 13, 1, 0] 12956209414 28896256
def cert15971 : SearchTree := .node []
theorem tree15971 : Closed state15971 := by
  apply closeTree state15971 [] cert15971
  · simp
  · decide
def state15980 := stateFrom [18, 23, 13, 1, 0] 9131003938 27732992
def cert15980 : SearchTree := .node []
theorem tree15980 : Closed state15980 := by
  apply closeTree state15980 [] cert15980
  · simp
  · decide
def state15985 := stateFrom [21, 23, 13, 1, 0] 12956209414 28339200
def cert15985 : SearchTree := .node []
theorem tree15985 : Closed state15985 := by
  apply closeTree state15985 [] cert15985
  · simp
  · decide
def state15989 := stateFrom [25, 23, 13, 1, 0] 12889100294 60829184
def cert15989 : SearchTree := .node []
theorem tree15989 : Closed state15989 := by
  apply closeTree state15989 [] cert15989
  · simp
  · decide
def state15993 := stateFrom [30, 23, 13, 1, 0] 8728481922 1637887024
def cert15993 : SearchTree := .node []
theorem tree15993 : Closed state15993 := by
  apply closeTree state15993 [] cert15993
  · simp
  · decide
def state15995 := stateFrom [32, 23, 13, 1, 0] 8628244994 6469725196
def cert15995 : SearchTree := .node []
theorem tree15995 : Closed state15995 := by
  apply closeTree state15995 [] cert15995
  · simp
  · decide
def state15996 := stateFrom [23, 13, 1, 0] 8594132994 27274240
def cert15996 : SearchTree := .node [(4, .node []), (6, .node []), (11, .node [(25, .node [(20, .node [(19, .node [])]), (32, .node [(30, .node [])])])]), (14, .hole 0), (15, .hole 1), (18, .hole 2), (21, .hole 3), (25, .hole 4), (30, .hole 5), (32, .hole 6)]
theorem tree15996 : Closed state15996 := by
  apply closeTree state15996 [state15963, state15971, state15980, state15985, state15989, state15993, state15995] cert15996
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree15963
    · exact tree15971
    · exact tree15980
    · exact tree15985
    · exact tree15989
    · exact tree15993
    · exact tree15995
  · decide
def state16045 := stateFrom [4, 26, 13, 1, 0] 8627687938 3290439960
def cert16045 : SearchTree := .node [(14, .node [(33, .node [])]), (15, .node [])]
theorem tree16045 : Closed state16045 := by
  apply closeTree state16045 [] cert16045
  · simp
  · decide
def state16062 := stateFrom [14, 26, 13, 1, 0] 8627687938 70279424
def cert16062 : SearchTree := .node [(15, .node [])]
theorem tree16062 : Closed state16062 := by
  apply closeTree state16062 [] cert16062
  · simp
  · decide
def state16075 := stateFrom [17, 26, 13, 1, 0] 9701429778 69673216
def cert16075 : SearchTree := .node []
theorem tree16075 : Closed state16075 := by
  apply closeTree state16075 [] cert16075
  · simp
  · decide
def state16081 := stateFrom [27, 26, 13, 1, 0] 8628752898 203432320
def cert16081 : SearchTree := .node []
theorem tree16081 : Closed state16081 := by
  apply closeTree state16081 [] cert16081
  · simp
  · decide
end E34C.Sorted34

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state16086 := stateFrom [26, 13, 1, 0] 8627687938 69214464
def cert16086 : SearchTree := .node [(3, .node [(4, .node [(33, .node [])]), (14, .node [(33, .node [(21, .node []), (32, .node [])])])]), (4, .hole 0), (14, .hole 1), (15, .node []), (17, .hole 2), (27, .hole 3)]
theorem tree16086 : Closed state16086 := by
  apply closeTree state16086 [state16045, state16062, state16075, state16081] cert16086
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree16045
    · exact tree16062
    · exact tree16075
    · exact tree16081
  · decide
def state16131 := stateFrom [27, 13, 1, 0] 8661242114 137388160
def cert16131 : SearchTree := .node [(3, .node []), (5, .node []), (15, .node []), (19, .node []), (21, .node []), (25, .node []), (28, .node [])]
theorem tree16131 : Closed state16131 := by
  apply closeTree state16131 [] cert16131
  · simp
  · decide
def state16179 := stateFrom [21, 28, 13, 1, 0] 8795459970 272162880
def cert16179 : SearchTree := .node []
theorem tree16179 : Closed state16179 := by
  apply closeTree state16179 [] cert16179
  · simp
  · decide
def state16182 := stateFrom [29, 28, 13, 1, 0] 8728678530 807968864
def cert16182 : SearchTree := .node []
theorem tree16182 : Closed state16182 := by
  apply closeTree state16182 [] cert16182
  · simp
  · decide
def state16184 := stateFrom [28, 13, 1, 0] 8728350850 271097920
def cert16184 : SearchTree := .node [(6, .node []), (20, .node [(21, .node [(7, .node [(15, .node [])]), (26, .node [(4, .node []), (18, .node [])])])]), (21, .hole 0), (29, .hole 1)]
theorem tree16184 : Closed state16184 := by
  apply closeTree state16184 [state16179, state16182] cert16184
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree16179
    · exact tree16182
  · decide
def state16217 := stateFrom [29, 13, 1, 0] 8862568514 539303968
def cert16217 : SearchTree := .node [(4, .node []), (14, .node []), (17, .node []), (19, .node []), (21, .node []), (25, .node []), (30, .node [])]
theorem tree16217 : Closed state16217 := by
  apply closeTree state16217 [] cert16217
  · simp
  · decide
def state16280 := stateFrom [18, 30, 13, 1, 0] 9131003938 1076305936
def cert16280 : SearchTree := .node [(19, .node [(5, .node []), (11, .node []), (22, .node []), (28, .node [])])]
theorem tree16280 : Closed state16280 := by
  apply closeTree state16280 [] cert16280
  · simp
  · decide
def state16298 := stateFrom [19, 30, 13, 1, 0] 9407830114 1076862992
def cert16298 : SearchTree := .node [(25, .node [(11, .node [(17, .node [])]), (28, .node [(17, .node [])])])]
theorem tree16298 : Closed state16298 := by
  apply closeTree state16298 [] cert16298
  · simp
  · decide
def state16307 := stateFrom [31, 30, 13, 1, 0] 9131331618 3223461912
def cert16307 : SearchTree := .node []
theorem tree16307 : Closed state16307 := by
  apply closeTree state16307 [] cert16307
  · simp
  · decide
def state16308 := stateFrom [30, 13, 1, 0] 9131003938 1075978256
def cert16308 : SearchTree := .node [(8, .node [(19, .node [(11, .node [(17, .node [])]), (28, .node [(17, .node [])])])]), (14, .node []), (18, .hole 0), (19, .hole 1), (25, .node []), (31, .hole 2)]
theorem tree16308 : Closed state16308 := by
  apply closeTree state16308 [state16280, state16298, state16307] cert16308
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree16280
    · exact tree16298
    · exact tree16307
  · decide
def state16332 := stateFrom [31, 13, 1, 0] 9667874834 2149916680
def cert16332 : SearchTree := .node [(9, .node []), (14, .node []), (27, .node []), (32, .node [])]
theorem tree16332 : Closed state16332 := by
  apply closeTree state16332 [] cert16332
  · simp
  · decide
def state16352 := stateFrom [32, 13, 1, 0] 10741616650 4297629700
def cert16352 : SearchTree := .node [(10, .node []), (14, .node []), (29, .node [])]
theorem tree16352 : Closed state16352 := by
  apply closeTree state16352 [] cert16352
  · simp
  · decide
def state16353 := stateFrom [13, 1, 0] 8594132994 2105344
def cert16353 : SearchTree := .node [(15, .hole 0), (16, .node [(4, .node []), (14, .node []), (17, .node []), (28, .node [])]), (17, .hole 1), (18, .hole 2), (19, .hole 3), (20, .hole 4), (21, .hole 5), (23, .hole 6), (26, .hole 7), (27, .hole 8), (28, .hole 9), (29, .hole 10), (30, .hole 11), (31, .hole 12), (32, .hole 13)]
theorem tree16353 : Closed state16353 := by
  apply closeTree state16353 [state15666, state15736, state15801, state15824, state15855, state15894, state15996, state16086, state16131, state16184, state16217, state16308, state16332, state16352] cert16353
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree15666
    · exact tree15736
    · exact tree15801
    · exact tree15824
    · exact tree15855
    · exact tree15894
    · exact tree15996
    · exact tree16086
    · exact tree16131
    · exact tree16184
    · exact tree16217
    · exact tree16308
    · exact tree16332
    · exact tree16352
  · decide
def state16402 := stateFrom [17, 14, 1, 0] 8592367618 2148679688
def cert16402 : SearchTree := .node [(4, .node []), (15, .node []), (30, .node []), (32, .node [])]
theorem tree16402 : Closed state16402 := by
  apply closeTree state16402 [] cert16402
  · simp
  · decide
def state16450 := stateFrom [11, 18, 14, 1, 0] 10873872522 1100303376
def cert16450 : SearchTree := .node []
theorem tree16450 : Closed state16450 := by
  apply closeTree state16450 [] cert16450
  · simp
  · decide
def state16459 := stateFrom [15, 18, 14, 1, 0] 10739654666 1075691536
def cert16459 : SearchTree := .node [(16, .node [])]
theorem tree16459 : Closed state16459 := by
  apply closeTree state16459 [] cert16459
  · simp
  · decide
def state16463 := stateFrom [16, 18, 14, 1, 0] 12887138310 1075691536
def cert16463 : SearchTree := .node []
theorem tree16463 : Closed state16463 := by
  apply closeTree state16463 [] cert16463
  · simp
  · decide
def state16467 := stateFrom [19, 18, 14, 1, 0] 9129041954 1075691536
def cert16467 : SearchTree := .node []
theorem tree16467 : Closed state16467 := by
  apply closeTree state16467 [] cert16467
  · simp
  · decide
def state16470 := stateFrom [23, 18, 14, 1, 0] 9162596898 1087723536
def cert16470 : SearchTree := .node []
theorem tree16470 : Closed state16470 := by
  apply closeTree state16470 [] cert16470
  · simp
  · decide
def state16473 := stateFrom [27, 18, 14, 1, 0] 8625725954 1276461456
def cert16473 : SearchTree := .node []
theorem tree16473 : Closed state16473 := by
  apply closeTree state16473 [] cert16473
  · simp
  · decide
def state16475 := stateFrom [31, 18, 14, 1, 0] 8592171010 3222618136
def cert16475 : SearchTree := .node []
theorem tree16475 : Closed state16475 := by
  apply closeTree state16475 [] cert16475
  · simp
  · decide
def state16476 := stateFrom [18, 14, 1, 0] 8592171010 1075134480
def cert16476 : SearchTree := .node [(5, .node [(27, .node [(21, .node [(8, .node [])])]), (31, .node [(21, .node []), (25, .node [])])]), (6, .node []), (11, .hole 0), (15, .hole 1), (16, .hole 2), (19, .hole 3), (23, .hole 4), (27, .hole 5), (31, .hole 6)]
theorem tree16476 : Closed state16476 := by
  apply closeTree state16476 [state16450, state16459, state16463, state16467, state16470, state16473, state16475] cert16476
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree16450
    · exact tree16459
    · exact tree16463
    · exact tree16467
    · exact tree16470
    · exact tree16473
    · exact tree16475
  · decide
def state16511 := stateFrom [19, 14, 1, 0] 8592367618 538492960
def cert16511 : SearchTree := .node [(6, .node []), (15, .node [(32, .node [])]), (20, .node []), (31, .node []), (32, .node [])]
theorem tree16511 : Closed state16511 := by
  apply closeTree state16511 [] cert16511
  · simp
  · decide
def state16534 := stateFrom [20, 14, 1, 0] 8592596994 269500480
def cert16534 : SearchTree := .node [(17, .node []), (18, .node []), (29, .node [])]
theorem tree16534 : Closed state16534 := by
  apply closeTree state16534 [] cert16534
  · simp
  · decide
def state16606 := stateFrom [18, 22, 14, 1, 0] 9665781778 72831232
def cert16606 : SearchTree := .node [(27, .node [])]
theorem tree16606 : Closed state16606 := by
  apply closeTree state16606 [] cert16606
  · simp
  · decide
def state16611 := stateFrom [20, 22, 14, 1, 0] 13155442758 72929536
def cert16611 : SearchTree := .node []
theorem tree16611 : Closed state16611 := by
  apply closeTree state16611 [] cert16611
  · simp
  · decide
def state16614 := stateFrom [23, 22, 14, 1, 0] 8625594882 80763136
def cert16614 : SearchTree := .node []
theorem tree16614 : Closed state16614 := by
  apply closeTree state16614 [] cert16614
  · simp
  · decide
def state16617 := stateFrom [25, 22, 14, 1, 0] 10747914250 122705664
def cert16617 : SearchTree := .node []
theorem tree16617 : Closed state16617 := by
  apply closeTree state16617 [] cert16617
  · simp
  · decide
def state16619 := stateFrom [27, 22, 14, 1, 0] 9128910882 206590336
def cert16619 : SearchTree := .node []
theorem tree16619 : Closed state16619 := by
  apply closeTree state16619 [] cert16619
  · simp
  · decide
def state16621 := stateFrom [29, 22, 14, 1, 0] 8726814850 877678944
def cert16621 : SearchTree := .node []
theorem tree16621 : Closed state16621 := by
  apply closeTree state16621 [] cert16621
  · simp
  · decide
def state16623 := stateFrom [31, 22, 14, 1, 0] 8625725954 3293597976
def cert16623 : SearchTree := .node []
theorem tree16623 : Closed state16623 := by
  apply closeTree state16623 [] cert16623
  · simp
  · decide
def state16625 := stateFrom [22, 14, 1, 0] 8592039938 72372480
def cert16625 : SearchTree := .node [(3, .node []), (5, .node []), (9, .node [(15, .node [])]), (12, .node []), (15, .node [(16, .node [])]), (16, .node []), (18, .hole 0), (20, .hole 1), (23, .hole 2), (25, .hole 3), (27, .hole 4), (29, .hole 5), (31, .hole 6)]
theorem tree16625 : Closed state16625 := by
  apply closeTree state16625 [state16606, state16611, state16614, state16617, state16619, state16621, state16623] cert16625
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree16606
    · exact tree16611
    · exact tree16614
    · exact tree16617
    · exact tree16619
    · exact tree16621
    · exact tree16623
  · decide
end E34C.Sorted34
