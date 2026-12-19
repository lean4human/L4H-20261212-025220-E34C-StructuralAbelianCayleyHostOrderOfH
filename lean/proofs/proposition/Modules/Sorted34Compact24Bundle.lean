import Sorted34Compact22Bundle

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state14116 := stateFrom [19, 11, 1, 0] 8607040514 76056832
def cert14116 : SearchTree := .node [(9, .node []), (20, .node [(29, .node [])]), (21, .node []), (28, .node [(29, .node [])]), (29, .node [])]
theorem tree14116 : Closed state14116 := by
  apply closeTree state14116 [] cert14116
  · simp
  · decide
def state14148 := stateFrom [20, 11, 1, 0] 8607269890 43010560
def cert14148 : SearchTree := .node [(5, .node []), (12, .node []), (21, .node []), (26, .node []), (30, .node [])]
theorem tree14148 : Closed state14148 := by
  apply closeTree state14148 [] cert14148
  · simp
  · decide
def state14199 := stateFrom [22, 11, 1, 0] 8608818178 12589056
def cert14199 : SearchTree := .node [(9, .node []), (12, .node [(32, .node [(20, .node [(6, .node []), (7, .node []), (30, .node [])])])]), (32, .node [])]
theorem tree14199 : Closed state14199 := by
  apply closeTree state14199 [] cert14199
  · simp
  · decide
def state14260 := stateFrom [15, 25, 11, 1, 0] 9680454674 43567616
def cert14260 : SearchTree := .node []
theorem tree14260 : Closed state14260 := by
  apply closeTree state14260 [] cert14260
  · simp
  · decide
def state14264 := stateFrom [18, 25, 11, 1, 0] 8740930690 43469312
def cert14264 : SearchTree := .node []
theorem tree14264 : Closed state14264 := by
  apply closeTree state14264 [] cert14264
  · simp
  · decide
def state14276 := stateFrom [21, 25, 11, 1, 0] 9680454674 45115904
def cert14276 : SearchTree := .node [(26, .node [])]
theorem tree14276 : Closed state14276 := by
  apply closeTree state14276 [] cert14276
  · simp
  · decide
def state14281 := stateFrom [26, 25, 11, 1, 0] 8607269890 110119680
def cert14281 : SearchTree := .node []
theorem tree14281 : Closed state14281 := by
  apply closeTree state14281 [] cert14281
  · simp
  · decide
def state14284 := stateFrom [27, 25, 11, 1, 0] 12902007814 244337536
def cert14284 : SearchTree := .node []
theorem tree14284 : Closed state14284 := by
  apply closeTree state14284 [] cert14284
  · simp
  · decide
def state14286 := stateFrom [28, 25, 11, 1, 0] 10754327562 445663936
def cert14286 : SearchTree := .node []
theorem tree14286 : Closed state14286 := by
  apply closeTree state14286 [] cert14286
  · simp
  · decide
def state14287 := stateFrom [29, 25, 11, 1, 0] 9680782354 848317024
def cert14287 : SearchTree := .node []
theorem tree14287 : Closed state14287 := by
  apply closeTree state14287 [] cert14287
  · simp
  · decide
def state14288 := stateFrom [32, 25, 11, 1, 0] 8743036034 6485461516
def cert14288 : SearchTree := .node []
theorem tree14288 : Closed state14288 := by
  apply closeTree state14288 [] cert14288
  · simp
  · decide
def state14289 := stateFrom [25, 11, 1, 0] 8606712834 43010560
def cert14289 : SearchTree := .node [(3, .node []), (4, .node []), (8, .node []), (9, .node [(27, .node [(18, .node [(20, .node [])])])]), (12, .node []), (15, .hole 0), (18, .hole 1), (21, .hole 2), (26, .hole 3), (27, .hole 4), (28, .hole 5), (29, .hole 6), (32, .hole 7)]
theorem tree14289 : Closed state14289 := by
  apply closeTree state14289 [state14260, state14264, state14276, state14281, state14284, state14286, state14287, state14288] cert14289
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree14260
    · exact tree14264
    · exact tree14276
    · exact tree14281
    · exact tree14284
    · exact tree14286
    · exact tree14287
    · exact tree14288
  · decide
def state14322 := stateFrom [29, 21, 16, 26, 11, 1, 0] 9177138722 2495473992
def cert14322 : SearchTree := .node [(19, .node []), (28, .node [])]
theorem tree14322 : Closed state14322 := by
  apply closeTree state14322 [] cert14322
  · simp
  · decide
def state14325 := stateFrom [21, 16, 26, 11, 1, 0] 9177138722 79554816
def cert14325 : SearchTree := .node [(5, .node [(4, .node []), (14, .node [])]), (24, .node [(14, .node []), (19, .node [])]), (29, .hole 0)]
theorem tree14325 : Closed state14325 := by
  apply closeTree state14325 [state14322] cert14325
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree14322
  · decide
def state14327 := stateFrom [16, 26, 11, 1, 0] 9177138722 76384512
def cert14327 : SearchTree := .node [(21, .hole 0)]
theorem tree14327 : Closed state14327 := by
  apply closeTree state14327 [state14325] cert14327
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree14325
  · decide
def state14347 := stateFrom [26, 11, 1, 0] 8640267778 76056832
def cert14347 : SearchTree := .node [(12, .node []), (16, .hole 0), (17, .node []), (20, .node []), (21, .node []), (27, .node []), (28, .node []), (31, .node [])]
theorem tree14347 : Closed state14347 := by
  apply closeTree state14347 [state14327] cert14347
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree14327
  · decide
def state14388 := stateFrom [17, 27, 11, 1, 0] 8942257474 143067264
def cert14388 : SearchTree := .node []
theorem tree14388 : Closed state14388 := by
  apply closeTree state14388 [] cert14388
  · simp
  · decide
def state14423 := stateFrom [33, 28, 19, 27, 11, 1, 0] 8707507970 5249030372
def cert14423 : SearchTree := .node [(7, .node []), (16, .node [])]
theorem tree14423 : Closed state14423 := by
  apply closeTree state14423 [] cert14423
  · simp
  · decide
def state14424 := stateFrom [28, 19, 27, 11, 1, 0] 8707507970 411928768
def cert14424 : SearchTree := .node [(8, .node [(7, .node []), (16, .node [])]), (24, .node [(15, .node []), (16, .node [])]), (33, .hole 0)]
theorem tree14424 : Closed state14424 := by
  apply closeTree state14424 [state14423] cert14424
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree14423
  · decide
def state14426 := stateFrom [19, 27, 11, 1, 0] 8673821954 143493248
def cert14426 : SearchTree := .node [(28, .hole 0)]
theorem tree14426 : Closed state14426 := by
  apply closeTree state14426 [state14424] cert14426
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree14424
  · decide
def state14430 := stateFrom [28, 27, 11, 1, 0] 8673953026 411371712
def cert14430 : SearchTree := .node []
theorem tree14430 : Closed state14430 := by
  apply closeTree state14430 [] cert14430
  · simp
  · decide
def state14433 := stateFrom [27, 11, 1, 0] 8673821954 142936192
def cert14433 : SearchTree := .node [(3, .node [(28, .node [(8, .node [(7, .node []), (16, .node [])]), (33, .node [(16, .node [])])])]), (12, .node []), (17, .hole 0), (19, .hole 1), (28, .hole 2)]
theorem tree14433 : Closed state14433 := by
  apply closeTree state14433 [state14388, state14426, state14430] cert14433
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree14388
    · exact tree14426
    · exact tree14430
  · decide
def state14498 := stateFrom [18, 28, 11, 1, 0] 8740930690 277284928
def cert14498 : SearchTree := .node [(19, .node [(33, .node [(32, .node [])])]), (21, .node [(7, .node [])])]
theorem tree14498 : Closed state14498 := by
  apply closeTree state14498 [] cert14498
  · simp
  · decide
def state14515 := stateFrom [20, 28, 11, 1, 0] 8841594754 278579264
def cert14515 : SearchTree := .node []
theorem tree14515 : Closed state14515 := by
  apply closeTree state14515 [] cert14515
  · simp
  · decide
def state14519 := stateFrom [21, 28, 11, 1, 0] 8740930690 280127552
def cert14519 : SearchTree := .node []
theorem tree14519 : Closed state14519 := by
  apply closeTree state14519 [] cert14519
  · simp
  · decide
def state14522 := stateFrom [29, 28, 11, 1, 0] 8741258370 813828192
def cert14522 : SearchTree := .node []
theorem tree14522 : Closed state14522 := by
  apply closeTree state14522 [] cert14522
  · simp
  · decide
def state14524 := stateFrom [32, 28, 11, 1, 0] 9816777874 6719408204
def cert14524 : SearchTree := .node []
theorem tree14524 : Closed state14524 := by
  apply closeTree state14524 [] cert14524
  · simp
  · decide
def state14525 := stateFrom [28, 11, 1, 0] 8740930690 276957248
def cert14525 : SearchTree := .node [(3, .node []), (4, .node [(18, .node [(7, .node [])])]), (12, .node []), (18, .hole 0), (19, .node [(20, .node [(33, .node [])])]), (20, .hole 1), (21, .hole 2), (29, .hole 3), (32, .hole 4)]
theorem tree14525 : Closed state14525 := by
  apply closeTree state14525 [state14498, state14515, state14519, state14522, state14524] cert14525
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree14498
    · exact tree14515
    · exact tree14519
    · exact tree14522
    · exact tree14524
  · decide
def state14579 := stateFrom [30, 29, 11, 1, 0] 8875705410 1619331120
def cert14579 : SearchTree := .node []
theorem tree14579 : Closed state14579 := by
  apply closeTree state14579 [] cert14579
  · simp
  · decide
def state14581 := stateFrom [29, 11, 1, 0] 8875148354 545589280
def cert14581 : SearchTree := .node [(5, .node [(17, .node [(22, .node []), (24, .node [(14, .node [])])])]), (12, .node []), (17, .node []), (20, .node []), (30, .hole 0)]
theorem tree14581 : Closed state14581 := by
  apply closeTree state14581 [state14579] cert14581
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree14579
  · decide
def state14632 := stateFrom [20, 30, 11, 1, 0] 9177138722 1083754512
def cert14632 : SearchTree := .node [(21, .node [(9, .node [(4, .node []), (14, .node [])]), (24, .node [(14, .node []), (23, .node [])]), (33, .node [])])]
theorem tree14632 : Closed state14632 := by
  apply closeTree state14632 [] cert14632
  · simp
  · decide
def state14638 := stateFrom [30, 11, 1, 0] 9143583778 1082689552
def cert14638 : SearchTree := .node [(12, .node []), (16, .node []), (20, .hole 0), (21, .node []), (31, .node [])]
theorem tree14638 : Closed state14638 := by
  apply closeTree state14638 [state14632] cert14638
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree14632
  · decide
def state14682 := stateFrom [26, 31, 11, 1, 0] 10217882674 2257603336
def cert14682 : SearchTree := .node []
theorem tree14682 : Closed state14682 := by
  apply closeTree state14682 [] cert14682
  · simp
  · decide
def state14685 := stateFrom [32, 31, 11, 1, 0] 9682560018 6451906572
def cert14685 : SearchTree := .node []
theorem tree14685 : Closed state14685 := by
  apply closeTree state14685 [] cert14685
  · simp
  · decide
end E34C.Sorted34

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state14686 := stateFrom [31, 11, 1, 0] 9680454674 2156939272
def cert14686 : SearchTree := .node [(7, .node []), (9, .node []), (12, .node []), (15, .node []), (18, .node []), (21, .node [(26, .node [(29, .node [])])]), (26, .hole 0), (32, .hole 1)]
theorem tree14686 : Closed state14686 := by
  apply closeTree state14686 [state14682, state14685] cert14686
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree14682
    · exact tree14685
  · decide
def state14718 := stateFrom [32, 11, 1, 0] 10754196490 4305463300
def cert14718 : SearchTree := .node [(8, .node []), (12, .node []), (14, .node []), (28, .node [])]
theorem tree14718 : Closed state14718 := by
  apply closeTree state14718 [] cert14718
  · simp
  · decide
def state14719 := stateFrom [11, 1, 0] 8606712834 8390656
def cert14719 : SearchTree := .node [(13, .node [(3, .node []), (14, .node []), (21, .node []), (29, .node [])]), (14, .hole 0), (15, .hole 1), (16, .hole 2), (17, .hole 3), (18, .hole 4), (19, .hole 5), (20, .hole 6), (22, .hole 7), (25, .hole 8), (26, .hole 9), (27, .hole 10), (28, .hole 11), (29, .hole 12), (30, .hole 13), (31, .hole 14), (32, .hole 15)]
theorem tree14719 : Closed state14719 := by
  apply closeTree state14719 [state13869, state13904, state13968, state13999, state14077, state14116, state14148, state14199, state14289, state14347, state14433, state14525, state14581, state14638, state14686, state14718] cert14719
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree13869
    · exact tree13904
    · exact tree13968
    · exact tree13999
    · exact tree14077
    · exact tree14116
    · exact tree14148
    · exact tree14199
    · exact tree14289
    · exact tree14347
    · exact tree14433
    · exact tree14525
    · exact tree14581
    · exact tree14638
    · exact tree14686
    · exact tree14718
  · decide
def state14781 := stateFrom [15, 12, 1, 0] 8599390210 2152239112
def cert14781 : SearchTree := .node [(4, .node []), (13, .node []), (16, .node []), (26, .node []), (29, .node []), (32, .node [])]
theorem tree14781 : Closed state14781 := by
  apply closeTree state14781 [] cert14781
  · simp
  · decide
def state14828 := stateFrom [16, 12, 1, 0] 8598882306 1078267920
def cert14828 : SearchTree := .node [(5, .node [(31, .node [])]), (9, .node []), (13, .node []), (14, .node []), (17, .node []), (27, .node []), (31, .node [])]
theorem tree14828 : Closed state14828 := by
  apply closeTree state14828 [] cert14828
  · simp
  · decide
def state14854 := stateFrom [17, 12, 1, 0] 8598652930 541200416
def cert14854 : SearchTree := .node [(13, .node []), (28, .node []), (30, .node [])]
theorem tree14854 : Closed state14854 := by
  apply closeTree state14854 [] cert14854
  · simp
  · decide
def state14912 := stateFrom [29, 18, 12, 1, 0] 8598456322 809832544
def cert14912 : SearchTree := .node []
theorem tree14912 : Closed state14912 := by
  apply closeTree state14912 [] cert14912
  · simp
  · decide
def state14914 := stateFrom [32, 18, 12, 1, 0] 8599521282 6715412556
def cert14914 : SearchTree := .node []
theorem tree14914 : Closed state14914 := by
  apply closeTree state14914 [] cert14914
  · simp
  · decide
def state14915 := stateFrom [18, 12, 1, 0] 8598456322 272961600
def cert14915 : SearchTree := .node [(7, .node []), (13, .node []), (15, .node []), (19, .node [(29, .node [(33, .node [(16, .node [])])])]), (25, .node []), (29, .hole 0), (32, .hole 1)]
theorem tree14915 : Closed state14915 := by
  apply closeTree state14915 [state14912, state14914] cert14915
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree14912
    · exact tree14914
  · decide
def state14964 := stateFrom [19, 12, 1, 0] 8598652930 138973312
def cert14964 : SearchTree := .node [(3, .node []), (8, .node []), (13, .node [(30, .node [])]), (20, .node []), (28, .node []), (29, .node []), (30, .node [])]
theorem tree14964 : Closed state14964 := by
  apply closeTree state14964 [] cert14964
  · simp
  · decide
def state14996 := stateFrom [20, 12, 1, 0] 8598882306 72372480
def cert14996 : SearchTree := .node [(5, .node []), (9, .node []), (13, .node []), (31, .node [])]
theorem tree14996 : Closed state14996 := by
  apply closeTree state14996 [] cert14996
  · simp
  · decide
def state15046 := stateFrom [21, 12, 1, 0] 8599390210 39858688
def cert15046 : SearchTree := .node [(10, .node []), (13, .node []), (22, .node [(32, .node [(14, .node [(3, .node []), (4, .node [])])])]), (32, .node [])]
theorem tree15046 : Closed state15046 := by
  apply closeTree state15046 [] cert15046
  · simp
  · decide
def state15079 := stateFrom [22, 12, 1, 0] 8600430594 20976640
def cert15079 : SearchTree := .node [(9, .node []), (17, .node []), (25, .node [])]
theorem tree15079 : Closed state15079 := by
  apply closeTree state15079 [] cert15079
  · simp
  · decide
def state15179 := stateFrom [33, 18, 13, 24, 12, 1, 0] 9403631714 4353684996
def cert15179 : SearchTree := .node [(4, .node []), (22, .node []), (27, .node [])]
theorem tree15179 : Closed state15179 := by
  apply closeTree state15179 [] cert15179
  · simp
  · decide
def state15180 := stateFrom [18, 13, 24, 12, 1, 0] 9403631714 23540736
def cert15180 : SearchTree := .node [(5, .node [(4, .node []), (10, .node []), (16, .node [])]), (28, .node [(22, .node []), (27, .node [])]), (33, .hole 0)]
theorem tree15180 : Closed state15180 := by
  apply closeTree state15180 [state15179] cert15180
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree15179
  · decide
def state15202 := stateFrom [13, 24, 12, 1, 0] 8598325250 23081984
def cert15202 : SearchTree := .node [(18, .hole 0), (19, .node []), (30, .node [])]
theorem tree15202 : Closed state15202 := by
  apply closeTree state15202 [state15180] cert15202
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree15180
  · decide
def state15221 := stateFrom [16, 24, 12, 1, 0] 9739176210 21861376
def cert15221 : SearchTree := .node [(20, .node [])]
theorem tree15221 : Closed state15221 := by
  apply closeTree state15221 [] cert15221
  · simp
  · decide
def state15238 := stateFrom [17, 24, 12, 1, 0] 9269414050 21435392
def cert15238 : SearchTree := .node [(18, .node [])]
theorem tree15238 : Closed state15238 := by
  apply closeTree state15238 [] cert15238
  · simp
  · decide
def state15252 := stateFrom [18, 24, 12, 1, 0] 8866760770 21435392
def cert15252 : SearchTree := .node [(19, .node [])]
theorem tree15252 : Closed state15252 := by
  apply closeTree state15252 [] cert15252
  · simp
  · decide
def state15258 := stateFrom [19, 24, 12, 1, 0] 9269414050 21861376
def cert15258 : SearchTree := .node []
theorem tree15258 : Closed state15258 := by
  apply closeTree state15258 [] cert15258
  · simp
  · decide
def state15262 := stateFrom [20, 24, 12, 1, 0] 9739176210 22598656
def cert15262 : SearchTree := .node []
theorem tree15262 : Closed state15262 := by
  apply closeTree state15262 [] cert15262
  · simp
  · decide
def state15265 := stateFrom [21, 24, 12, 1, 0] 10779363850 24146944
def cert15265 : SearchTree := .node []
theorem tree15265 : Closed state15265 := by
  apply closeTree state15265 [] cert15265
  · simp
  · decide
def state15278 := stateFrom [25, 24, 12, 1, 0] 8600430594 54531584
def cert15278 : SearchTree := .node [(26, .node [])]
theorem tree15278 : Closed state15278 := by
  apply closeTree state15278 [] cert15278
  · simp
  · decide
def state15282 := stateFrom [26, 24, 12, 1, 0] 12894357510 121640704
def cert15282 : SearchTree := .node []
theorem tree15282 : Closed state15282 := by
  apply closeTree state15282 [] cert15282
  · simp
  · decide
def state15285 := stateFrom [27, 24, 12, 1, 0] 10746365962 222303616
def cert15285 : SearchTree := .node []
theorem tree15285 : Closed state15285 := by
  apply closeTree state15285 [] cert15285
  · simp
  · decide
def state15287 := stateFrom [28, 24, 12, 1, 0] 9672394770 423630016
def cert15287 : SearchTree := .node []
theorem tree15287 : Closed state15287 := by
  apply closeTree state15287 [] cert15287
  · simp
  · decide
def state15289 := stateFrom [30, 24, 12, 1, 0] 8867088450 1631589424
def cert15289 : SearchTree := .node []
theorem tree15289 : Closed state15289 := by
  apply closeTree state15289 [] cert15289
  · simp
  · decide
def state15291 := stateFrom [31, 24, 12, 1, 0] 8733100162 3242202136
def cert15291 : SearchTree := .node []
theorem tree15291 : Closed state15291 := by
  apply closeTree state15291 [] cert15291
  · simp
  · decide
def state15292 := stateFrom [32, 24, 12, 1, 0] 8666499330 6463427596
def cert15292 : SearchTree := .node []
theorem tree15292 : Closed state15292 := by
  apply closeTree state15292 [] cert15292
  · simp
  · decide
def state15293 := stateFrom [24, 12, 1, 0] 8598325250 20976640
def cert15293 : SearchTree := .node [(3, .node []), (4, .node []), (5, .node []), (7, .node []), (8, .node []), (9, .node []), (10, .node []), (13, .hole 0), (15, .node []), (16, .hole 1), (17, .hole 2), (18, .hole 3), (19, .hole 4), (20, .hole 5), (21, .hole 6), (25, .hole 7), (26, .hole 8), (27, .hole 9), (28, .hole 10), (30, .hole 11), (31, .hole 12), (32, .hole 13)]
theorem tree15293 : Closed state15293 := by
  apply closeTree state15293 [state15202, state15221, state15238, state15252, state15258, state15262, state15265, state15278, state15282, state15285, state15287, state15289, state15291, state15292] cert15293
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree15202
    · exact tree15221
    · exact tree15238
    · exact tree15252
    · exact tree15258
    · exact tree15262
    · exact tree15265
    · exact tree15278
    · exact tree15282
    · exact tree15285
    · exact tree15287
    · exact tree15289
    · exact tree15291
    · exact tree15292
  · decide
def state15332 := stateFrom [25, 12, 1, 0] 8615103490 39858688
def cert15332 : SearchTree := .node [(14, .node []), (15, .node []), (22, .node []), (26, .node [])]
theorem tree15332 : Closed state15332 := by
  apply closeTree state15332 [] cert15332
  · simp
  · decide
def state15363 := stateFrom [26, 12, 1, 0] 8631880194 72372480
def cert15363 : SearchTree := .node [(3, .node []), (15, .node []), (19, .node [])]
theorem tree15363 : Closed state15363 := by
  apply closeTree state15363 [] cert15363
  · simp
  · decide
end E34C.Sorted34
