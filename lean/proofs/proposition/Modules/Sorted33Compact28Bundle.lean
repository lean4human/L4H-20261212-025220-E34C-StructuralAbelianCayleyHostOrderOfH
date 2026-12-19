import Sorted33Compact26Bundle

namespace E34C.Sorted33
set_option maxRecDepth 10000
def state17064 := stateFrom [7, 6, 4, 3, 0] 5368709130 2885681364
def cert17064 : SearchTree := .node [(22, .node [(15, .node [(31, .node [])]), (16, .node [(31, .node [])]), (17, .node []), (32, .node [])]), (23, .hole 0)]
theorem tree17064 : Closed state17064 := by
  apply closeTree state17064 [state17057] cert17064
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree17057
  · decide
def state17117 := stateFrom [6, 4, 3, 0] 5368709130 2818572372
def cert17117 : SearchTree := .node [(5, .hole 0), (7, .hole 1), (9, .node []), (11, .node []), (13, .node []), (15, .node []), (18, .node []), (19, .node []), (22, .node []), (23, .node [])]
theorem tree17117 : Closed state17117 := by
  apply closeTree state17117 [state17017, state17064] cert17117
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree17017
    · exact tree17064
  · decide
def state17140 := stateFrom [30, 9, 7, 8, 4, 3, 0] 7784628270 803217360
def cert17140 : SearchTree := .node [(25, .node [(29, .node [(26, .node [])])]), (27, .node []), (29, .node [])]
theorem tree17140 : Closed state17140 := by
  apply closeTree state17140 [] cert17140
  · simp
  · decide
def state17141 := stateFrom [9, 7, 8, 4, 3, 0] 7784628270 788530128
def cert17141 : SearchTree := .node [(28, .node [(25, .node [(29, .node [])]), (26, .node []), (27, .node []), (29, .node [])]), (30, .hole 0)]
theorem tree17141 : Closed state17141 := by
  apply closeTree state17141 [state17140] cert17141
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree17140
  · decide
def state17160 := stateFrom [7, 8, 4, 3, 0] 5637144618 637534608
def cert17160 : SearchTree := .node [(9, .hole 0), (10, .node [])]
theorem tree17160 : Closed state17160 := by
  apply closeTree state17160 [state17141] cert17160
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree17141
  · decide
def state17207 := stateFrom [8, 4, 3, 0] 5637144618 570425616
def cert17207 : SearchTree := .node [(7, .hole 0), (9, .node [(11, .node [])]), (10, .node []), (11, .node []), (13, .node [])]
theorem tree17207 : Closed state17207 := by
  apply closeTree state17207 [state17160] cert17207
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree17160
  · decide
def state17231 := stateFrom [32, 10, 7, 9, 4, 3, 0] 7650410574 935333808
def cert17231 : SearchTree := .node [(26, .node []), (29, .node [])]
theorem tree17231 : Closed state17231 := by
  apply closeTree state17231 [] cert17231
  · simp
  · decide
def state17232 := stateFrom [10, 7, 9, 4, 3, 0] 7650410574 897582768
def cert17232 : SearchTree := .node [(27, .node [(24, .node [(28, .node [])]), (25, .node []), (26, .node []), (28, .node []), (29, .node [])]), (32, .hole 0)]
theorem tree17232 : Closed state17232 := by
  apply closeTree state17232 [state17231] cert17232
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree17231
  · decide
def state17242 := stateFrom [7, 9, 4, 3, 0] 7650410574 889193136
def cert17242 : SearchTree := .node [(10, .hole 0)]
theorem tree17242 : Closed state17242 := by
  apply closeTree state17242 [state17232] cert17242
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree17232
  · decide
def state17274 := stateFrom [9, 4, 3, 0] 5502926922 822084144
def cert17274 : SearchTree := .node [(7, .hole 0), (10, .node []), (11, .node []), (12, .node []), (31, .node [])]
theorem tree17274 : Closed state17274 := by
  apply closeTree state17274 [state17242] cert17274
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree17242
  · decide
def state17339 := stateFrom [11, 4, 3, 0] 5402263818 608176272
def cert17339 : SearchTree := .node [(5, .node []), (9, .node []), (12, .node []), (29, .node [])]
theorem tree17339 : Closed state17339 := by
  apply closeTree state17339 [] cert17339
  · simp
  · decide
def state17407 := stateFrom [13, 4, 3, 0] 5377098762 554705424
def cert17407 : SearchTree := .node [(5, .node []), (7, .node []), (14, .node []), (16, .node []), (25, .node [])]
theorem tree17407 : Closed state17407 := by
  apply closeTree state17407 [] cert17407
  · simp
  · decide
def state17427 := stateFrom [14, 4, 3, 0] 5372905482 545801232
def cert17427 : SearchTree := .node [(15, .node []), (17, .node []), (26, .node [])]
theorem tree17427 : Closed state17427 := by
  apply closeTree state17427 [] cert17427
  · simp
  · decide
def state17453 := stateFrom [15, 4, 3, 0] 5370810378 541362192
def cert17453 : SearchTree := .node [(14, .node []), (16, .node []), (25, .node []), (27, .node [])]
theorem tree17453 : Closed state17453 := by
  apply closeTree state17453 [] cert17453
  · simp
  · decide
def state17482 := stateFrom [16, 4, 3, 0] 5369765898 539168784
def cert17482 : SearchTree := .node [(10, .node []), (17, .node []), (19, .node [])]
theorem tree17482 : Closed state17482 := by
  apply closeTree state17482 [] cert17482
  · simp
  · decide
def state17509 := stateFrom [17, 4, 3, 0] 5369249802 538124304
def cert17509 : SearchTree := .node [(7, .node []), (18, .node [])]
theorem tree17509 : Closed state17509 := by
  apply closeTree state17509 [] cert17509
  · simp
  · decide
def state17526 := stateFrom [19, 4, 3, 0] 5368905738 537706512
def cert17526 : SearchTree := .node [(21, .node [])]
theorem tree17526 : Closed state17526 := by
  apply closeTree state17526 [] cert17526
  · simp
  · decide
def state17560 := stateFrom [31, 22, 19, 21, 4, 3, 0] 7516487694 971726448
def cert17560 : SearchTree := .node [(28, .node []), (29, .node [])]
theorem tree17560 : Closed state17560 := by
  apply closeTree state17560 [] cert17560
  · simp
  · decide
def state17566 := stateFrom [32, 22, 19, 21, 4, 3, 0] 7516487694 821787696
def cert17566 : SearchTree := .node [(14, .node []), (29, .node [])]
theorem tree17566 : Closed state17566 := by
  apply closeTree state17566 [] cert17566
  · simp
  · decide
def state17567 := stateFrom [22, 19, 21, 4, 3, 0] 7516487694 543905808
def cert17567 : SearchTree := .node [(15, .node [(12, .node []), (13, .node []), (14, .node [])]), (30, .node [(27, .node [])]), (31, .hole 0), (32, .hole 1)]
theorem tree17567 : Closed state17567 := by
  apply closeTree state17567 [state17560, state17566] cert17567
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree17560
    · exact tree17566
  · decide
def state17571 := stateFrom [19, 21, 4, 3, 0] 7516487694 539709456
def cert17571 : SearchTree := .node [(22, .hole 0)]
theorem tree17571 : Closed state17571 := by
  apply closeTree state17571 [state17567] cert17571
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree17567
  · decide
def state17584 := stateFrom [21, 4, 3, 0] 5369004042 539168784
def cert17584 : SearchTree := .node [(7, .node []), (19, .hole 0), (22, .node []), (23, .node [])]
theorem tree17584 : Closed state17584 := by
  apply closeTree state17584 [state17571] cert17584
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree17571
  · decide
def state17615 := stateFrom [32, 21, 5, 22, 4, 3, 0] 5369446410 3101990004
def cert17615 : SearchTree := .node [(15, .node []), (31, .node [])]
theorem tree17615 : Closed state17615 := by
  apply closeTree state17615 [] cert17615
  · simp
  · decide
def state17616 := stateFrom [21, 5, 22, 4, 3, 0] 5369446410 2959382580
def cert17616 : SearchTree := .node [(14, .node [(31, .node [])]), (16, .node [(13, .node []), (15, .node [])]), (30, .node []), (32, .hole 0)]
theorem tree17616 : Closed state17616 := by
  apply closeTree state17616 [state17615] cert17616
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree17615
  · decide
def state17620 := stateFrom [5, 22, 4, 3, 0] 5369446410 2957281332
def cert17620 : SearchTree := .node [(21, .hole 0)]
theorem tree17620 : Closed state17620 := by
  apply closeTree state17620 [state17616] cert17620
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree17616
  · decide
def state17646 := stateFrom [22, 4, 3, 0] 5369249802 541362192
def cert17646 : SearchTree := .node [(5, .hole 0), (21, .node [(23, .node [(16, .node [])])]), (23, .node [])]
theorem tree17646 : Closed state17646 := by
  apply closeTree state17646 [state17620] cert17646
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree17620
  · decide
def state17694 := stateFrom [23, 4, 3, 0] 5369765898 545801232
def cert17694 : SearchTree := .node [(5, .node []), (7, .node [(24, .node [])]), (10, .node []), (21, .node []), (24, .node [])]
theorem tree17694 : Closed state17694 := by
  apply closeTree state17694 [] cert17694
  · simp
  · decide
end E34C.Sorted33

namespace E34C.Sorted33
set_option maxRecDepth 10000
def state17726 := stateFrom [24, 4, 3, 0] 5370810378 554705424
def cert17726 : SearchTree := .node [(7, .node []), (14, .node []), (25, .node []), (27, .node [])]
theorem tree17726 : Closed state17726 := by
  apply closeTree state17726 [] cert17726
  · simp
  · decide
def state17751 := stateFrom [25, 4, 3, 0] 5372905482 572526864
def cert17751 : SearchTree := .node [(7, .node []), (15, .node []), (26, .node []), (31, .node [])]
theorem tree17751 : Closed state17751 := by
  apply closeTree state17751 [] cert17751
  · simp
  · decide
def state17773 := stateFrom [26, 4, 3, 0] 5377098762 608176272
def cert17773 : SearchTree := .node [(14, .node []), (25, .node []), (27, .node [])]
theorem tree17773 : Closed state17773 := by
  apply closeTree state17773 [] cert17773
  · simp
  · decide
def state17786 := stateFrom [27, 4, 3, 0] 5385486858 679478352
def cert17786 : SearchTree := .node [(28, .node [])]
theorem tree17786 : Closed state17786 := by
  apply closeTree state17786 [] cert17786
  · simp
  · decide
def state17808 := stateFrom [28, 4, 3, 0] 5402263818 822084144
def cert17808 : SearchTree := .node [(7, .node []), (29, .node []), (31, .node [])]
theorem tree17808 : Closed state17808 := by
  apply closeTree state17808 [] cert17808
  · simp
  · decide
def state17841 := stateFrom [29, 4, 3, 0] 5435818122 570425616
def cert17841 : SearchTree := .node [(5, .node []), (11, .node []), (22, .node [])]
theorem tree17841 : Closed state17841 := by
  apply closeTree state17841 [] cert17841
  · simp
  · decide
def state17871 := stateFrom [31, 4, 3, 0] 5637144618 2818572372
def cert17871 : SearchTree := .node [(7, .node []), (9, .node []), (26, .node [])]
theorem tree17871 : Closed state17871 := by
  apply closeTree state17871 [] cert17871
  · simp
  · decide
def state17872 := stateFrom [4, 3, 0] 5368709130 536870928
def cert17872 : SearchTree := .node [(6, .hole 0), (8, .hole 1), (9, .hole 2), (10, .node [(9, .node [(11, .node [])]), (11, .node []), (17, .node [])]), (11, .hole 3), (12, .node [(7, .node []), (13, .node [])]), (13, .hole 4), (14, .hole 5), (15, .hole 6), (16, .hole 7), (17, .hole 8), (19, .hole 9), (21, .hole 10), (22, .hole 11), (23, .hole 12), (24, .hole 13), (25, .hole 14), (26, .hole 15), (27, .hole 16), (28, .hole 17), (29, .hole 18), (31, .hole 19)]
theorem tree17872 : Closed state17872 := by
  apply closeTree state17872 [state17117, state17207, state17274, state17339, state17407, state17427, state17453, state17482, state17509, state17526, state17584, state17646, state17694, state17726, state17751, state17773, state17786, state17808, state17841, state17871] cert17872
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree17117
    · exact tree17207
    · exact tree17274
    · exact tree17339
    · exact tree17407
    · exact tree17427
    · exact tree17453
    · exact tree17482
    · exact tree17509
    · exact tree17526
    · exact tree17584
    · exact tree17646
    · exact tree17694
    · exact tree17726
    · exact tree17751
    · exact tree17773
    · exact tree17786
    · exact tree17808
    · exact tree17841
    · exact tree17871
  · decide
def state17938 := stateFrom [31, 8, 7, 9, 5, 3, 0] 7650410574 935333808
def cert17938 : SearchTree := .node [(25, .node [(29, .node [])]), (28, .node []), (29, .node [])]
theorem tree17938 : Closed state17938 := by
  apply closeTree state17938 [] cert17938
  · simp
  · decide
def state17939 := stateFrom [8, 7, 9, 5, 3, 0] 7650410574 922747824
def cert17939 : SearchTree := .node [(27, .node [(24, .node []), (26, .node []), (28, .node []), (29, .node [])]), (31, .hole 0)]
theorem tree17939 : Closed state17939 := by
  apply closeTree state17939 [state17938] cert17939
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree17938
  · decide
def state17949 := stateFrom [7, 9, 5, 3, 0] 3355443276 889193136
def cert17949 : SearchTree := .node [(8, .hole 0)]
theorem tree17949 : Closed state17949 := by
  apply closeTree state17949 [state17939] cert17949
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree17939
  · decide
def state17976 := stateFrom [8, 9, 5, 3, 0] 7650410574 855638832
def cert17976 : SearchTree := .node [(11, .node [(27, .node [(26, .node []), (28, .node []), (29, .node [])]), (31, .node [(28, .node []), (29, .node [])])])]
theorem tree17976 : Closed state17976 := by
  apply closeTree state17976 [] cert17976
  · simp
  · decide
def state18004 := stateFrom [9, 5, 3, 0] 3355443276 822084144
def cert18004 : SearchTree := .node [(7, .hole 0), (8, .hole 1), (11, .node []), (12, .node []), (32, .node [])]
theorem tree18004 : Closed state18004 := by
  apply closeTree state18004 [state17949, state17976] cert18004
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree17949
    · exact tree17976
  · decide
def state18058 := stateFrom [12, 10, 5, 3, 0] 3288334476 295704096
def cert18058 : SearchTree := .node []
theorem tree18058 : Closed state18058 := by
  apply closeTree state18058 [] cert18058
  · simp
  · decide
def state18067 := stateFrom [13, 10, 5, 3, 0] 3321889164 277881888
def cert18067 : SearchTree := .node []
theorem tree18067 : Closed state18067 := by
  apply closeTree state18067 [] cert18067
  · simp
  · decide
def state18072 := stateFrom [17, 10, 5, 3, 0] 3290435724 277562400
def cert18072 : SearchTree := .node []
theorem tree18072 : Closed state18072 := by
  apply closeTree state18072 [] cert18072
  · simp
  · decide
def state18076 := stateFrom [22, 10, 5, 3, 0] 3290632332 281562144
def cert18076 : SearchTree := .node []
theorem tree18076 : Closed state18076 := by
  apply closeTree state18076 [] cert18076
  · simp
  · decide
def state18080 := stateFrom [24, 10, 5, 3, 0] 3288875148 295704096
def cert18080 : SearchTree := .node []
theorem tree18080 : Closed state18080 := by
  apply closeTree state18080 [] cert18080
  · simp
  · decide
def state18084 := stateFrom [10, 5, 3, 0] 3288334476 276825120
def cert18084 : SearchTree := .node [(8, .node [(9, .node [(30, .node [])]), (11, .node []), (12, .node [])]), (9, .node [(12, .node [])]), (11, .node []), (12, .hole 0), (13, .hole 1), (17, .hole 2), (22, .hole 3), (24, .hole 4)]
theorem tree18084 : Closed state18084 := by
  apply closeTree state18084 [state18058, state18067, state18072, state18076, state18080] cert18084
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree18058
    · exact tree18067
    · exact tree18072
    · exact tree18076
    · exact tree18080
  · decide
def state18105 := stateFrom [11, 5, 3, 0] 3254780172 406849632
def cert18105 : SearchTree := .node [(9, .node []), (13, .node [])]
theorem tree18105 : Closed state18105 := by
  apply closeTree state18105 [] cert18105
  · simp
  · decide
def state18134 := stateFrom [12, 5, 3, 0] 3238003212 337645728
def cert18134 : SearchTree := .node [(8, .node []), (14, .node [])]
theorem tree18134 : Closed state18134 := by
  apply closeTree state18134 [] cert18134
  · simp
  · decide
def state18178 := stateFrom [13, 5, 3, 0] 3229615116 303046944
def cert18178 : SearchTree := .node [(7, .node []), (9, .node []), (11, .node []), (15, .node []), (16, .node []), (28, .node [])]
theorem tree18178 : Closed state18178 := by
  apply closeTree state18178 [] cert18178
  · simp
  · decide
def state18199 := stateFrom [14, 5, 3, 0] 3225421836 285753888
def cert18199 : SearchTree := .node [(8, .node []), (16, .node []), (27, .node [])]
theorem tree18199 : Closed state18199 := by
  apply closeTree state18199 [] cert18199
  · simp
  · decide
def state18220 := stateFrom [15, 5, 3, 0] 3223326732 277120032
def cert18220 : SearchTree := .node [(8, .node []), (17, .node [])]
theorem tree18220 : Closed state18220 := by
  apply closeTree state18220 [] cert18220
  · simp
  · decide
def state18244 := stateFrom [16, 5, 3, 0] 3222282252 272828448
def cert18244 : SearchTree := .node [(7, .node []), (14, .node []), (18, .node []), (25, .node []), (29, .node [])]
theorem tree18244 : Closed state18244 := by
  apply closeTree state18244 [] cert18244
  · simp
  · decide
def state18275 := stateFrom [17, 5, 3, 0] 3221766156 270733344
def cert18275 : SearchTree := .node [(8, .node []), (11, .node []), (20, .node []), (24, .node [])]
theorem tree18275 : Closed state18275 := by
  apply closeTree state18275 [] cert18275
  · simp
  · decide
def state18342 := stateFrom [21, 19, 5, 3, 0] 3221422092 271372320
def cert18342 : SearchTree := .node [(22, .node [(31, .node [(15, .node [])]), (32, .node [(15, .node [])])])]
theorem tree18342 : Closed state18342 := by
  apply closeTree state18342 [] cert18342
  · simp
  · decide
def state18354 := stateFrom [19, 5, 3, 0] 3221422092 268976160
def cert18354 : SearchTree := .node [(7, .node []), (8, .node []), (12, .node []), (18, .node [(21, .node [])]), (21, .hole 0), (22, .node [])]
theorem tree18354 : Closed state18354 := by
  apply closeTree state18354 [state18342] cert18354
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree18342
  · decide
def state18387 := stateFrom [32, 22, 21, 20, 5, 3, 0] 7516389390 956103792
def cert18387 : SearchTree := .node [(15, .node [])]
theorem tree18387 : Closed state18387 := by
  apply closeTree state18387 [] cert18387
  · simp
  · decide
end E34C.Sorted33
