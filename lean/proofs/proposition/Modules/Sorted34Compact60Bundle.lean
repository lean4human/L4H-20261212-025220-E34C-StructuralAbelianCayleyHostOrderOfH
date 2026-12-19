import Sorted34Compact58Bundle

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state35872 := stateFrom [19, 11, 2, 0] 4328653316 76056832
def cert35872 : SearchTree := .node [(1, .node []), (5, .node []), (10, .hole 0), (12, .node []), (13, .node [(15, .node [])]), (15, .node []), (18, .node [(20, .node [])]), (20, .hole 1), (21, .hole 2), (28, .hole 3), (29, .hole 4)]
theorem tree35872 : Closed state35872 := by
  apply closeTree state35872 [state35803, state35856, state35861, state35866, state35869] cert35872
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree35803
    · exact tree35856
    · exact tree35861
    · exact tree35866
    · exact tree35869
  · decide
def state35925 := stateFrom [21, 11, 2, 0] 4329079300 27274240
def cert35925 : SearchTree := .node [(6, .node []), (12, .node []), (13, .node [(30, .node [])]), (23, .node []), (28, .node []), (30, .node [])]
theorem tree35925 : Closed state35925 := by
  apply closeTree state35925 [] cert35925
  · simp
  · decide
def state35989 := stateFrom [13, 22, 11, 2, 0] 4329587204 14694400
def cert35989 : SearchTree := .node [(31, .node [(7, .node [(23, .node [])]), (14, .node [(30, .node [])]), (32, .node [(7, .node []), (23, .node [])])])]
theorem tree35989 : Closed state35989 := by
  apply closeTree state35989 [] cert35989
  · simp
  · decide
def state36011 := stateFrom [31, 22, 11, 2, 0] 4329587204 2696943656
def cert36011 : SearchTree := .node []
theorem tree36011 : Closed state36011 := by
  apply closeTree state36011 [] cert36011
  · simp
  · decide
def state36012 := stateFrom [22, 11, 2, 0] 4329587204 12589056
def cert36012 : SearchTree := .node [(5, .node []), (6, .node [(13, .node [])]), (8, .node []), (13, .hole 0), (15, .node []), (18, .node []), (19, .node []), (24, .node []), (31, .hole 1)]
theorem tree36012 : Closed state36012 := by
  apply closeTree state36012 [state35989, state36011] cert36012
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree35989
    · exact tree36011
  · decide
def state36057 := stateFrom [23, 11, 2, 0] 4330627588 12589056
def cert36057 : SearchTree := .node [(10, .node []), (14, .node []), (17, .node []), (19, .node []), (24, .node [])]
theorem tree36057 : Closed state36057 := by
  apply closeTree state36057 [] cert36057
  · simp
  · decide
def state36090 := stateFrom [24, 11, 2, 0] 4332720644 27274240
def cert36090 : SearchTree := .node [(15, .node []), (20, .node []), (23, .node []), (26, .node []), (28, .node []), (33, .node [])]
theorem tree36090 : Closed state36090 := by
  apply closeTree state36090 [] cert36090
  · simp
  · decide
def state36120 := stateFrom [26, 11, 2, 0] 4345300484 76056832
def cert36120 : SearchTree := .node [(1, .node []), (16, .node []), (28, .node [])]
theorem tree36120 : Closed state36120 := by
  apply closeTree state36120 [] cert36120
  · simp
  · decide
def state36194 := stateFrom [13, 27, 11, 2, 0] 4329587204 145041536
def cert36194 : SearchTree := .node []
theorem tree36194 : Closed state36194 := by
  apply closeTree state36194 [] cert36194
  · simp
  · decide
def state36203 := stateFrom [19, 27, 11, 2, 0] 4395631364 143624320
def cert36203 : SearchTree := .node []
theorem tree36203 : Closed state36203 := by
  apply closeTree state36203 [] cert36203
  · simp
  · decide
def state36209 := stateFrom [28, 27, 11, 2, 0] 12918587910 478480832
def cert36209 : SearchTree := .node []
theorem tree36209 : Closed state36209 := by
  apply closeTree state36209 [] cert36209
  · simp
  · decide
def state36212 := stateFrom [31, 27, 11, 2, 0] 5403329044 2827290792
def cert36212 : SearchTree := .node []
theorem tree36212 : Closed state36212 := by
  apply closeTree state36212 [] cert36212
  · simp
  · decide
def state36214 := stateFrom [27, 11, 2, 0] 4328522244 142936192
def cert36214 : SearchTree := .node [(1, .node [(3, .node [(8, .node [(16, .node [])])])]), (3, .node []), (6, .node []), (7, .node []), (10, .node []), (13, .hole 0), (19, .hole 1), (28, .hole 2), (31, .hole 3)]
theorem tree36214 : Closed state36214 := by
  apply closeTree state36214 [state36194, state36203, state36209, state36212] cert36214
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree36194
    · exact tree36203
    · exact tree36209
    · exact tree36212
  · decide
def state36262 := stateFrom [7, 28, 11, 2, 0] 5471478548 948046048
def cert36262 : SearchTree := .node []
theorem tree36262 : Closed state36262 := by
  apply closeTree state36262 [] cert36262
  · simp
  · decide
def state36266 := stateFrom [12, 28, 11, 2, 0] 12985893638 297933888
def cert36266 : SearchTree := .node []
theorem tree36266 : Closed state36266 := by
  apply closeTree state36266 [] cert36266
  · simp
  · decide
def state36273 := stateFrom [13, 28, 11, 2, 0] 4396188420 279062592
def cert36273 : SearchTree := .node []
theorem tree36273 : Closed state36273 := by
  apply closeTree state36273 [] cert36273
  · simp
  · decide
def state36287 := stateFrom [18, 28, 11, 2, 0] 4546627460 277284928
def cert36287 : SearchTree := .node [(20, .node [])]
theorem tree36287 : Closed state36287 := by
  apply closeTree state36287 [] cert36287
  · simp
  · decide
def state36309 := stateFrom [19, 28, 11, 2, 0] 4395631364 277514304
def cert36309 : SearchTree := .node [(20, .node [(8, .node [(7, .node [])]), (25, .node [(24, .node [])])])]
theorem tree36309 : Closed state36309 := by
  apply closeTree state36309 [] cert36309
  · simp
  · decide
def state36315 := stateFrom [20, 28, 11, 2, 0] 4395631364 278349888
def cert36315 : SearchTree := .node []
theorem tree36315 : Closed state36315 := by
  apply closeTree state36315 [] cert36315
  · simp
  · decide
def state36318 := stateFrom [24, 28, 11, 2, 0] 5471478548 297933888
def cert36318 : SearchTree := .node []
theorem tree36318 : Closed state36318 := by
  apply closeTree state36318 [] cert36318
  · simp
  · decide
def state36320 := stateFrom [29, 28, 11, 2, 0] 12985893638 948046048
def cert36320 : SearchTree := .node []
theorem tree36320 : Closed state36320 := by
  apply closeTree state36320 [] cert36320
  · simp
  · decide
def state36321 := stateFrom [30, 28, 11, 2, 0] 4396188420 1350699088
def cert36321 : SearchTree := .node []
theorem tree36321 : Closed state36321 := by
  apply closeTree state36321 [] cert36321
  · simp
  · decide
def state36323 := stateFrom [28, 11, 2, 0] 4395631364 276957248
def cert36323 : SearchTree := .node [(1, .node [(3, .node [])]), (3, .node [(19, .node [(8, .node [(24, .node [])]), (25, .node [(7, .node [])])])]), (7, .hole 0), (12, .hole 1), (13, .hole 2), (18, .hole 3), (19, .hole 4), (20, .hole 5), (24, .hole 6), (29, .hole 7), (30, .hole 8)]
theorem tree36323 : Closed state36323 := by
  apply closeTree state36323 [state36262, state36266, state36273, state36287, state36309, state36315, state36318, state36320, state36321] cert36323
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree36262
    · exact tree36266
    · exact tree36273
    · exact tree36287
    · exact tree36309
    · exact tree36315
    · exact tree36318
    · exact tree36320
    · exact tree36321
  · decide
def state36360 := stateFrom [29, 11, 2, 0] 4462740100 545589280
def cert36360 : SearchTree := .node [(3, .node []), (15, .node []), (20, .node []), (28, .node []), (31, .node [])]
theorem tree36360 : Closed state36360 := by
  apply closeTree state36360 [] cert36360
  · simp
  · decide
def state36400 := stateFrom [30, 11, 2, 0] 4596957764 1082689552
def cert36400 : SearchTree := .node [(5, .node []), (13, .node []), (17, .node []), (21, .node []), (24, .node [])]
theorem tree36400 : Closed state36400 := by
  apply closeTree state36400 [] cert36400
  · simp
  · decide
def state36444 := stateFrom [31, 11, 2, 0] 4865393188 2156939272
def cert36444 : SearchTree := .node [(6, .node [(13, .node [(25, .node [(23, .node [])])])]), (13, .node []), (18, .node [])]
theorem tree36444 : Closed state36444 := by
  apply closeTree state36444 [] cert36444
  · simp
  · decide
def state36491 := stateFrom [33, 11, 2, 0] 6476005900 8602523650
def cert36491 : SearchTree := .node [(1, .node []), (8, .node []), (13, .node []), (24, .node []), (30, .node [])]
theorem tree36491 : Closed state36491 := by
  apply closeTree state36491 [] cert36491
  · simp
  · decide
def state36492 := stateFrom [11, 2, 0] 4328522244 8390656
def cert36492 : SearchTree := .node [(12, .node [(3, .node []), (20, .node []), (21, .node []), (28, .node [])]), (14, .hole 0), (15, .hole 1), (16, .hole 2), (17, .hole 3), (19, .hole 4), (21, .hole 5), (22, .hole 6), (23, .hole 7), (24, .hole 8), (26, .hole 9), (27, .hole 10), (28, .hole 11), (29, .hole 12), (30, .hole 13), (31, .hole 14), (33, .hole 15)]
theorem tree36492 : Closed state36492 := by
  apply closeTree state36492 [state35637, state35673, state35711, state35751, state35872, state35925, state36012, state36057, state36090, state36120, state36214, state36323, state36360, state36400, state36444, state36491] cert36492
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree35637
    · exact tree35673
    · exact tree35711
    · exact tree35751
    · exact tree35872
    · exact tree35925
    · exact tree36012
    · exact tree36057
    · exact tree36090
    · exact tree36120
    · exact tree36214
    · exact tree36323
    · exact tree36360
    · exact tree36400
    · exact tree36444
    · exact tree36491
  · decide
end E34C.Sorted34

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state36568 := stateFrom [15, 12, 2, 0] 4313850884 2152239112
def cert36568 : SearchTree := .node [(1, .node []), (14, .node []), (17, .node []), (20, .node []), (25, .node []), (28, .node []), (33, .node [])]
theorem tree36568 : Closed state36568 := by
  apply closeTree state36568 [] cert36568
  · simp
  · decide
def state36616 := stateFrom [17, 12, 2, 0] 4312302596 541200416
def cert36616 : SearchTree := .node [(14, .node []), (27, .node []), (31, .node [])]
theorem tree36616 : Closed state36616 := by
  apply closeTree state36616 [] cert36616
  · simp
  · decide
def state36673 := stateFrom [29, 19, 12, 2, 0] 4311876612 675844256
def cert36673 : SearchTree := .node []
theorem tree36673 : Closed state36673 := by
  apply closeTree state36673 [] cert36673
  · simp
  · decide
def state36676 := stateFrom [19, 12, 2, 0] 4311876612 138973312
def cert36676 : SearchTree := .node [(9, .node [(14, .node [])]), (11, .node []), (14, .node []), (20, .node []), (21, .node []), (22, .node []), (28, .node []), (29, .hole 0)]
theorem tree36676 : Closed state36676 := by
  apply closeTree state36676 [state36673] cert36676
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree36673
  · decide
def state36704 := stateFrom [20, 12, 2, 0] 4312073220 72372480
def cert36704 : SearchTree := .node [(14, .node []), (22, .node []), (30, .node []), (33, .node [])]
theorem tree36704 : Closed state36704 := by
  apply closeTree state36704 [] cert36704
  · simp
  · decide
def state36737 := stateFrom [21, 12, 2, 0] 4312302596 39858688
def cert36737 : SearchTree := .node [(11, .node []), (14, .node [(31, .node [])]), (22, .node []), (29, .node []), (31, .node [])]
theorem tree36737 : Closed state36737 := by
  apply closeTree state36737 [] cert36737
  · simp
  · decide
def state36796 := stateFrom [27, 23, 12, 2, 0] 5388149780 180361856
def cert36796 : SearchTree := .node []
theorem tree36796 : Closed state36796 := by
  apply closeTree state36796 [] cert36796
  · simp
  · decide
def state36799 := stateFrom [28, 23, 12, 2, 0] 4851049508 348133696
def cert36799 : SearchTree := .node []
theorem tree36799 : Closed state36799 := by
  apply closeTree state36799 [] cert36799
  · simp
  · decide
def state36803 := stateFrom [33, 23, 12, 2, 0] 4313850884 10750007306
def cert36803 : SearchTree := .node []
theorem tree36803 : Closed state36803 := by
  apply closeTree state36803 [] cert36803
  · simp
  · decide
def state36804 := stateFrom [23, 12, 2, 0] 4313850884 12589056
def cert36804 : SearchTree := .node [(8, .node []), (14, .node []), (22, .node []), (25, .node [(33, .node [(24, .node [(3, .node []), (11, .node [])])])]), (27, .hole 0), (28, .hole 1), (33, .hole 2)]
theorem tree36804 : Closed state36804 := by
  apply closeTree state36804 [state36796, state36799, state36803] cert36804
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree36796
    · exact tree36799
    · exact tree36803
  · decide
def state36860 := stateFrom [25, 12, 2, 0] 4320136196 39858688
def cert36860 : SearchTree := .node [(1, .node []), (14, .node [(15, .node [])]), (15, .node []), (22, .node []), (27, .node [])]
theorem tree36860 : Closed state36860 := by
  apply closeTree state36860 [] cert36860
  · simp
  · decide
def state36935 := stateFrom [16, 26, 12, 2, 0] 5385487380 72700160
def cert36935 : SearchTree := .node [(22, .node [])]
theorem tree36935 : Closed state36935 := by
  apply closeTree state36935 [] cert36935
  · simp
  · decide
def state36946 := stateFrom [22, 26, 12, 2, 0] 5385487380 72372480
def cert36946 : SearchTree := .node []
theorem tree36946 : Closed state36946 := by
  apply closeTree state36946 [] cert36946
  · simp
  · decide
def state36950 := stateFrom [25, 26, 12, 2, 0] 12903785478 114318080
def cert36950 : SearchTree := .node []
theorem tree36950 : Closed state36950 := by
  apply closeTree state36950 [] cert36950
  · simp
  · decide
def state36954 := stateFrom [28, 26, 12, 2, 0] 4312073220 340808000
def cert36954 : SearchTree := .node []
theorem tree36954 : Closed state36954 := by
  apply closeTree state36954 [] cert36954
  · simp
  · decide
def state36955 := stateFrom [29, 26, 12, 2, 0] 6459360268 743461280
def cert36955 : SearchTree := .node []
theorem tree36955 : Closed state36955 := by
  apply closeTree state36955 [] cert36955
  · simp
  · decide
def state36957 := stateFrom [26, 12, 2, 0] 4311745540 72372480
def cert36957 : SearchTree := .node [(1, .node [(3, .node [])]), (3, .node []), (5, .node []), (8, .node []), (9, .node []), (15, .node []), (16, .hole 0), (19, .node []), (22, .hole 1), (25, .hole 2), (28, .hole 3), (29, .hole 4)]
theorem tree36957 : Closed state36957 := by
  apply closeTree state36957 [state36935, state36946, state36950, state36954, state36955] cert36957
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree36935
    · exact tree36946
    · exact tree36950
    · exact tree36954
    · exact tree36955
  · decide
def state36987 := stateFrom [27, 12, 2, 0] 4345300484 138973312
def cert36987 : SearchTree := .node [(3, .node []), (17, .node []), (22, .node []), (29, .node [])]
theorem tree36987 : Closed state36987 := by
  apply closeTree state36987 [] cert36987
  · simp
  · decide
def state37012 := stateFrom [28, 12, 2, 0] 4378854660 272961600
def cert37012 : SearchTree := .node [(3, .node []), (11, .node []), (20, .node [])]
theorem tree37012 : Closed state37012 := by
  apply closeTree state37012 [] cert37012
  · simp
  · decide
def state37083 := stateFrom [31, 29, 12, 2, 0] 4446520452 2688684072
def cert37083 : SearchTree := .node []
theorem tree37083 : Closed state37083 := by
  apply closeTree state37083 [] cert37083
  · simp
  · decide
def state37085 := stateFrom [29, 12, 2, 0] 4445963396 541200416
def cert37085 : SearchTree := .node [(5, .node [(19, .node [(24, .node [])])]), (14, .node []), (19, .node [(22, .node [(7, .node [])])]), (22, .node []), (31, .hole 0)]
theorem tree37085 : Closed state37085 := by
  apply closeTree state37085 [state37083] cert37085
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree37083
  · decide
def state37121 := stateFrom [30, 12, 2, 0] 4580181060 1078267920
def cert37121 : SearchTree := .node [(20, .node [(22, .node [])]), (22, .node [])]
theorem tree37121 : Closed state37121 := by
  apply closeTree state37121 [] cert37121
  · simp
  · decide
def state37148 := stateFrom [31, 12, 2, 0] 4848616484 2152239112
def cert37148 : SearchTree := .node [(14, .node []), (17, .node []), (22, .node []), (33, .node [])]
theorem tree37148 : Closed state37148 := by
  apply closeTree state37148 [] cert37148
  · simp
  · decide
def state37186 := stateFrom [33, 12, 2, 0] 6459229196 8596238338
def cert37186 : SearchTree := .node [(1, .node []), (9, .node []), (15, .node []), (22, .node []), (30, .node [])]
theorem tree37186 : Closed state37186 := by
  apply closeTree state37186 [] cert37186
  · simp
  · decide
def state37187 := stateFrom [12, 2, 0] 4311745540 4198400
def cert37187 : SearchTree := .node [(13, .node [(3, .node []), (15, .node []), (22, .node [])]), (15, .hole 0), (16, .node [(18, .node []), (31, .node [])]), (17, .hole 1), (19, .hole 2), (20, .hole 3), (21, .hole 4), (23, .hole 5), (25, .hole 6), (26, .hole 7), (27, .hole 8), (28, .hole 9), (29, .hole 10), (30, .hole 11), (31, .hole 12), (33, .hole 13)]
theorem tree37187 : Closed state37187 := by
  apply closeTree state37187 [state36568, state36616, state36676, state36704, state36737, state36804, state36860, state36957, state36987, state37012, state37085, state37121, state37148, state37186] cert37187
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree36568
    · exact tree36616
    · exact tree36676
    · exact tree36704
    · exact tree36737
    · exact tree36804
    · exact tree36860
    · exact tree36957
    · exact tree36987
    · exact tree37012
    · exact tree37085
    · exact tree37121
    · exact tree37148
    · exact tree37186
  · decide
def state37241 := stateFrom [16, 13, 2, 0] 4304422916 2149916680
def cert37241 : SearchTree := .node [(15, .node []), (18, .node []), (24, .node []), (27, .node []), (30, .node []), (33, .node [])]
theorem tree37241 : Closed state37241 := by
  apply closeTree state37241 [] cert37241
  · simp
  · decide
def state37335 := stateFrom [33, 19, 13, 2, 0] 4304553988 11008516170
def cert37335 : SearchTree := .node []
theorem tree37335 : Closed state37335 := by
  apply closeTree state37335 [] cert37335
  · simp
  · decide
def state37336 := stateFrom [19, 13, 2, 0] 4303489028 271097920
def cert37336 : SearchTree := .node [(8, .node []), (15, .node []), (16, .node []), (21, .node [(30, .node [])]), (22, .node []), (24, .node []), (30, .node []), (33, .hole 0)]
theorem tree37336 : Closed state37336 := by
  apply closeTree state37336 [state37335] cert37336
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree37335
  · decide
end E34C.Sorted34
