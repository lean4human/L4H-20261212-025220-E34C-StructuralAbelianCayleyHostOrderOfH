import Sorted35Compact32Bundle

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state19254 := stateFrom [21, 10, 14, 3, 26, 13, 1, 0] 17238596610 16584270780
def cert19254 : SearchTree := .node []
theorem tree19254 : Closed state19254 := by
  apply closeTree state19254 [] cert19254
  · simp
  · decide
def state19256 := stateFrom [22, 10, 14, 3, 26, 13, 1, 0] 17238596610 15509054364
def cert19256 : SearchTree := .node []
theorem tree19256 : Closed state19256 := by
  apply closeTree state19256 [] cert19256
  · simp
  · decide
def state19258 := stateFrom [33, 10, 14, 3, 26, 13, 1, 0] 17238596610 16449659580
def cert19258 : SearchTree := .node []
theorem tree19258 : Closed state19258 := by
  apply closeTree state19258 [] cert19258
  · simp
  · decide
def state19259 := stateFrom [10, 14, 3, 26, 13, 1, 0] 17238596610 15374836380
def cert19259 : SearchTree := .node [(9, .node [(22, .node [(32, .node [])])]), (20, .node [(22, .node [(32, .node [])]), (33, .node [(32, .node [])])]), (21, .hole 0), (22, .hole 1), (33, .hole 2)]
theorem tree19259 : Closed state19259 := by
  apply closeTree state19259 [state19254, state19256, state19258] cert19259
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree19254
    · exact tree19256
    · exact tree19258
  · decide
def state19278 := stateFrom [14, 3, 26, 13, 1, 0] 17238596610 12958327308
def cert19278 : SearchTree := .node [(10, .hole 0), (34, .node [(9, .node [(22, .node [(21, .node [(32, .node [])]), (32, .node [])])]), (22, .node []), (33, .node [])])]
theorem tree19278 : Closed state19278 := by
  apply closeTree state19278 [state19259] cert19278
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree19259
  · decide
def state19297 := stateFrom [3, 26, 13, 1, 0] 17221817346 12956213772
def cert19297 : SearchTree := .node [(14, .hole 0), (27, .node [(10, .node [])])]
theorem tree19297 : Closed state19297 := by
  apply closeTree state19297 [state19278] cert19297
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree19278
  · decide
def state19327 := stateFrom [15, 14, 26, 13, 1, 0] 25828531206 74506752
def cert19327 : SearchTree := .node [(10, .node [(9, .node [(22, .node [])]), (21, .node []), (22, .node [])]), (33, .node [(21, .node []), (22, .node [])])]
theorem tree19327 : Closed state19327 := by
  apply closeTree state19327 [] cert19327
  · simp
  · decide
def state19341 := stateFrom [14, 26, 13, 1, 0] 17221817346 73425408
def cert19341 : SearchTree := .node [(15, .hole 0), (16, .node [])]
theorem tree19341 : Closed state19341 := by
  apply closeTree state19341 [state19327] cert19341
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree19327
  · decide
def state19375 := stateFrom [26, 13, 1, 0] 17221817346 71311872
def cert19375 : SearchTree := .node [(3, .hole 0), (14, .hole 1), (15, .node []), (16, .node []), (20, .node []), (27, .node []), (28, .node [])]
theorem tree19375 : Closed state19375 := by
  apply closeTree state19375 [state19297, state19341] cert19375
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree19297
    · exact tree19341
  · decide
def state19433 := stateFrom [27, 13, 1, 0] 17255371266 140534016
def cert19433 : SearchTree := .node [(3, .node [(4, .node [(34, .node [])])]), (4, .node []), (15, .node []), (18, .node []), (22, .node []), (25, .node [])]
theorem tree19433 : Closed state19433 := by
  apply closeTree state19433 [] cert19433
  · simp
  · decide
def state19464 := stateFrom [28, 13, 1, 0] 17322479874 273719424
def cert19464 : SearchTree := .node [(3, .node []), (5, .node []), (17, .node []), (29, .node [])]
theorem tree19464 : Closed state19464 := by
  apply closeTree state19464 [] cert19464
  · simp
  · decide
def state19510 := stateFrom [29, 13, 1, 0] 17456697474 541663296
def cert19510 : SearchTree := .node [(6, .node [(30, .node [])]), (14, .node []), (18, .node []), (21, .node []), (30, .node [])]
theorem tree19510 : Closed state19510 := by
  apply closeTree state19510 [] cert19510
  · simp
  · decide
def state19532 := stateFrom [30, 13, 1, 0] 17725132866 1078337568
def cert19532 : SearchTree := .node [(14, .node []), (19, .node [])]
theorem tree19532 : Closed state19532 := by
  apply closeTree state19532 [] cert19532
  · simp
  · decide
def state19594 := stateFrom [23, 25, 19, 31, 13, 1, 0] 18798874722 10927156500
def cert19594 : SearchTree := .node [(11, .node [(22, .node []), (28, .node [])]), (17, .node [(28, .node [])]), (22, .node []), (28, .node [])]
theorem tree19594 : Closed state19594 := by
  apply closeTree state19594 [] cert19594
  · simp
  · decide
def state19614 := stateFrom [34, 25, 19, 31, 13, 1, 0] 18798874722 15158210076
def cert19614 : SearchTree := .node [(11, .node []), (27, .node []), (28, .node []), (33, .node [])]
theorem tree19614 : Closed state19614 := by
  apply closeTree state19614 [] cert19614
  · simp
  · decide
def state19615 := stateFrom [25, 19, 31, 13, 1, 0] 18798874722 2203003920
def cert19615 : SearchTree := .node [(5, .node [(11, .node []), (17, .node []), (33, .node [])]), (23, .hole 0), (29, .node [(17, .node [(28, .node [])]), (28, .node [])]), (34, .hole 1)]
theorem tree19615 : Closed state19615 := by
  apply closeTree state19615 [state19594, state19614] cert19615
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree19594
    · exact tree19614
  · decide
def state19617 := stateFrom [19, 31, 13, 1, 0] 18798874722 2152669200
def cert19617 : SearchTree := .node [(25, .hole 0)]
theorem tree19617 : Closed state19617 := by
  apply closeTree state19617 [state19615] cert19617
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree19615
  · decide
def state19623 := stateFrom [22, 31, 13, 1, 0] 18329113122 2154192912
def cert19623 : SearchTree := .node []
theorem tree19623 : Closed state19623 := by
  apply closeTree state19623 [] cert19623
  · simp
  · decide
def state19626 := stateFrom [25, 31, 13, 1, 0] 18798874722 2202414096
def cert19626 : SearchTree := .node []
theorem tree19626 : Closed state19626 := by
  apply closeTree state19626 [] cert19626
  · simp
  · decide
def state19629 := stateFrom [32, 31, 13, 1, 0] 18262593570 6447046680
def cert19629 : SearchTree := .node []
theorem tree19629 : Closed state19629 := by
  apply closeTree state19629 [] cert19629
  · simp
  · decide
def state19630 := stateFrom [31, 13, 1, 0] 18262003746 2152079376
def cert19630 : SearchTree := .node [(8, .node [(19, .node [(11, .node [(17, .node [])]), (23, .node [(17, .node [])]), (29, .node [(17, .node [])])])]), (19, .hole 0), (22, .hole 1), (25, .hole 2), (32, .hole 3)]
theorem tree19630 : Closed state19630 := by
  apply closeTree state19630 [state19617, state19623, state19626, state19629] cert19630
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree19617
    · exact tree19623
    · exact tree19626
    · exact tree19629
  · decide
def state19677 := stateFrom [33, 32, 13, 1, 0] 19336826898 12889694220
def cert19677 : SearchTree := .node []
theorem tree19677 : Closed state19677 := by
  apply closeTree state19677 [] cert19677
  · simp
  · decide
def state19678 := stateFrom [32, 13, 1, 0] 19335745554 4299759624
def cert19678 : SearchTree := .node [(9, .node []), (14, .node []), (15, .node []), (17, .node []), (20, .node []), (21, .node []), (25, .node []), (28, .node []), (33, .hole 0)]
theorem tree19678 : Closed state19678 := by
  apply closeTree state19678 [state19677] cert19678
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree19677
  · decide
def state19708 := stateFrom [33, 13, 1, 0] 21483229194 8595218436
def cert19708 : SearchTree := .node [(10, .node []), (14, .node []), (16, .node []), (22, .node []), (25, .node []), (27, .node []), (30, .node [])]
theorem tree19708 : Closed state19708 := by
  apply closeTree state19708 [] cert19708
  · simp
  · decide
def state19709 := stateFrom [13, 1, 0] 17188261890 4202496
def cert19709 : SearchTree := .node [(15, .hole 0), (16, .hole 1), (17, .hole 2), (19, .hole 3), (20, .node [(9, .node []), (14, .node []), (21, .node []), (25, .node []), (31, .node []), (32, .node [])]), (21, .hole 4), (22, .hole 5), (24, .hole 6), (26, .hole 7), (27, .hole 8), (28, .hole 9), (29, .hole 10), (30, .hole 11), (31, .hole 12), (32, .hole 13), (33, .hole 14)]
theorem tree19709 : Closed state19709 := by
  apply closeTree state19709 [state18627, state18666, state18736, state18802, state18879, state18920, state19238, state19375, state19433, state19464, state19510, state19532, state19630, state19678, state19708] cert19709
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree18627
    · exact tree18666
    · exact tree18736
    · exact tree18802
    · exact tree18879
    · exact tree18920
    · exact tree19238
    · exact tree19375
    · exact tree19433
    · exact tree19464
    · exact tree19510
    · exact tree19532
    · exact tree19630
    · exact tree19678
    · exact tree19708
  · decide
def state19745 := stateFrom [29, 16, 14, 1, 0] 17185153026 9397944516
def cert19745 : SearchTree := .node []
theorem tree19745 : Closed state19745 := by
  apply closeTree state19745 [] cert19745
  · simp
  · decide
def state19746 := stateFrom [31, 16, 14, 1, 0] 17185546242 11813863476
def cert19746 : SearchTree := .node []
theorem tree19746 : Closed state19746 := by
  apply closeTree state19746 [] cert19746
  · simp
  · decide
end E34C.Sorted35

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state19747 := stateFrom [16, 14, 1, 0] 17185153026 8592637956
def cert19747 : SearchTree := .node [(3, .node [(27, .node [(11, .node []), (22, .node [(33, .node [])]), (24, .node [])])]), (17, .node []), (27, .node []), (29, .hole 0), (31, .hole 1)]
theorem tree19747 : Closed state19747 := by
  apply closeTree state19747 [state19745, state19746] cert19747
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree19745
    · exact tree19746
  · decide
def state19832 := stateFrom [22, 32, 31, 19, 14, 1, 0] 17192857602 7753779000
def cert19832 : SearchTree := .node [(4, .node []), (5, .node [(21, .node [])]), (21, .node [])]
theorem tree19832 : Closed state19832 := by
  apply closeTree state19832 [] cert19832
  · simp
  · decide
def state19837 := stateFrom [32, 31, 19, 14, 1, 0] 17192857602 7518896184
def cert19837 : SearchTree := .node [(12, .node [(11, .node [(25, .node [])]), (25, .node []), (29, .node [])]), (22, .hole 0)]
theorem tree19837 : Closed state19837 := by
  apply closeTree state19837 [state19832] cert19837
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree19832
  · decide
def state19838 := stateFrom [31, 19, 14, 1, 0] 17192857602 3223928880
def cert19838 : SearchTree := .node [(32, .hole 0)]
theorem tree19838 : Closed state19838 := by
  apply closeTree state19838 [state19837] cert19838
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree19837
  · decide
def state19840 := stateFrom [19, 14, 1, 0] 17184464898 1076445216
def cert19840 : SearchTree := .node [(6, .node [(32, .node [])]), (15, .node []), (16, .node []), (20, .node []), (31, .hole 0), (32, .node [])]
theorem tree19840 : Closed state19840 := by
  apply closeTree state19840 [state19838] cert19840
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree19838
  · decide
def state19875 := stateFrom [20, 14, 1, 0] 17184661506 540065856
def cert19875 : SearchTree := .node [(4, .node []), (15, .node []), (21, .node []), (27, .node []), (33, .node [])]
theorem tree19875 : Closed state19875 := by
  apply closeTree state19875 [] cert19875
  · simp
  · decide
def state19921 := stateFrom [21, 14, 1, 0] 17185153026 270549120
def cert19921 : SearchTree := .node [(6, .node []), (8, .node []), (27, .node []), (29, .node [])]
theorem tree19921 : Closed state19921 := by
  apply closeTree state19921 [] cert19921
  · simp
  · decide
def state20002 := stateFrom [27, 10, 23, 14, 1, 0] 19331948562 245389056
def cert20002 : SearchTree := .node [(4, .node [(8, .node []), (21, .node [])]), (17, .node [(30, .node [])]), (30, .node [(12, .node [])])]
theorem tree20002 : Closed state20002 := by
  apply closeTree state20002 [] cert20002
  · simp
  · decide
def state20004 := stateFrom [10, 23, 14, 1, 0] 19331555346 111171072
def cert20004 : SearchTree := .node [(15, .node []), (18, .node [(4, .node []), (30, .node [])]), (27, .hole 0)]
theorem tree20004 : Closed state20004 := by
  apply closeTree state20004 [state20002] cert20004
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree20002
  · decide
def state20034 := stateFrom [17, 23, 14, 1, 0] 22015909962 78598656
def cert20034 : SearchTree := .node []
theorem tree20034 : Closed state20034 := by
  apply closeTree state20034 [] cert20034
  · simp
  · decide
def state20058 := stateFrom [19, 18, 23, 14, 1, 0] 20405297202 78598656
def cert20058 : SearchTree := .node [(4, .node [(3, .node []), (8, .node []), (26, .node [])]), (30, .node [(25, .node []), (26, .node []), (29, .node [])])]
theorem tree20058 : Closed state20058 := by
  apply closeTree state20058 [] cert20058
  · simp
  · decide
def state20063 := stateFrom [18, 23, 14, 1, 0] 20405297202 78008832
def cert20063 : SearchTree := .node [(19, .hole 0)]
theorem tree20063 : Closed state20063 := by
  apply closeTree state20063 [state20058] cert20063
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree20058
  · decide
def state20067 := stateFrom [19, 23, 14, 1, 0] 20405297202 78598656
def cert20067 : SearchTree := .node []
theorem tree20067 : Closed state20067 := by
  apply closeTree state20067 [] cert20067
  · simp
  · decide
def state20072 := stateFrom [20, 23, 14, 1, 0] 22015909962 79286784
def cert20072 : SearchTree := .node []
theorem tree20072 : Closed state20072 := by
  apply closeTree state20072 [] cert20072
  · simp
  · decide
def state20076 := stateFrom [21, 23, 14, 1, 0] 26042441862 78696960
def cert20076 : SearchTree := .node []
theorem tree20076 : Closed state20076 := by
  apply closeTree state20076 [] cert20076
  · simp
  · decide
def state20079 := stateFrom [24, 23, 14, 1, 0] 17217627138 94394880
def cert20079 : SearchTree := .node []
theorem tree20079 : Closed state20079 := by
  apply closeTree state20079 [] cert20079
  · simp
  · decide
def state20082 := stateFrom [27, 23, 14, 1, 0] 19331555346 211833600
def cert20082 : SearchTree := .node []
theorem tree20082 : Closed state20082 := by
  apply closeTree state20082 [] cert20082
  · simp
  · decide
def state20084 := stateFrom [30, 23, 14, 1, 0] 17453097090 1688228448
def cert20084 : SearchTree := .node []
theorem tree20084 : Closed state20084 := by
  apply closeTree state20084 [] cert20084
  · simp
  · decide
def state20085 := stateFrom [31, 23, 14, 1, 0] 17318682882 3298841136
def cert20085 : SearchTree := .node []
theorem tree20085 : Closed state20085 := by
  apply closeTree state20085 [] cert20085
  · simp
  · decide
def state20086 := stateFrom [33, 23, 14, 1, 0] 17218216962 12962517516
def cert20086 : SearchTree := .node []
theorem tree20086 : Closed state20086 := by
  apply closeTree state20086 [] cert20086
  · simp
  · decide
def state20087 := stateFrom [23, 14, 1, 0] 17184071682 77615616
def cert20087 : SearchTree := .node [(3, .node []), (4, .node []), (6, .node [(10, .node [])]), (8, .node []), (10, .hole 0), (15, .node [(19, .node [])]), (16, .node []), (17, .hole 1), (18, .hole 2), (19, .hole 3), (20, .hole 4), (21, .hole 5), (24, .hole 6), (27, .hole 7), (30, .hole 8), (31, .hole 9), (33, .hole 10)]
theorem tree20087 : Closed state20087 := by
  apply closeTree state20087 [state20004, state20034, state20063, state20067, state20072, state20076, state20079, state20082, state20084, state20085, state20086] cert20087
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree20004
    · exact tree20034
    · exact tree20063
    · exact tree20067
    · exact tree20072
    · exact tree20076
    · exact tree20079
    · exact tree20082
    · exact tree20084
    · exact tree20085
    · exact tree20086
  · decide
def state20136 := stateFrom [24, 14, 1, 0] 17192464386 52448256
def cert20136 : SearchTree := .node [(11, .node []), (15, .node []), (19, .node []), (26, .node [(27, .node [])]), (27, .node [])]
theorem tree20136 : Closed state20136 := by
  apply closeTree state20136 [] cert20136
  · simp
  · decide
def state20169 := stateFrom [34, 15, 4, 26, 14, 1, 0] 17234406402 16319632188
def cert20169 : SearchTree := .node [(9, .node []), (21, .node [(33, .node [])]), (33, .node [])]
theorem tree20169 : Closed state20169 := by
  apply closeTree state20169 [] cert20169
  · simp
  · decide
def state20170 := stateFrom [15, 4, 26, 14, 1, 0] 17234406402 6521147928
def cert20170 : SearchTree := .node [(10, .node [(21, .node [])]), (22, .node [(21, .node [(33, .node [])]), (32, .node []), (33, .node [])]), (34, .hole 0)]
theorem tree20170 : Closed state20170 := by
  apply closeTree state20170 [state20169] cert20170
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree20169
  · decide
def state20176 := stateFrom [4, 26, 14, 1, 0] 17217627138 6520066584
def cert20176 : SearchTree := .node [(15, .hole 0)]
theorem tree20176 : Closed state20176 := by
  apply closeTree state20176 [state20170] cert20176
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree20170
  · decide
def state20231 := stateFrom [26, 14, 1, 0] 17217627138 77615616
def cert20231 : SearchTree := .node [(4, .hole 0), (15, .node [(16, .node [])]), (16, .node [(27, .node [])]), (20, .node []), (24, .node [(27, .node [])]), (27, .node [])]
theorem tree20231 : Closed state20231 := by
  apply closeTree state20231 [state20176] cert20231
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree20176
  · decide
def state20266 := stateFrom [34, 15, 6, 28, 14, 1, 0] 17385399042 10472767716
def cert20266 : SearchTree := .node [(21, .node []), (25, .node [])]
theorem tree20266 : Closed state20266 := by
  apply closeTree state20266 [] cert20266
  · simp
  · decide
def state20267 := stateFrom [15, 6, 28, 14, 1, 0] 17385399042 1882243296
def cert20267 : SearchTree := .node [(8, .node [(21, .node []), (30, .node [])]), (26, .node [(17, .node []), (18, .node []), (25, .node [])]), (34, .hole 0)]
theorem tree20267 : Closed state20267 := by
  apply closeTree state20267 [state20266] cert20267
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree20266
  · decide
def state20276 := stateFrom [6, 28, 14, 1, 0] 17318289666 1881161952
def cert20276 : SearchTree := .node [(15, .hole 0)]
theorem tree20276 : Closed state20276 := by
  apply closeTree state20276 [state20267] cert20276
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree20267
  · decide
end E34C.Sorted35
