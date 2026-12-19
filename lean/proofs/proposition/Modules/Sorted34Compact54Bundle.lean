import Sorted34Compact52Bundle

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state31743 := stateFrom [13, 7, 2, 0] 4840228900 404758720
def cert31743 : SearchTree := .node [(8, .node []), (9, .node []), (10, .node []), (12, .node []), (15, .node []), (18, .node []), (24, .node []), (27, .node []), (30, .hole 0)]
theorem tree31743 : Closed state31743 := by
  apply closeTree state31743 [state31741] cert31743
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree31741
  · decide
def state31786 := stateFrom [32, 19, 9, 14, 7, 2, 0] 4852814884 1254091408
def cert31786 : SearchTree := .node [(8, .node []), (20, .node [(27, .node [])]), (27, .node [])]
theorem tree31786 : Closed state31786 := by
  apply closeTree state31786 [] cert31786
  · simp
  · decide
def state31787 := stateFrom [19, 9, 14, 7, 2, 0] 4852814884 169525888
def cert31787 : SearchTree := .node [(10, .node [(8, .node []), (15, .node []), (20, .node [])]), (22, .node [(20, .node [(27, .node [])]), (27, .node [])]), (32, .hole 0)]
theorem tree31787 : Closed state31787 := by
  apply closeTree state31787 [state31786] cert31787
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree31786
  · decide
def state31797 := stateFrom [9, 14, 7, 2, 0] 4836036644 168837760
def cert31797 : SearchTree := .node [(19, .hole 0), (26, .node [])]
theorem tree31797 : Closed state31797 := by
  apply closeTree state31797 [state31787] cert31797
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree31787
  · decide
def state31833 := stateFrom [14, 7, 2, 0] 4836036644 135282816
def cert31833 : SearchTree := .node [(9, .hole 0), (16, .node []), (17, .node [(19, .node [])]), (19, .node []), (26, .node [])]
theorem tree31833 : Closed state31833 := by
  apply closeTree state31833 [state31797] cert31833
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree31797
  · decide
def state31874 := stateFrom [29, 12, 10, 15, 7, 2, 0] 6981427244 224056704
def cert31874 : SearchTree := .node [(26, .node [])]
theorem tree31874 : Closed state31874 := by
  apply closeTree state31874 [] cert31874
  · simp
  · decide
def state31877 := stateFrom [12, 10, 15, 7, 2, 0] 6981427244 222860672
def cert31877 : SearchTree := .node [(3, .node [(1, .node [])]), (21, .node [(16, .node [(26, .node [])]), (19, .node [(26, .node [])]), (26, .node [])]), (29, .hole 0)]
theorem tree31877 : Closed state31877 := by
  apply closeTree state31877 [state31874] cert31877
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree31874
  · decide
def state31892 := stateFrom [10, 15, 7, 2, 0] 6981427244 218662272
def cert31892 : SearchTree := .node [(12, .hole 0), (28, .node [(21, .node [])])]
theorem tree31892 : Closed state31892 := by
  apply closeTree state31892 [state31877] cert31892
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree31877
  · decide
def state31928 := stateFrom [15, 7, 2, 0] 4833943588 201884032
def cert31928 : SearchTree := .node [(9, .node []), (10, .hole 0), (11, .node []), (12, .node [(28, .node [])]), (17, .node []), (18, .node []), (20, .node []), (28, .node [])]
theorem tree31928 : Closed state31928 := by
  apply closeTree state31928 [state31892] cert31928
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree31892
  · decide
def state31972 := stateFrom [16, 7, 2, 0] 4832903204 168100480
def cert31972 : SearchTree := .node [(11, .node []), (12, .node []), (18, .node []), (21, .node []), (27, .node []), (30, .node [])]
theorem tree31972 : Closed state31972 := by
  apply closeTree state31972 [] cert31972
  · simp
  · decide
def state32020 := stateFrom [17, 7, 2, 0] 4832395300 151127168
def cert32020 : SearchTree := .node [(9, .node []), (11, .node []), (12, .node []), (22, .node []), (26, .node []), (28, .node [])]
theorem tree32020 : Closed state32020 := by
  apply closeTree state32020 [] cert32020
  · simp
  · decide
def state32078 := stateFrom [30, 19, 7, 2, 0] 4840359972 1481150672
def cert32078 : SearchTree := .node []
theorem tree32078 : Closed state32078 := by
  apply closeTree state32078 [] cert32078
  · simp
  · decide
def state32080 := stateFrom [19, 7, 2, 0] 4831969316 138973312
def cert32080 : SearchTree := .node [(9, .node []), (13, .node []), (16, .node []), (21, .node [(24, .node [(32, .node [(15, .node [])])])]), (24, .node []), (30, .hole 0)]
theorem tree32080 : Closed state32080 := by
  apply closeTree state32080 [state32078] cert32080
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree32078
  · decide
def state32132 := stateFrom [20, 7, 2, 0] 4832165924 137388160
def cert32132 : SearchTree := .node [(9, .node []), (12, .node []), (15, .node [(23, .node [])]), (22, .node []), (23, .node [(25, .node [])]), (25, .node [])]
theorem tree32132 : Closed state32132 := by
  apply closeTree state32132 [] cert32132
  · simp
  · decide
def state32181 := stateFrom [26, 21, 7, 2, 0] 4832395300 221275520
def cert32181 : SearchTree := .node []
theorem tree32181 : Closed state32181 := by
  apply closeTree state32181 [] cert32181
  · simp
  · decide
def state32184 := stateFrom [21, 7, 2, 0] 4832395300 137388160
def cert32184 : SearchTree := .node [(6, .node []), (9, .node [(26, .node [])]), (12, .node []), (16, .node []), (22, .node []), (23, .node []), (24, .node []), (26, .hole 0)]
theorem tree32184 : Closed state32184 := by
  apply closeTree state32184 [state32181] cert32184
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree32181
  · decide
def state32229 := stateFrom [27, 22, 7, 2, 0] 4832903204 172528256
def cert32229 : SearchTree := .node []
theorem tree32229 : Closed state32229 := by
  apply closeTree state32229 [] cert32229
  · simp
  · decide
def state32232 := stateFrom [22, 7, 2, 0] 4832903204 138973312
def cert32232 : SearchTree := .node [(9, .node []), (17, .node [(27, .node [(10, .node [(30, .node [])]), (14, .node [])])]), (21, .node []), (24, .node []), (27, .hole 0)]
theorem tree32232 : Closed state32232 := by
  apply closeTree state32232 [state32229] cert32232
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree32229
  · decide
def state32264 := stateFrom [23, 7, 2, 0] 4833943588 142936192
def cert32264 : SearchTree := .node [(9, .node []), (10, .node []), (20, .node []), (28, .node []), (33, .node [])]
theorem tree32264 : Closed state32264 := by
  apply closeTree state32264 [] cert32264
  · simp
  · decide
def state32320 := stateFrom [24, 7, 2, 0] 4836036644 151127168
def cert32320 : SearchTree := .node [(9, .node []), (10, .node []), (19, .node [(21, .node [(32, .node [])])]), (21, .node []), (26, .node []), (27, .node [])]
theorem tree32320 : Closed state32320 := by
  apply closeTree state32320 [] cert32320
  · simp
  · decide
def state32351 := stateFrom [25, 7, 2, 0] 4840228900 168100480
def cert32351 : SearchTree := .node [(12, .node []), (20, .node []), (27, .node []), (30, .node [])]
theorem tree32351 : Closed state32351 := by
  apply closeTree state32351 [] cert32351
  · simp
  · decide
end E34C.Sorted34

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state32382 := stateFrom [26, 7, 2, 0] 4848616484 201884032
def cert32382 : SearchTree := .node [(9, .node []), (16, .node []), (17, .node []), (21, .node []), (23, .node []), (28, .node [])]
theorem tree32382 : Closed state32382 := by
  apply closeTree state32382 [] cert32382
  · simp
  · decide
def state32444 := stateFrom [27, 7, 2, 0] 4865393188 135282816
def cert32444 : SearchTree := .node [(12, .node []), (16, .node [(18, .node [])]), (17, .node []), (18, .node []), (22, .node []), (23, .node []), (24, .node [])]
theorem tree32444 : Closed state32444 := by
  apply closeTree state32444 [] cert32444
  · simp
  · decide
def state32470 := stateFrom [28, 7, 2, 0] 4898947364 404758720
def cert32470 : SearchTree := .node [(12, .node []), (18, .node []), (23, .node []), (25, .node []), (33, .node [])]
theorem tree32470 : Closed state32470 := by
  apply closeTree state32470 [] cert32470
  · simp
  · decide
def state32503 := stateFrom [30, 7, 2, 0] 5100273764 1216350352
def cert32503 : SearchTree := .node [(1, .node []), (12, .node []), (13, .node []), (24, .node []), (25, .node [])]
theorem tree32503 : Closed state32503 := by
  apply closeTree state32503 [] cert32503
  · simp
  · decide
def state32566 := stateFrom [8, 31, 7, 2, 0] 13430163494 2634024392
def cert32566 : SearchTree := .node []
theorem tree32566 : Closed state32566 := by
  apply closeTree state32566 [] cert32566
  · simp
  · decide
def state32581 := stateFrom [9, 31, 7, 2, 0] 4836036644 2332034696
def cert32581 : SearchTree := .node [(26, .node [])]
theorem tree32581 : Closed state32581 := by
  apply closeTree state32581 [] cert32581
  · simp
  · decide
def state32600 := stateFrom [12, 31, 7, 2, 0] 4832395300 2302678152
def cert32600 : SearchTree := .node [(26, .node [(19, .node [])])]
theorem tree32600 : Closed state32600 := by
  apply closeTree state32600 [] cert32600
  · simp
  · decide
def state32633 := stateFrom [15, 31, 7, 2, 0] 4899275044 2301142152
def cert32633 : SearchTree := .node [(23, .node [(8, .node [(24, .node [])]), (16, .node [])]), (33, .node [(8, .node [(24, .node [])])])]
theorem tree32633 : Closed state32633 := by
  apply closeTree state32633 [] cert32633
  · simp
  · decide
def state32638 := stateFrom [16, 31, 7, 2, 0] 4865950244 2299872392
def cert32638 : SearchTree := .node []
theorem tree32638 : Closed state32638 := by
  apply closeTree state32638 [] cert32638
  · simp
  · decide
def state32658 := stateFrom [18, 31, 7, 2, 0] 4842334244 2298807432
def cert32658 : SearchTree := .node [(20, .node [(11, .node []), (21, .node [])])]
theorem tree32658 : Closed state32658 := by
  apply closeTree state32658 [] cert32658
  · simp
  · decide
def state32665 := stateFrom [19, 31, 7, 2, 0] 4836036644 2299167880
def cert32665 : SearchTree := .node []
theorem tree32665 : Closed state32665 := by
  apply closeTree state32665 [] cert32665
  · simp
  · decide
def state32678 := stateFrom [20, 31, 7, 2, 0] 4842334244 2299872392
def cert32678 : SearchTree := .node [(33, .node [(21, .node [])])]
theorem tree32678 : Closed state32678 := by
  apply closeTree state32678 [] cert32678
  · simp
  · decide
def state32683 := stateFrom [22, 31, 7, 2, 0] 4865950244 2303743112
def cert32683 : SearchTree := .node []
theorem tree32683 : Closed state32683 := by
  apply closeTree state32683 [] cert32683
  · simp
  · decide
def state32686 := stateFrom [23, 31, 7, 2, 0] 4899275044 2308975752
def cert32686 : SearchTree := .node []
theorem tree32686 : Closed state32686 := by
  apply closeTree state32686 [] cert32686
  · simp
  · decide
def state32689 := stateFrom [26, 31, 7, 2, 0] 4832395300 2365588872
def cert32689 : SearchTree := .node []
theorem tree32689 : Closed state32689 := by
  apply closeTree state32689 [] cert32689
  · simp
  · decide
def state32691 := stateFrom [30, 31, 7, 2, 0] 13430163494 3640657112
def cert32691 : SearchTree := .node []
theorem tree32691 : Closed state32691 := by
  apply closeTree state32691 [] cert32691
  · simp
  · decide
def state32692 := stateFrom [33, 31, 7, 2, 0] 4898947364 10888414346
def cert32692 : SearchTree := .node []
theorem tree32692 : Closed state32692 := by
  apply closeTree state32692 [] cert32692
  · simp
  · decide
def state32693 := stateFrom [31, 7, 2, 0] 4831838244 2298479752
def cert32693 : SearchTree := .node [(1, .node [(3, .node [(28, .node [(22, .node []), (23, .node []), (24, .node [])])])]), (3, .node []), (6, .node []), (8, .hole 0), (9, .hole 1), (12, .hole 2), (15, .hole 3), (16, .hole 4), (18, .hole 5), (19, .hole 6), (20, .hole 7), (22, .hole 8), (23, .hole 9), (26, .hole 10), (30, .hole 11), (33, .hole 12)]
theorem tree32693 : Closed state32693 := by
  apply closeTree state32693 [state32566, state32581, state32600, state32633, state32638, state32658, state32665, state32678, state32683, state32686, state32689, state32691, state32692] cert32693
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree32566
    · exact tree32581
    · exact tree32600
    · exact tree32633
    · exact tree32638
    · exact tree32658
    · exact tree32665
    · exact tree32678
    · exact tree32683
    · exact tree32686
    · exact tree32689
    · exact tree32691
    · exact tree32692
  · decide
def state32752 := stateFrom [33, 7, 2, 0] 6979321900 8791261570
def cert32752 : SearchTree := .node [(1, .node []), (9, .node []), (10, .node []), (12, .node []), (20, .node []), (28, .node []), (30, .node [])]
theorem tree32752 : Closed state32752 := by
  apply closeTree state32752 [] cert32752
  · simp
  · decide
def state32753 := stateFrom [7, 2, 0] 4831838244 134217856
def cert32753 : SearchTree := .node [(8, .hole 0), (10, .node [(9, .node []), (11, .node []), (12, .node []), (15, .node []), (18, .node []), (33, .node [])]), (11, .hole 1), (13, .hole 2), (14, .hole 3), (15, .hole 4), (16, .hole 5), (17, .hole 6), (19, .hole 7), (20, .hole 8), (21, .hole 9), (22, .hole 10), (23, .hole 11), (24, .hole 12), (25, .hole 13), (26, .hole 14), (27, .hole 15), (28, .hole 16), (30, .hole 17), (31, .hole 18), (33, .hole 19)]
theorem tree32753 : Closed state32753 := by
  apply closeTree state32753 [state31587, state31690, state31743, state31833, state31928, state31972, state32020, state32080, state32132, state32184, state32232, state32264, state32320, state32351, state32382, state32444, state32470, state32503, state32693, state32752] cert32753
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree31587
    · exact tree31690
    · exact tree31743
    · exact tree31833
    · exact tree31928
    · exact tree31972
    · exact tree32020
    · exact tree32080
    · exact tree32132
    · exact tree32184
    · exact tree32232
    · exact tree32264
    · exact tree32320
    · exact tree32351
    · exact tree32382
    · exact tree32444
    · exact tree32470
    · exact tree32503
    · exact tree32693
    · exact tree32752
  · decide
def state32825 := stateFrom [11, 8, 2, 0] 4596957764 2222983432
def cert32825 : SearchTree := .node [(7, .node []), (10, .node []), (17, .node []), (20, .node []), (33, .node [])]
theorem tree32825 : Closed state32825 := by
  apply closeTree state32825 [] cert32825
  · simp
  · decide
def state32859 := stateFrom [12, 8, 2, 0] 4580181060 1145049360
def cert32859 : SearchTree := .node [(9, .node []), (14, .node []), (18, .node []), (27, .node [])]
theorem tree32859 : Closed state32859 := by
  apply closeTree state32859 [] cert32859
  · simp
  · decide
def state32897 := stateFrom [13, 8, 2, 0] 4571793476 606085408
def cert32897 : SearchTree := .node [(7, .node []), (10, .node []), (14, .node []), (19, .node []), (24, .node []), (31, .node [])]
theorem tree32897 : Closed state32897 := by
  apply closeTree state32897 [] cert32897
  · simp
  · decide
def state32949 := stateFrom [15, 8, 2, 0] 4565508164 201884032
def cert32949 : SearchTree := .node [(9, .node []), (10, .node []), (14, .node []), (17, .node []), (19, .node []), (29, .node [])]
theorem tree32949 : Closed state32949 := by
  apply closeTree state32949 [] cert32949
  · simp
  · decide
def state33011 := stateFrom [16, 8, 2, 0] 4564467780 67436800
def cert33011 : SearchTree := .node [(10, .node [(12, .node [])]), (12, .node []), (13, .node []), (15, .node []), (18, .node []), (19, .node []), (29, .node [])]
theorem tree33011 : Closed state33011 := by
  apply closeTree state33011 [] cert33011
  · simp
  · decide
def state33047 := stateFrom [17, 8, 2, 0] 4563959876 100795136
def cert33047 : SearchTree := .node [(10, .node []), (11, .node []), (14, .node []), (23, .node []), (27, .node [])]
theorem tree33047 : Closed state33047 := by
  apply closeTree state33047 [] cert33047
  · simp
  · decide
def state33085 := stateFrom [19, 8, 2, 0] 4563533892 76056832
def cert33085 : SearchTree := .node [(10, .node []), (13, .node []), (14, .node []), (15, .node []), (25, .node []), (33, .node [])]
theorem tree33085 : Closed state33085 := by
  apply closeTree state33085 [] cert33085
  · simp
  · decide
end E34C.Sorted34
