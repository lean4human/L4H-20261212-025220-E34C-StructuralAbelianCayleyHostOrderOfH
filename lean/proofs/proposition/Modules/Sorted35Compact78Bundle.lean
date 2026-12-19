import Sorted35Compact76Bundle

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state44416 := stateFrom [32, 12, 8, 10, 5, 7, 0] 15300821148 18451840290
def cert44416 : SearchTree := .node [(29, .node [(34, .node [])]), (30, .node []), (34, .node [])]
theorem tree44416 : Closed state44416 := by
  apply closeTree state44416 [] cert44416
  · simp
  · decide
def state44417 := stateFrom [12, 8, 10, 5, 7, 0] 15300821148 18429777186
def cert44417 : SearchTree := .node [(28, .node [(21, .node [])]), (31, .node [(24, .node []), (27, .node []), (29, .node []), (34, .node [])]), (32, .hole 0)]
theorem tree44417 : Closed state44417 := by
  apply closeTree state44417 [state44416] cert44417
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree44416
  · decide
def state44428 := stateFrom [8, 10, 5, 7, 0] 13153337484 18421384482
def cert44428 : SearchTree := .node [(12, .hole 0)]
theorem tree44428 : Closed state44428 := by
  apply closeTree state44428 [state44417] cert44428
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree44417
  · decide
def state44471 := stateFrom [12, 10, 5, 7, 0] 13153337484 1115690016
def cert44471 : SearchTree := .node [(13, .node [(1, .node [])]), (19, .node [])]
theorem tree44471 : Closed state44471 := by
  apply closeTree state44471 [] cert44471
  · simp
  · decide
def state44491 := stateFrom [19, 10, 5, 7, 0] 13222560396 1116279840
def cert44491 : SearchTree := .node []
theorem tree44491 : Closed state44491 := by
  apply closeTree state44491 [] cert44491
  · simp
  · decide
def state44497 := stateFrom [24, 10, 5, 7, 0] 13156040844 1124469792
def cert44497 : SearchTree := .node []
theorem tree44497 : Closed state44497 := by
  apply closeTree state44497 [] cert44497
  · simp
  · decide
def state44501 := stateFrom [25, 10, 5, 7, 0] 13154418828 1107690528
def cert44501 : SearchTree := .node []
theorem tree44501 : Closed state44501 := by
  apply closeTree state44501 [] cert44501
  · simp
  · decide
def state44504 := stateFrom [31, 10, 5, 7, 0] 13222560396 3271560240
def cert44504 : SearchTree := .node []
theorem tree44504 : Closed state44504 := by
  apply closeTree state44504 [] cert44504
  · simp
  · decide
def state44506 := stateFrom [10, 5, 7, 0] 13153337484 1107297312
def cert44506 : SearchTree := .node [(1, .node [(8, .node [])]), (8, .hole 0), (11, .node [(12, .node [(32, .node [(31, .node [])])])]), (12, .hole 1), (13, .node []), (17, .node []), (19, .hole 2), (24, .hole 3), (25, .hole 4), (31, .hole 5)]
theorem tree44506 : Closed state44506 := by
  apply closeTree state44506 [state44428, state44471, state44491, state44497, state44501, state44504] cert44506
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree44428
    · exact tree44471
    · exact tree44491
    · exact tree44497
    · exact tree44501
    · exact tree44504
  · decide
def state44562 := stateFrom [32, 11, 5, 7, 0] 11142185364 5955914856
def cert44562 : SearchTree := .node []
theorem tree44562 : Closed state44562 := by
  apply closeTree state44562 [] cert44562
  · simp
  · decide
def state44563 := stateFrom [11, 5, 7, 0] 11005853844 1627392096
def cert44563 : SearchTree := .node [(1, .node []), (8, .node [(15, .node [])]), (12, .node []), (13, .node []), (15, .node []), (18, .node []), (19, .node []), (32, .hole 0)]
theorem tree44563 : Closed state44563 := by
  apply closeTree state44563 [state44562] cert44563
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree44562
  · decide
def state44607 := stateFrom [11, 13, 5, 7, 0] 9395241156 3376425264
def cert44607 : SearchTree := .node [(12, .node [(2, .node [(30, .node []), (31, .node [])]), (28, .node [(21, .node []), (27, .node [])]), (29, .node [])])]
theorem tree44607 : Closed state44607 := by
  apply closeTree state44607 [] cert44607
  · simp
  · decide
def state44635 := stateFrom [13, 5, 7, 0] 9395241156 1212162336
def cert44635 : SearchTree := .node [(3, .node []), (11, .hole 0), (12, .node []), (19, .node [(34, .node [])]), (34, .node [])]
theorem tree44635 : Closed state44635 := by
  apply closeTree state44635 [state44607] cert44635
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree44607
  · decide
def state44678 := stateFrom [24, 16, 3, 14, 5, 7, 0] 8879351940 7754172216
def cert44678 : SearchTree := .node [(26, .node [])]
theorem tree44678 : Closed state44678 := by
  apply closeTree state44678 [] cert44678
  · simp
  · decide
def state44681 := stateFrom [16, 3, 14, 5, 7, 0] 8879351940 7586005560
def cert44681 : SearchTree := .node [(2, .node [(15, .node []), (26, .node [])]), (11, .node []), (13, .node [(26, .node [])]), (22, .node [(15, .node [])]), (24, .hole 0)]
theorem tree44681 : Closed state44681 := by
  apply closeTree state44681 [state44678] cert44681
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree44678
  · decide
def state44714 := stateFrom [24, 27, 3, 14, 5, 7, 0] 8879351940 7755253560
def cert44714 : SearchTree := .node [(26, .node [])]
theorem tree44714 : Closed state44714 := by
  apply closeTree state44714 [] cert44714
  · simp
  · decide
def state44716 := stateFrom [27, 3, 14, 5, 7, 0] 8879351940 7720715064
def cert44716 : SearchTree := .node [(2, .node [(15, .node []), (26, .node [])]), (11, .node []), (13, .node [(26, .node [])]), (22, .node [(15, .node [])]), (24, .hole 0)]
theorem tree44716 : Closed state44716 := by
  apply closeTree state44716 [state44714] cert44716
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree44714
  · decide
def state44719 := stateFrom [3, 14, 5, 7, 0] 8875149444 7585415736
def cert44719 : SearchTree := .node [(16, .hole 0), (27, .hole 1)]
theorem tree44719 : Closed state44719 := by
  apply closeTree state44719 [state44681, state44716] cert44719
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree44681
    · exact tree44716
  · decide
def state44790 := stateFrom [28, 13, 12, 14, 5, 7, 0] 26172457350 1694102112
def cert44790 : SearchTree := .node [(29, .node [])]
theorem tree44790 : Closed state44790 := by
  apply closeTree state44790 [] cert44790
  · simp
  · decide
def state44792 := stateFrom [13, 12, 14, 5, 7, 0] 26172457350 1692430944
def cert44792 : SearchTree := .node [(1, .node [(29, .node [])]), (2, .node [(29, .node []), (30, .node [])]), (27, .node [(26, .node [])]), (28, .hole 0)]
theorem tree44792 : Closed state44792 := by
  apply closeTree state44792 [state44790] cert44792
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree44790
  · decide
def state44817 := stateFrom [12, 14, 5, 7, 0] 8858370180 1151357472
def cert44817 : SearchTree := .node [(13, .hole 0), (16, .node [(4, .node [(32, .node [])])])]
theorem tree44817 : Closed state44817 := by
  apply closeTree state44817 [state44792] cert44817
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree44792
  · decide
def state44830 := stateFrom [15, 14, 5, 7, 0] 26071794822 1278264096
def cert44830 : SearchTree := .node []
theorem tree44830 : Closed state44830 := by
  apply closeTree state44830 [] cert44830
  · simp
  · decide
def state44865 := stateFrom [24, 27, 16, 14, 5, 7, 0] 8879351940 5607769896
def cert44865 : SearchTree := .node [(26, .node [])]
theorem tree44865 : Closed state44865 := by
  apply closeTree state44865 [] cert44865
  · simp
  · decide
def state44868 := stateFrom [27, 16, 14, 5, 7, 0] 8879351940 1278853920
def cert44868 : SearchTree := .node [(2, .node [(15, .node []), (26, .node [])]), (11, .node []), (13, .node [(26, .node [])]), (22, .node [(15, .node [])]), (24, .hole 0)]
theorem tree44868 : Closed state44868 := by
  apply closeTree state44868 [state44865] cert44868
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree44865
  · decide
def state44870 := stateFrom [16, 14, 5, 7, 0] 8875149444 1143554592
def cert44870 : SearchTree := .node [(27, .hole 0)]
theorem tree44870 : Closed state44870 := by
  apply closeTree state44870 [state44868] cert44870
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree44868
  · decide
def state44875 := stateFrom [17, 14, 5, 7, 0] 13161730188 1176913440
def cert44875 : SearchTree := .node []
theorem tree44875 : Closed state44875 := by
  apply closeTree state44875 [] cert44875
  · simp
  · decide
def state44879 := stateFrom [18, 14, 5, 7, 0] 11010056340 1160137248
def cert44879 : SearchTree := .node []
theorem tree44879 : Closed state44879 := by
  apply closeTree state44879 [] cert44879
  · simp
  · decide
def state44887 := stateFrom [21, 14, 5, 7, 0] 8858960004 1142964768
def cert44887 : SearchTree := .node []
theorem tree44887 : Closed state44887 := by
  apply closeTree state44887 [] cert44887
  · simp
  · decide
def state44892 := stateFrom [24, 14, 5, 7, 0] 8892515460 1160137248
def cert44892 : SearchTree := .node []
theorem tree44892 : Closed state44892 := by
  apply closeTree state44892 [] cert44892
  · simp
  · decide
def state44894 := stateFrom [25, 14, 5, 7, 0] 8876230788 1176913440
def cert44894 : SearchTree := .node []
theorem tree44894 : Closed state44894 := by
  apply closeTree state44894 [] cert44894
  · simp
  · decide
def state44896 := stateFrom [27, 14, 5, 7, 0] 8862572676 1278264096
def cert44896 : SearchTree := .node []
theorem tree44896 : Closed state44896 := by
  apply closeTree state44896 [] cert44896
  · simp
  · decide
def state44898 := stateFrom [29, 14, 5, 7, 0] 8876230788 1684038240
def cert44898 : SearchTree := .node []
theorem tree44898 : Closed state44898 := by
  apply closeTree state44898 [] cert44898
  · simp
  · decide
def state44900 := stateFrom [30, 14, 5, 7, 0] 8892515460 1151357472
def cert44900 : SearchTree := .node []
theorem tree44900 : Closed state44900 := by
  apply closeTree state44900 [] cert44900
  · simp
  · decide
def state44902 := stateFrom [34, 14, 5, 7, 0] 9396322500 18457051938
def cert44902 : SearchTree := .node []
theorem tree44902 : Closed state44902 := by
  apply closeTree state44902 [] cert44902
  · simp
  · decide
def state44903 := stateFrom [14, 5, 7, 0] 8858370180 1142964768
def cert44903 : SearchTree := .node [(1, .node []), (3, .hole 0), (4, .node []), (8, .node [(11, .node [(32, .node [])])]), (11, .node [(12, .node [])]), (12, .hole 1), (13, .node []), (15, .hole 2), (16, .hole 3), (17, .hole 4), (18, .hole 5), (21, .hole 6), (24, .hole 7), (25, .hole 8), (27, .hole 9), (29, .hole 10), (30, .hole 11), (34, .hole 12)]
theorem tree44903 : Closed state44903 := by
  apply closeTree state44903 [state44719, state44817, state44830, state44870, state44875, state44879, state44887, state44892, state44894, state44896, state44898, state44900, state44902] cert44903
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree44719
    · exact tree44817
    · exact tree44830
    · exact tree44870
    · exact tree44875
    · exact tree44879
    · exact tree44887
    · exact tree44892
    · exact tree44894
    · exact tree44896
    · exact tree44898
    · exact tree44900
    · exact tree44902
  · decide
def state44966 := stateFrom [24, 15, 5, 7, 0] 9060287364 1125551136
def cert44966 : SearchTree := .node []
theorem tree44966 : Closed state44966 := by
  apply closeTree state44966 [] cert44966
  · simp
  · decide
def state44970 := stateFrom [32, 15, 5, 7, 0] 8992981380 5403345960
def cert44970 : SearchTree := .node []
theorem tree44970 : Closed state44970 := by
  apply closeTree state44970 [] cert44970
  · simp
  · decide
end E34C.Sorted35

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state44971 := stateFrom [15, 5, 7, 0] 8992588164 1108378656
def cert44971 : SearchTree := .node [(1, .node []), (3, .node []), (12, .node []), (13, .node []), (17, .node []), (19, .node []), (22, .node []), (23, .node []), (24, .hole 0), (32, .hole 1)]
theorem tree44971 : Closed state44971 := by
  apply closeTree state44971 [state44966, state44970] cert44971
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree44966
    · exact tree44970
  · decide
def state45020 := stateFrom [31, 3, 16, 5, 7, 0] 8930763396 7533561912
def cert45020 : SearchTree := .node [(2, .node []), (13, .node [])]
theorem tree45020 : Closed state45020 := by
  apply closeTree state45020 [] cert45020
  · simp
  · decide
def state45021 := stateFrom [3, 16, 5, 7, 0] 8929682052 7533561912
def cert45021 : SearchTree := .node [(18, .node [(2, .node [(24, .node [])]), (13, .node [])]), (25, .node [(13, .node [(11, .node [])])]), (31, .hole 0)]
theorem tree45021 : Closed state45021 := by
  apply closeTree state45021 [state45020] cert45021
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree45020
  · decide
def state45073 := stateFrom [18, 16, 5, 7, 0] 8929682052 1091504160
def cert45073 : SearchTree := .node [(25, .node [(13, .node [])]), (31, .node [(2, .node []), (13, .node []), (15, .node []), (26, .node [(4, .node [])])])]
theorem tree45073 : Closed state45073 := by
  apply closeTree state45073 [] cert45073
  · simp
  · decide
def state45091 := stateFrom [16, 5, 7, 0] 8925479556 1091110944
def cert45091 : SearchTree := .node [(3, .hole 0), (12, .node []), (18, .hole 1), (19, .node []), (23, .node []), (25, .node []), (30, .node []), (31, .node [])]
theorem tree45091 : Closed state45091 := by
  apply closeTree state45091 [state45021, state45073] cert45091
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree45021
    · exact tree45073
  · decide
def state45124 := stateFrom [17, 5, 7, 0] 8891925636 1082527776
def cert45124 : SearchTree := .node [(3, .node []), (15, .node []), (19, .node []), (27, .node []), (30, .node []), (31, .node [])]
theorem tree45124 : Closed state45124 := by
  apply closeTree state45124 [] cert45124
  · simp
  · decide
def state45161 := stateFrom [12, 18, 5, 7, 0] 9412020420 1086730272
def cert45161 : SearchTree := .node []
theorem tree45161 : Closed state45161 := by
  apply closeTree state45161 [] cert45161
  · simp
  · decide
def state45166 := stateFrom [16, 18, 5, 7, 0] 8875149444 1146036768
def cert45166 : SearchTree := .node []
theorem tree45166 : Closed state45166 := by
  apply closeTree state45166 [] cert45166
  · simp
  · decide
def state45183 := stateFrom [25, 18, 5, 7, 0] 8876230788 1111893024
def cert45183 : SearchTree := .node [(29, .node [])]
theorem tree45183 : Closed state45183 := by
  apply closeTree state45183 [] cert45183
  · simp
  · decide
def state45185 := stateFrom [29, 18, 5, 7, 0] 8875149444 1615208544
def cert45185 : SearchTree := .node []
theorem tree45185 : Closed state45185 := by
  apply closeTree state45185 [] cert45185
  · simp
  · decide
def state45188 := stateFrom [18, 5, 7, 0] 8875149444 1078337568
def cert45188 : SearchTree := .node [(3, .node [(29, .node [(2, .node [(13, .node [])]), (24, .node [(13, .node [])]), (26, .node [(17, .node [])])])]), (12, .hole 0), (16, .hole 1), (25, .hole 2), (29, .hole 3)]
theorem tree45188 : Closed state45188 := by
  apply closeTree state45188 [state45161, state45166, state45183, state45185] cert45188
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree45161
    · exact tree45166
    · exact tree45183
    · exact tree45185
  · decide
def state45269 := stateFrom [16, 20, 5, 7, 0] 11026835604 1142522400
def cert45269 : SearchTree := .node [(27, .node [(2, .node [(26, .node [])])])]
theorem tree45269 : Closed state45269 := by
  apply closeTree state45269 [] cert45269
  · simp
  · decide
def state45303 := stateFrom [26, 27, 18, 20, 5, 7, 0] 8929682052 18945657186
def cert45303 : SearchTree := .node [(4, .node []), (17, .node []), (19, .node []), (24, .node [])]
theorem tree45303 : Closed state45303 := by
  apply closeTree state45303 [] cert45303
  · simp
  · decide
def state45313 := stateFrom [27, 18, 20, 5, 7, 0] 8929682052 1226213664
def cert45313 : SearchTree := .node [(2, .node [(4, .node [(24, .node [])]), (15, .node []), (24, .node [])]), (26, .hole 0), (28, .node [(21, .node [])])]
theorem tree45313 : Closed state45313 := by
  apply closeTree state45313 [state45303] cert45313
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree45303
  · decide
def state45316 := stateFrom [18, 20, 5, 7, 0] 8862572676 1091995680
def cert45316 : SearchTree := .node [(27, .hole 0)]
theorem tree45316 : Closed state45316 := by
  apply closeTree state45316 [state45313] cert45316
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree45313
  · decide
def state45335 := stateFrom [27, 20, 5, 7, 0] 8862572676 1209041184
def cert45335 : SearchTree := .node [(34, .node [])]
theorem tree45335 : Closed state45335 := by
  apply closeTree state45335 [] cert45335
  · simp
  · decide
def state45337 := stateFrom [30, 20, 5, 7, 0] 8896128132 1083215904
def cert45337 : SearchTree := .node []
theorem tree45337 : Closed state45337 := by
  apply closeTree state45337 [] cert45337
  · simp
  · decide
def state45339 := stateFrom [34, 20, 5, 7, 0] 9401557188 18388910370
def cert45339 : SearchTree := .node []
theorem tree45339 : Closed state45339 := by
  apply closeTree state45339 [] cert45339
  · simp
  · decide
def state45340 := stateFrom [20, 5, 7, 0] 8862572676 1074823200
def cert45340 : SearchTree := .node [(3, .node [(27, .node [(11, .node [])])]), (11, .node [(18, .node [])]), (12, .node []), (16, .hole 0), (18, .hole 1), (19, .node []), (26, .node []), (27, .hole 2), (30, .hole 3), (34, .hole 4)]
theorem tree45340 : Closed state45340 := by
  apply closeTree state45340 [state45269, state45316, state45335, state45337, state45339] cert45340
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree45269
    · exact tree45316
    · exact tree45335
    · exact tree45337
    · exact tree45339
  · decide
def state45384 := stateFrom [22, 5, 7, 0] 8859451524 1078337568
def cert45384 : SearchTree := .node [(3, .node []), (12, .node []), (21, .node []), (24, .node []), (25, .node []), (29, .node []), (30, .node []), (31, .node [])]
theorem tree45384 : Closed state45384 := by
  apply closeTree state45384 [] cert45384
  · simp
  · decide
def state45425 := stateFrom [23, 5, 7, 0] 8858960004 1082527776
def cert45425 : SearchTree := .node [(4, .node []), (12, .node []), (21, .node []), (24, .node []), (30, .node []), (32, .node [])]
theorem tree45425 : Closed state45425 := by
  apply closeTree state45425 [] cert45425
  · simp
  · decide
def state45479 := stateFrom [18, 31, 22, 24, 5, 7, 0] 8925872772 3780749424
def cert45479 : SearchTree := .node [(11, .node [(27, .node [])]), (27, .node [])]
theorem tree45479 : Closed state45479 := by
  apply closeTree state45479 [] cert45479
  · simp
  · decide
def state45484 := stateFrom [31, 22, 24, 5, 7, 0] 8925872772 3243878448
def cert45484 : SearchTree := .node [(2, .node [(11, .node [(30, .node [])]), (19, .node []), (30, .node [])]), (18, .hole 0)]
theorem tree45484 : Closed state45484 := by
  apply closeTree state45484 [state45479] cert45484
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree45479
  · decide
def state45486 := stateFrom [22, 24, 5, 7, 0] 8858763396 1096394784
def cert45486 : SearchTree := .node [(31, .hole 0)]
theorem tree45486 : Closed state45486 := by
  apply closeTree state45486 [state45484] cert45486
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree45484
  · decide
def state45504 := stateFrom [24, 5, 7, 0] 8858763396 1091110944
def cert45504 : SearchTree := .node [(3, .node [(26, .node [(2, .node [(16, .node [])])])]), (15, .node []), (22, .hole 0), (23, .node []), (26, .node []), (31, .node [])]
theorem tree45504 : Closed state45504 := by
  apply closeTree state45504 [state45486] cert45504
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree45486
  · decide
def state45561 := stateFrom [29, 25, 5, 7, 0] 11023026324 1649452128
def cert45561 : SearchTree := .node []
theorem tree45561 : Closed state45561 := by
  apply closeTree state45561 [] cert45561
  · simp
  · decide
def state45563 := stateFrom [32, 25, 5, 7, 0] 8992981380 5403345960
def cert45563 : SearchTree := .node []
theorem tree45563 : Closed state45563 := by
  apply closeTree state45563 [] cert45563
  · simp
  · decide
end E34C.Sorted35
