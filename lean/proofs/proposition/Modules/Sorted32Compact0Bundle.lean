import Sorted32CompactBase

namespace E34C.Sorted32
set_option maxRecDepth 10000
def state68 := stateFrom [14, 4, 2, 1, 0] 2689602570 1342988308
def cert68 : SearchTree := .node []
theorem tree68 : Closed state68 := by
  apply closeTree state68 [] cert68
  · simp
  · decide
def state76 := stateFrom [16, 4, 2, 1, 0] 2685685770 1342406676
def cert76 : SearchTree := .node []
theorem tree76 : Closed state76 := by
  apply closeTree state76 [] cert76
  · simp
  · decide
def state81 := stateFrom [19, 4, 2, 1, 0] 2684518410 1342988308
def cert81 : SearchTree := .node []
theorem tree81 : Closed state81 := by
  apply closeTree state81 [] cert81
  · simp
  · decide
def state85 := stateFrom [20, 4, 2, 1, 0] 2684698634 1343762452
def cert85 : SearchTree := .node []
theorem tree85 : Closed state85 := by
  apply closeTree state85 [] cert85
  · simp
  · decide
def state88 := stateFrom [21, 4, 2, 1, 0] 2685050890 1345329172
def cert88 : SearchTree := .node []
theorem tree88 : Closed state88 := by
  apply closeTree state88 [] cert88
  · simp
  · decide
def state91 := stateFrom [24, 4, 2, 1, 0] 2689602570 1367343892
def cert91 : SearchTree := .node []
theorem tree91 : Closed state91 := by
  apply closeTree state91 [] cert91
  · simp
  · decide
def state94 := stateFrom [27, 4, 2, 1, 0] 2726298250 1543503988
def cert94 : SearchTree := .node []
theorem tree94 : Closed state94 := by
  apply closeTree state94 [] cert94
  · simp
  · decide
def state95 := stateFrom [28, 4, 2, 1, 0] 2768240970 1476395060
def cert95 : SearchTree := .node []
theorem tree95 : Closed state95 := by
  apply closeTree state95 [] cert95
  · simp
  · decide
def state96 := stateFrom [4, 2, 1, 0] 2684354570 1342177300
def cert96 : SearchTree := .node [(5, .node [(20, .node [(14, .node [])]), (21, .node [])]), (7, .node []), (9, .node []), (10, .node []), (13, .node []), (14, .hole 0), (16, .hole 1), (19, .hole 2), (20, .hole 3), (21, .hole 4), (24, .hole 5), (27, .hole 6), (28, .hole 7)]
theorem tree96 : Closed state96 := by
  apply closeTree state96 [state68, state76, state81, state85, state88, state91, state94, state95] cert96
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree68
    · exact tree76
    · exact tree81
    · exact tree85
    · exact tree88
    · exact tree91
    · exact tree94
    · exact tree95
  · decide
def state197 := stateFrom [24, 6, 2, 1, 0] 2286175266 1434452820
def cert197 : SearchTree := .node []
theorem tree197 : Closed state197 := by
  apply closeTree state197 [] cert197
  · simp
  · decide
def state200 := stateFrom [29, 6, 2, 1, 0] 2290090530 1946157148
def cert200 : SearchTree := .node []
theorem tree200 : Closed state200 := by
  apply closeTree state200 [] cert200
  · simp
  · decide
def state201 := stateFrom [6, 2, 1, 0] 2281701410 1409286228
def cert201 : SearchTree := .node [(7, .node [(23, .node [])]), (9, .node []), (11, .node []), (15, .node []), (20, .node []), (22, .node []), (23, .node []), (24, .hole 0), (29, .hole 1)]
theorem tree201 : Closed state201 := by
  apply closeTree state201 [state197, state200] cert201
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree197
    · exact tree200
  · decide
def state256 := stateFrom [18, 7, 2, 1, 0] 2216757314 1241956516
def cert256 : SearchTree := .node [(28, .node [(16, .node [(5, .node [])])])]
theorem tree256 : Closed state256 := by
  apply closeTree state256 [] cert256
  · simp
  · decide
def state266 := stateFrom [28, 7, 2, 1, 0] 2216691778 1509949620
def cert266 : SearchTree := .node []
theorem tree266 : Closed state266 := by
  apply closeTree state266 [] cert266
  · simp
  · decide
def state267 := stateFrom [30, 7, 2, 1, 0] 2491417170 1778385068
def cert267 : SearchTree := .node []
theorem tree267 : Closed state267 := by
  apply closeTree state267 [] cert267
  · simp
  · decide
def state268 := stateFrom [7, 2, 1, 0] 2214592578 1241514148
def cert268 : SearchTree := .node [(3, .node []), (8, .node [(21, .node [])]), (10, .node []), (13, .node []), (15, .node []), (18, .hole 0), (21, .node []), (23, .node []), (28, .hole 1), (30, .hole 2)]
theorem tree268 : Closed state268 := by
  apply closeTree state268 [state256, state266, state267] cert268
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree256
    · exact tree266
    · exact tree267
  · decide
def state335 := stateFrom [31, 27, 15, 8, 2, 1, 0] 2182623362 2106049404
def cert335 : SearchTree := .node [(6, .node [])]
theorem tree335 : Closed state335 := by
  apply closeTree state335 [] cert335
  · simp
  · decide
def state336 := stateFrom [27, 15, 8, 2, 1, 0] 2182623362 1292288356
def cert336 : SearchTree := .node [(12, .node [(24, .node [])]), (19, .node [(6, .node []), (18, .node [])]), (25, .node [(5, .node []), (6, .node [])]), (31, .hole 0)]
theorem tree336 : Closed state336 := by
  apply closeTree state336 [state335] cert336
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree335
  · decide
def state337 := stateFrom [15, 8, 2, 1, 0] 2181570690 1158070596
def cert337 : SearchTree := .node [(27, .hole 0)]
theorem tree337 : Closed state337 := by
  apply closeTree state337 [state336] cert337
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree336
  · decide
def state355 := stateFrom [8, 2, 1, 0] 2181038210 1157628228
def cert355 : SearchTree := .node [(3, .node []), (5, .node []), (9, .node [(27, .node [])]), (15, .hole 0), (18, .node []), (21, .node []), (24, .node []), (27, .node [])]
theorem tree355 : Closed state355 := by
  apply closeTree state355 [state337] cert355
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree337
  · decide
def state401 := stateFrom [15, 26, 10, 9, 2, 1, 0] 2164490498 1324117732
def cert401 : SearchTree := .node [(7, .node [(14, .node []), (30, .node [])]), (14, .node [(23, .node [])]), (23, .node [(30, .node [])]), (30, .node [])]
theorem tree401 : Closed state401 := by
  apply closeTree state401 [] cert401
  · simp
  · decide
def state423 := stateFrom [31, 26, 10, 9, 2, 1, 0] 2164490498 1860177644
def cert423 : SearchTree := .node [(7, .node [(14, .node []), (30, .node [])]), (14, .node [(23, .node [])]), (23, .node [(30, .node [])]), (30, .node [])]
theorem tree423 : Closed state423 := by
  apply closeTree state423 [] cert423
  · simp
  · decide
def state424 := stateFrom [26, 10, 9, 2, 1, 0] 2164490498 1186989764
def cert424 : SearchTree := .node [(15, .hole 0), (31, .hole 1)]
theorem tree424 : Closed state424 := by
  apply closeTree state424 [state401, state423] cert424
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree401
    · exact tree423
  · decide
def state428 := stateFrom [10, 9, 2, 1, 0] 2164261122 1119880836
def cert428 : SearchTree := .node [(26, .hole 0)]
theorem tree428 : Closed state428 := by
  apply closeTree state428 [state424] cert428
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree424
  · decide
def state446 := stateFrom [9, 2, 1, 0] 2164261122 1115685508
def cert446 : SearchTree := .node [(3, .node []), (6, .node [(10, .node [])]), (10, .hole 0), (19, .node []), (22, .node []), (26, .node [])]
theorem tree446 : Closed state446 := by
  apply closeTree state446 [state428] cert446
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree428
  · decide
def state499 := stateFrom [22, 10, 2, 1, 0] 2156925442 1096813828
def cert499 : SearchTree := .node []
theorem tree499 : Closed state499 := by
  apply closeTree state499 [] cert499
  · simp
  · decide
def state502 := stateFrom [25, 10, 2, 1, 0] 2156036610 1128269188
def cert502 : SearchTree := .node []
theorem tree502 : Closed state502 := by
  apply closeTree state502 [] cert502
  · simp
  · decide
def state503 := stateFrom [27, 10, 2, 1, 0] 2189591170 1296041316
def cert503 : SearchTree := .node []
theorem tree503 : Closed state503 := by
  apply closeTree state503 [] cert503
  · simp
  · decide
def state507 := stateFrom [10, 2, 1, 0] 2155872770 1094714628
def cert507 : SearchTree := .node [(3, .node [(19, .node [])]), (6, .node []), (11, .node [(27, .node [])]), (13, .node []), (15, .node []), (19, .node []), (22, .hole 0), (25, .hole 1), (27, .hole 2)]
theorem tree507 : Closed state507 := by
  apply closeTree state507 [state499, state502, state503] cert507
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree499
    · exact tree502
    · exact tree503
  · decide
def state563 := stateFrom [11, 2, 1, 0] 2151678978 1084230148
def cert563 : SearchTree := .node [(3, .node []), (7, .node []), (12, .node []), (14, .node []), (18, .node []), (21, .node []), (24, .node []), (26, .node [])]
theorem tree563 : Closed state563 := by
  apply closeTree state563 [] cert563
  · simp
  · decide
def state601 := stateFrom [27, 23, 7, 12, 2, 1, 0] 2283866146 1456641748
def cert601 : SearchTree := .node [(26, .node [])]
theorem tree601 : Closed state601 := by
  apply closeTree state601 [] cert601
  · simp
  · decide
def state603 := stateFrom [23, 7, 12, 2, 1, 0] 2283866146 1188042436
def cert603 : SearchTree := .node [(5, .node [(10, .node []), (26, .node [])]), (16, .node []), (21, .node [(10, .node []), (26, .node [])]), (27, .hole 0)]
theorem tree603 : Closed state603 := by
  apply closeTree state603 [state601] cert603
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree601
  · decide
def state607 := stateFrom [7, 12, 2, 1, 0] 2283800610 1179653316
def cert607 : SearchTree := .node [(23, .hole 0)]
theorem tree607 : Closed state607 := by
  apply closeTree state607 [state603] cert607
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree603
  · decide
end E34C.Sorted32

namespace E34C.Sorted32
set_option maxRecDepth 10000
def state646 := stateFrom [12, 2, 1, 0] 2149582850 1078989828
def cert646 : SearchTree := .node [(3, .node []), (7, .hole 0), (13, .node []), (18, .node [(23, .node [(16, .node [])])]), (23, .node []), (25, .node []), (28, .node [])]
theorem tree646 : Closed state646 := by
  apply closeTree state646 [state607] cert646
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree607
  · decide
def state689 := stateFrom [8, 13, 2, 1, 0] 2349863010 1126705540
def cert689 : SearchTree := .node [(14, .node [])]
theorem tree689 : Closed state689 := by
  apply closeTree state689 [] cert689
  · simp
  · decide
def state702 := stateFrom [14, 13, 2, 1, 0] 2148536322 1076652036
def cert702 : SearchTree := .node [(22, .node [])]
theorem tree702 : Closed state702 := by
  apply closeTree state702 [] cert702
  · simp
  · decide
def state712 := stateFrom [22, 13, 2, 1, 0] 2156925442 1080568836
def cert712 : SearchTree := .node []
theorem tree712 : Closed state712 := by
  apply closeTree state712 [] cert712
  · simp
  · decide
def state715 := stateFrom [25, 13, 2, 1, 0] 2156925442 1126705540
def cert715 : SearchTree := .node []
theorem tree715 : Closed state715 := by
  apply closeTree state715 [] cert715
  · simp
  · decide
def state716 := stateFrom [27, 13, 2, 1, 0] 2182369410 1277700196
def cert716 : SearchTree := .node []
theorem tree716 : Closed state716 := by
  apply closeTree state716 [] cert716
  · simp
  · decide
def state720 := stateFrom [13, 2, 1, 0] 2148536322 1076373508
def cert720 : SearchTree := .node [(3, .node [(25, .node [(9, .node []), (20, .node [(30, .node [])]), (31, .node [])])]), (5, .node []), (8, .hole 0), (14, .hole 1), (16, .node []), (22, .hole 2), (25, .hole 3), (27, .hole 4)]
theorem tree720 : Closed state720 := by
  apply closeTree state720 [state689, state702, state712, state715, state716] cert720
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree689
    · exact tree702
    · exact tree712
    · exact tree715
    · exact tree716
  · decide
def state788 := stateFrom [31, 21, 15, 14, 2, 1, 0] 2248679618 1618467852
def cert788 : SearchTree := .node [(5, .node []), (12, .node [])]
theorem tree788 : Closed state788 := by
  apply closeTree state788 [] cert788
  · simp
  · decide
def state789 := stateFrom [21, 15, 14, 2, 1, 0] 2248679618 1077336068
def cert789 : SearchTree := .node [(6, .node [(12, .node [])]), (19, .node [(12, .node []), (18, .node [])]), (25, .node [(12, .node []), (18, .node [])]), (31, .hole 0)]
theorem tree789 : Closed state789 := by
  apply closeTree state789 [state788] cert789
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree788
  · decide
def state791 := stateFrom [15, 14, 2, 1, 0] 2148016130 1075236868
def cert791 : SearchTree := .node [(21, .hole 0)]
theorem tree791 : Closed state791 := by
  apply closeTree state791 [state789] cert791
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree789
  · decide
def state799 := stateFrom [21, 14, 2, 1, 0] 2181570690 1077172228
def cert799 : SearchTree := .node []
theorem tree799 : Closed state799 := by
  apply closeTree state799 [] cert799
  · simp
  · decide
def state803 := stateFrom [24, 14, 2, 1, 0] 2152211458 1100239620
def cert803 : SearchTree := .node []
theorem tree803 : Closed state803 := by
  apply closeTree state803 [] cert803
  · simp
  · decide
def state805 := stateFrom [27, 14, 2, 1, 0] 2181570690 1276399716
def cert805 : SearchTree := .node []
theorem tree805 : Closed state805 := by
  apply closeTree state805 [] cert805
  · simp
  · decide
def state807 := stateFrom [30, 14, 2, 1, 0] 2416517138 1611943948
def cert807 : SearchTree := .node []
theorem tree807 : Closed state807 := by
  apply closeTree state807 [] cert807
  · simp
  · decide
def state808 := stateFrom [14, 2, 1, 0] 2148016130 1075073028
def cert808 : SearchTree := .node [(3, .node [(24, .node [(10, .node [(9, .node [])]), (31, .node [(9, .node [])])])]), (8, .node []), (15, .hole 0), (18, .node []), (21, .hole 1), (24, .hole 2), (27, .hole 3), (30, .hole 4)]
theorem tree808 : Closed state808 := by
  apply closeTree state808 [state791, state799, state803, state805, state807] cert808
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree791
    · exact tree799
    · exact tree803
    · exact tree805
    · exact tree807
  · decide
def state851 := stateFrom [15, 2, 1, 0] 2147762178 1074438148
def cert851 : SearchTree := .node [(3, .node []), (6, .node []), (9, .node []), (16, .node []), (20, .node []), (25, .node []), (27, .node []), (29, .node [])]
theorem tree851 : Closed state851 := by
  apply closeTree state851 [] cert851
  · simp
  · decide
def state898 := stateFrom [16, 2, 1, 0] 2147647490 1074085892
def cert898 : SearchTree := .node [(3, .node []), (9, .node []), (10, .node []), (19, .node []), (25, .node []), (26, .node [])]
theorem tree898 : Closed state898 := by
  apply closeTree state898 [] cert898
  · simp
  · decide
def state973 := stateFrom [7, 17, 2, 1, 0] 2285962274 1174569156
def cert973 : SearchTree := .node [(12, .node [(5, .node [(21, .node [])]), (10, .node [])]), (18, .node [])]
theorem tree973 : Closed state973 := by
  apply closeTree state973 [] cert973
  · simp
  · decide
def state1001 := stateFrom [23, 7, 18, 10, 17, 2, 1, 0] 2197881218 1827597932
def cert1001 : SearchTree := .node []
theorem tree1001 : Closed state1001 := by
  apply closeTree state1001 [] cert1001
  · simp
  · decide
def state1002 := stateFrom [7, 18, 10, 17, 2, 1, 0] 2197881218 1827065452
def cert1002 : SearchTree := .node [(6, .node [(15, .node []), (23, .node [(30, .node [])])]), (14, .node [(23, .node [(22, .node [])])]), (15, .node []), (23, .hole 0)]
theorem tree1002 : Closed state1002 := by
  apply closeTree state1002 [state1001] cert1002
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1001
  · decide
def state1022 := stateFrom [30, 31, 18, 10, 17, 2, 1, 0] 2197881218 1895759388
def cert1022 : SearchTree := .node []
theorem tree1022 : Closed state1022 := by
  apply closeTree state1022 [] cert1022
  · simp
  · decide
def state1023 := stateFrom [31, 18, 10, 17, 2, 1, 0] 2197881218 1626271244
def cert1023 : SearchTree := .node [(6, .node [(15, .node [(14, .node [])]), (23, .node [])]), (15, .node [(30, .node [(22, .node [])])]), (23, .node []), (30, .hole 0)]
theorem tree1023 : Closed state1023 := by
  apply closeTree state1023 [state1022] cert1023
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1022
  · decide
def state1024 := stateFrom [18, 10, 17, 2, 1, 0] 2197881218 1086768644
def cert1024 : SearchTree := .node [(7, .hole 0), (31, .hole 1)]
theorem tree1024 : Closed state1024 := by
  apply closeTree state1024 [state1002, state1023] cert1024
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree1002
    · exact tree1023
  · decide
def state1030 := stateFrom [10, 17, 2, 1, 0] 2197881218 1086490116
def cert1030 : SearchTree := .node [(18, .hole 0)]
theorem tree1030 : Closed state1030 := by
  apply closeTree state1030 [state1024] cert1030
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1024
  · decide
def state1047 := stateFrom [12, 17, 2, 1, 0] 2285962274 1077057540
def cert1047 : SearchTree := .node [(18, .node [])]
theorem tree1047 : Closed state1047 := by
  apply closeTree state1047 [] cert1047
  · simp
  · decide
def state1057 := stateFrom [14, 17, 2, 1, 0] 2685472778 1074716676
def cert1057 : SearchTree := .node []
theorem tree1057 : Closed state1057 := by
  apply closeTree state1057 [] cert1057
  · simp
  · decide
def state1086 := stateFrom [22, 23, 26, 18, 17, 2, 1, 0] 2172715778 2121719036
def cert1086 : SearchTree := .node []
theorem tree1086 : Closed state1086 := by
  apply closeTree state1086 [] cert1086
  · simp
  · decide
def state1087 := stateFrom [23, 26, 18, 17, 2, 1, 0] 2172715778 1852230892
def cert1087 : SearchTree := .node [(7, .node [(14, .node [(6, .node [])]), (22, .node [(30, .node [])])]), (14, .node []), (15, .node [(22, .node [])]), (22, .hole 0)]
theorem tree1087 : Closed state1087 := by
  apply closeTree state1087 [state1086] cert1087
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1086
  · decide
def state1104 := stateFrom [30, 31, 26, 18, 17, 2, 1, 0] 2172715778 2115956988
def cert1104 : SearchTree := .node []
theorem tree1104 : Closed state1104 := by
  apply closeTree state1104 [] cert1104
  · simp
  · decide
def state1105 := stateFrom [31, 26, 18, 17, 2, 1, 0] 2172715778 1846468844
def cert1105 : SearchTree := .node [(7, .node [(22, .node [])]), (15, .node [(22, .node [(14, .node [])]), (30, .node [(6, .node [])])]), (22, .node []), (30, .hole 0)]
theorem tree1105 : Closed state1105 := by
  apply closeTree state1105 [state1104] cert1105
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1104
  · decide
def state1106 := stateFrom [26, 18, 17, 2, 1, 0] 2172715778 1174847684
def cert1106 : SearchTree := .node [(23, .hole 0), (31, .hole 1)]
theorem tree1106 : Closed state1106 := by
  apply closeTree state1106 [state1087, state1105] cert1106
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree1087
    · exact tree1105
  · decide
def state1116 := stateFrom [18, 17, 2, 1, 0] 2147549186 1074184196
def cert1116 : SearchTree := .node [(23, .node []), (26, .hole 0), (28, .node [])]
theorem tree1116 : Closed state1116 := by
  apply closeTree state1116 [state1106] cert1116
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1106
  · decide
def state1121 := stateFrom [20, 17, 2, 1, 0] 2684698634 1075490820
def cert1121 : SearchTree := .node []
theorem tree1121 : Closed state1121 := by
  apply closeTree state1121 [] cert1121
  · simp
  · decide
def state1125 := stateFrom [21, 17, 2, 1, 0] 2416517138 1077057540
def cert1125 : SearchTree := .node []
theorem tree1125 : Closed state1125 := by
  apply closeTree state1125 [] cert1125
  · simp
  · decide
def state1129 := stateFrom [22, 17, 2, 1, 0] 2282819618 1080200196
def cert1129 : SearchTree := .node []
theorem tree1129 : Closed state1129 := by
  apply closeTree state1129 [] cert1129
  · simp
  · decide
def state1132 := stateFrom [23, 17, 2, 1, 0] 2216757314 1086490116
def cert1132 : SearchTree := .node []
theorem tree1132 : Closed state1132 := by
  apply closeTree state1132 [] cert1132
  · simp
  · decide
def state1136 := stateFrom [24, 17, 2, 1, 0] 2185299074 1099072260
def cert1136 : SearchTree := .node []
theorem tree1136 : Closed state1136 := by
  apply closeTree state1136 [] cert1136
  · simp
  · decide
def state1138 := stateFrom [26, 17, 2, 1, 0] 2172715778 1174569156
def cert1138 : SearchTree := .node []
theorem tree1138 : Closed state1138 := by
  apply closeTree state1138 [] cert1138
  · simp
  · decide
end E34C.Sorted32
