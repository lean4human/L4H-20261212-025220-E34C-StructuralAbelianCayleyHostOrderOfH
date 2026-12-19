import Sorted31CompactBase

namespace E34C.Sorted31
set_option maxRecDepth 10000
def state64 := stateFrom [19, 4, 2, 1, 0] 1342423050 671887380
def cert64 : SearchTree := .node []
theorem tree64 : Closed state64 := by
  apply closeTree state64 [] cert64
  · simp
  · decide
def state67 := stateFrom [20, 4, 2, 1, 0] 1342545930 672667668
def cert67 : SearchTree := .node []
theorem tree67 : Closed state67 := by
  apply closeTree state67 [] cert67
  · simp
  · decide
def state74 := stateFrom [27, 4, 2, 1, 0] 1384120650 738197556
def cert74 : SearchTree := .node []
theorem tree74 : Closed state74 := by
  apply closeTree state74 [] cert74
  · simp
  · decide
def state75 := stateFrom [4, 2, 1, 0] 1342177290 671088660
def cert75 : SearchTree := .node [(5, .node [(19, .node [(14, .node [(13, .node [])])]), (20, .node [])]), (7, .node []), (9, .node []), (16, .node []), (19, .hole 0), (20, .hole 1), (27, .hole 2)]
theorem tree75 : Closed state75 := by
  apply closeTree state75 [state64, state67, state74] cert75
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree64
    · exact tree67
    · exact tree74
  · decide
def state152 := stateFrom [6, 2, 1, 0] 1140850722 704643156
def cert152 : SearchTree := .node [(7, .node [(22, .node [])]), (11, .node []), (22, .node []), (28, .node [])]
theorem tree152 : Closed state152 := by
  apply closeTree state152 [] cert152
  · simp
  · decide
def state194 := stateFrom [7, 2, 1, 0] 1107296322 620757156
def cert194 : SearchTree := .node [(3, .node []), (8, .node []), (13, .node []), (20, .node []), (22, .node []), (27, .node [])]
theorem tree194 : Closed state194 := by
  apply closeTree state194 [] cert194
  · simp
  · decide
def state238 := stateFrom [8, 2, 1, 0] 1090519170 578814276
def cert238 : SearchTree := .node [(3, .node []), (5, .node []), (9, .node []), (15, .node []), (21, .node []), (23, .node []), (26, .node [])]
theorem tree238 : Closed state238 := by
  apply closeTree state238 [] cert238
  · simp
  · decide
def state280 := stateFrom [23, 25, 10, 9, 2, 1, 0] 1082228994 593913540
def cert280 : SearchTree := .node [(7, .node []), (22, .node [])]
theorem tree280 : Closed state280 := by
  apply closeTree state280 [] cert280
  · simp
  · decide
def state296 := stateFrom [22, 30, 25, 10, 9, 2, 1, 0] 1082228994 930889452
def cert296 : SearchTree := .node [(29, .node [(6, .node [])])]
theorem tree296 : Closed state296 := by
  apply closeTree state296 [] cert296
  · simp
  · decide
def state298 := stateFrom [30, 25, 10, 9, 2, 1, 0] 1082228994 930090732
def cert298 : SearchTree := .node [(7, .node [(14, .node [(6, .node [])]), (29, .node [(6, .node [])])]), (14, .node []), (22, .hole 0), (29, .node [])]
theorem tree298 : Closed state298 := by
  apply closeTree state298 [state296] cert298
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree296
  · decide
def state299 := stateFrom [25, 10, 9, 2, 1, 0] 1082228994 593495748
def cert299 : SearchTree := .node [(15, .node [(7, .node [(14, .node [(6, .node [(22, .node [])]), (22, .node [])])]), (14, .node [])]), (23, .hole 0), (30, .hole 1)]
theorem tree299 : Closed state299 := by
  apply closeTree state299 [state280, state298] cert299
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree280
    · exact tree298
  · decide
def state303 := stateFrom [10, 9, 2, 1, 0] 1082130690 559941252
def cert303 : SearchTree := .node [(25, .hole 0)]
theorem tree303 : Closed state303 := by
  apply closeTree state303 [state299] cert303
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree299
  · decide
def state318 := stateFrom [9, 2, 1, 0] 1082130690 557843076
def cert318 : SearchTree := .node [(3, .node []), (6, .node []), (10, .hole 0), (21, .node []), (25, .node [])]
theorem tree318 : Closed state318 := by
  apply closeTree state318 [state303] cert318
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree303
  · decide
def state359 := stateFrom [10, 2, 1, 0] 1077936642 547357956
def cert359 : SearchTree := .node [(3, .node []), (6, .node []), (11, .node []), (13, .node []), (19, .node []), (24, .node []), (26, .node [])]
theorem tree359 : Closed state359 := by
  apply closeTree state359 [] cert359
  · simp
  · decide
def state401 := stateFrom [11, 2, 1, 0] 1075840002 542116356
def cert401 : SearchTree := .node [(3, .node []), (7, .node []), (12, .node []), (23, .node []), (27, .node [])]
theorem tree401 : Closed state401 := by
  apply closeTree state401 [] cert401
  · simp
  · decide
def state437 := stateFrom [12, 2, 1, 0] 1074792450 539497476
def cert437 : SearchTree := .node [(3, .node []), (7, .node []), (13, .node []), (27, .node [])]
theorem tree437 : Closed state437 := by
  apply closeTree state437 [] cert437
  · simp
  · decide
def state477 := stateFrom [13, 2, 1, 0] 1074270210 538191876
def cert477 : SearchTree := .node [(3, .node []), (8, .node [(14, .node [])]), (14, .node []), (21, .node []), (23, .node []), (25, .node []), (27, .node [])]
theorem tree477 : Closed state477 := by
  apply closeTree state477 [] cert477
  · simp
  · decide
def state526 := stateFrom [20, 14, 2, 1, 0] 1107566658 538597380
def cert526 : SearchTree := .node [(27, .node [(6, .node [(12, .node [])]), (18, .node [(12, .node [])]), (24, .node [])])]
theorem tree526 : Closed state526 := by
  apply closeTree state526 [] cert526
  · simp
  · decide
def state532 := stateFrom [14, 2, 1, 0] 1074012162 537546756
def cert532 : SearchTree := .node [(3, .node []), (8, .node []), (15, .node [(20, .node [])]), (20, .hole 0), (27, .node []), (29, .node [])]
theorem tree532 : Closed state532 := by
  apply closeTree state532 [state526] cert532
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree526
  · decide
def state572 := stateFrom [15, 2, 1, 0] 1073889282 537239556
def cert572 : SearchTree := .node [(3, .node []), (16, .node []), (19, .node []), (24, .node []), (29, .node [])]
theorem tree572 : Closed state572 := by
  apply closeTree state572 [] cert572
  · simp
  · decide
def state599 := stateFrom [18, 2, 1, 0] 1073889282 537239556
def cert599 : SearchTree := .node [(10, .node []), (19, .node []), (26, .node [])]
theorem tree599 : Closed state599 := by
  apply closeTree state599 [] cert599
  · simp
  · decide
def state639 := stateFrom [19, 2, 1, 0] 1074012162 537546756
def cert639 : SearchTree := .node [(3, .node []), (6, .node []), (15, .node []), (20, .node []), (26, .node [])]
theorem tree639 : Closed state639 := by
  apply closeTree state639 [] cert639
  · simp
  · decide
def state680 := stateFrom [12, 14, 8, 20, 2, 1, 0] 1107824706 699821460
def cert680 : SearchTree := .node [(11, .node [(18, .node []), (24, .node [])]), (18, .node []), (24, .node [])]
theorem tree680 : Closed state680 := by
  apply closeTree state680 [] cert680
  · simp
  · decide
end E34C.Sorted31

namespace E34C.Sorted31
set_option maxRecDepth 10000
def state705 := stateFrom [30, 14, 8, 20, 2, 1, 0] 1107824706 838332300
def cert705 : SearchTree := .node [(5, .node [(18, .node [])]), (11, .node [(18, .node []), (24, .node [])]), (18, .node []), (24, .node [])]
theorem tree705 : Closed state705 := by
  apply closeTree state705 [] cert705
  · simp
  · decide
def state706 := stateFrom [14, 8, 20, 2, 1, 0] 1107824706 563505540
def cert706 : SearchTree := .node [(6, .node [(5, .node [(18, .node [(24, .node [])])]), (18, .node [])]), (12, .hole 0), (25, .node [(24, .node [])]), (30, .hole 1)]
theorem tree706 : Closed state706 := by
  apply closeTree state706 [state680, state705] cert706
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree680
    · exact tree705
  · decide
def state710 := stateFrom [8, 20, 2, 1, 0] 1107824706 563358084
def cert710 : SearchTree := .node [(14, .hole 0)]
theorem tree710 : Closed state710 := by
  apply closeTree state710 [state706] cert710
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree706
  · decide
def state733 := stateFrom [14, 20, 2, 1, 0] 1107824706 538339332
def cert733 : SearchTree := .node [(21, .node [(6, .node [(18, .node [])]), (12, .node [(18, .node [])])])]
theorem tree733 : Closed state733 := by
  apply closeTree state733 [] cert733
  · simp
  · decide
def state752 := stateFrom [21, 20, 2, 1, 0] 1074270210 540290052
def cert752 : SearchTree := .node [(27, .node [(6, .node [(18, .node [])]), (12, .node [(18, .node [])])])]
theorem tree752 : Closed state752 := by
  apply closeTree state752 [] cert752
  · simp
  · decide
def state759 := stateFrom [20, 2, 1, 0] 1074270210 538191876
def cert759 : SearchTree := .node [(3, .node []), (5, .node []), (8, .hole 0), (11, .node []), (14, .hole 1), (21, .hole 2), (27, .node [])]
theorem tree759 : Closed state759 := by
  apply closeTree state759 [state710, state733, state752] cert759
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree710
    · exact tree733
    · exact tree752
  · decide
def state800 := stateFrom [21, 2, 1, 0] 1074792450 539497476
def cert800 : SearchTree := .node [(3, .node []), (10, .node []), (13, .node []), (22, .node []), (24, .node []), (27, .node [])]
theorem tree800 : Closed state800 := by
  apply closeTree state800 [] cert800
  · simp
  · decide
def state855 := stateFrom [23, 22, 2, 1, 0] 1075840002 550505220
def cert855 : SearchTree := .node []
theorem tree855 : Closed state855 := by
  apply closeTree state855 [] cert855
  · simp
  · decide
def state858 := stateFrom [28, 22, 2, 1, 0] 1176503394 944769564
def cert858 : SearchTree := .node []
theorem tree858 : Closed state858 := by
  apply closeTree state858 [] cert858
  · simp
  · decide
def state860 := stateFrom [22, 2, 1, 0] 1075840002 542116356
def cert860 : SearchTree := .node [(3, .node []), (6, .node []), (7, .node [(12, .node [(5, .node []), (26, .node [])])]), (12, .node []), (14, .node []), (23, .hole 0), (28, .hole 1)]
theorem tree860 : Closed state860 := by
  apply closeTree state860 [state855, state858] cert860
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree855
    · exact tree858
  · decide
def state907 := stateFrom [23, 2, 1, 0] 1077936642 547357956
def cert907 : SearchTree := .node [(3, .node [(14, .node [(30, .node [])])]), (8, .node []), (11, .node []), (14, .node []), (24, .node []), (28, .node [])]
theorem tree907 : Closed state907 := by
  apply closeTree state907 [] cert907
  · simp
  · decide
def state958 := stateFrom [16, 24, 2, 1, 0] 1082278146 557941380
def cert958 : SearchTree := .node []
theorem tree958 : Closed state958 := by
  apply closeTree state958 [] cert958
  · simp
  · decide
def state961 := stateFrom [18, 24, 2, 1, 0] 1115783490 558260868
def cert961 : SearchTree := .node []
theorem tree961 : Closed state961 := by
  apply closeTree state961 [] cert961
  · simp
  · decide
def state966 := stateFrom [25, 24, 2, 1, 0] 1082130690 591397572
def cert966 : SearchTree := .node []
theorem tree966 : Closed state966 := by
  apply closeTree state966 [] cert966
  · simp
  · decide
def state968 := stateFrom [29, 24, 2, 1, 0] 1283457330 826278540
def cert968 : SearchTree := .node []
theorem tree968 : Closed state968 := by
  apply closeTree state968 [] cert968
  · simp
  · decide
def state969 := stateFrom [24, 2, 1, 0] 1082130690 557843076
def cert969 : SearchTree := .node [(3, .node [(13, .node [(20, .node []), (30, .node [])])]), (10, .node [(25, .node [(30, .node [])])]), (13, .node []), (16, .hole 0), (18, .hole 1), (25, .hole 2), (29, .hole 3)]
theorem tree969 : Closed state969 := by
  apply closeTree state969 [state958, state961, state966, state968] cert969
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree958
    · exact tree961
    · exact tree966
    · exact tree968
  · decide
def state1008 := stateFrom [9, 25, 2, 1, 0] 1090617474 583009092
def cert1008 : SearchTree := .node [(26, .node [(7, .node [(22, .node [])]), (30, .node [(13, .node [])])])]
theorem tree1008 : Closed state1008 := by
  apply closeTree state1008 [] cert1008
  · simp
  · decide
def state1030 := stateFrom [25, 2, 1, 0] 1090519170 578814276
def cert1030 : SearchTree := .node [(3, .node [(18, .node [(15, .node [])])]), (9, .hole 0), (14, .node []), (16, .node []), (18, .node []), (26, .node []), (29, .node [])]
theorem tree1030 : Closed state1030 := by
  apply closeTree state1030 [state1008] cert1030
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1008
  · decide
def state1065 := stateFrom [8, 26, 2, 1, 0] 1107566658 629146020
def cert1065 : SearchTree := .node [(27, .node [(6, .node [(24, .node [])]), (12, .node [(24, .node [])]), (18, .node [(24, .node [])])])]
theorem tree1065 : Closed state1065 := by
  apply closeTree state1065 [] cert1065
  · simp
  · decide
def state1086 := stateFrom [26, 2, 1, 0] 1107296322 620757156
def cert1086 : SearchTree := .node [(3, .node []), (8, .hole 0), (10, .node []), (14, .node []), (18, .node []), (20, .node []), (27, .node [])]
theorem tree1086 : Closed state1086 := by
  apply closeTree state1086 [state1065] cert1086
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1065
  · decide
def state1142 := stateFrom [20, 27, 2, 1, 0] 1157898402 706222164
def cert1142 : SearchTree := .node []
theorem tree1142 : Closed state1142 := by
  apply closeTree state1142 [] cert1142
  · simp
  · decide
def state1143 := stateFrom [22, 27, 2, 1, 0] 1141901346 710936148
def cert1143 : SearchTree := .node []
theorem tree1143 : Closed state1143 := by
  apply closeTree state1143 [] cert1143
  · simp
  · decide
def state1145 := stateFrom [28, 27, 2, 1, 0] 1140850722 973078620
def cert1145 : SearchTree := .node []
theorem tree1145 : Closed state1145 := by
  apply closeTree state1145 [] cert1145
  · simp
  · decide
def state1146 := stateFrom [27, 2, 1, 0] 1140850722 704643156
def cert1146 : SearchTree := .node [(3, .node []), (7, .node [(22, .node [])]), (11, .node []), (12, .node [(28, .node [(5, .node []), (21, .node [])])]), (20, .hole 0), (22, .hole 1), (28, .hole 2)]
theorem tree1146 : Closed state1146 := by
  apply closeTree state1146 [state1142, state1143, state1145] cert1146
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree1142
    · exact tree1143
    · exact tree1145
  · decide
def state1188 := stateFrom [28, 2, 1, 0] 1207959570 872415276
def cert1188 : SearchTree := .node [(3, .node []), (6, .node []), (15, .node []), (24, .node []), (29, .node [])]
theorem tree1188 : Closed state1188 := by
  apply closeTree state1188 [] cert1188
  · simp
  · decide
def state1232 := stateFrom [29, 2, 1, 0] 1342177290 671088660
def cert1232 : SearchTree := .node [(5, .node []), (7, .node []), (14, .node []), (16, .node []), (26, .node [])]
theorem tree1232 : Closed state1232 := by
  apply closeTree state1232 [] cert1232
  · simp
  · decide
end E34C.Sorted31
