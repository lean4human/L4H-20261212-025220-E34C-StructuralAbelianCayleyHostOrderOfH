import Sorted35Compact0Bundle

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state1007 := stateFrom [8, 2, 1, 0] 17448304770 9261023556
def cert1007 : SearchTree := .node [(3, .node []), (5, .node []), (9, .hole 0), (11, .node []), (13, .node []), (15, .node []), (17, .node []), (18, .node []), (20, .node []), (21, .hole 1), (23, .hole 2), (25, .hole 3), (26, .hole 4), (27, .hole 5), (30, .hole 6), (32, .hole 7), (33, .hole 8)]
theorem tree1007 : Closed state1007 := by
  apply closeTree state1007 [state948, state991, state996, state998, state1000, state1003, state1004, state1005, state1006] cert1007
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree948
    · exact tree991
    · exact tree996
    · exact tree998
    · exact tree1000
    · exact tree1003
    · exact tree1004
    · exact tree1005
    · exact tree1006
  · decide
def state1102 := stateFrom [34, 29, 10, 9, 2, 1, 0] 17315758338 14881394412
def cert1102 : SearchTree := .node [(7, .node []), (33, .node [])]
theorem tree1102 : Closed state1102 := by
  apply closeTree state1102 [] cert1102
  · simp
  · decide
def state1103 := stateFrom [29, 10, 9, 2, 1, 0] 17315758338 9495905988
def cert1103 : SearchTree := .node [(15, .node [(7, .node []), (23, .node [])]), (19, .node [(4, .node [])]), (27, .node [(7, .node []), (12, .node [])]), (34, .hole 0)]
theorem tree1103 : Closed state1103 := by
  apply closeTree state1103 [state1102] cert1103
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1102
  · decide
def state1107 := stateFrom [10, 9, 2, 1, 0] 17314087170 8959035012
def cert1107 : SearchTree := .node [(26, .node [(16, .node [(32, .node [])])]), (29, .hole 0)]
theorem tree1107 : Closed state1107 := by
  apply closeTree state1107 [state1103] cert1107
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1103
  · decide
def state1130 := stateFrom [17, 9, 2, 1, 0] 17315168514 8926462596
def cert1130 : SearchTree := .node []
theorem tree1130 : Closed state1130 := by
  apply closeTree state1130 [] cert1130
  · simp
  · decide
def state1136 := stateFrom [20, 9, 2, 1, 0] 17331259650 8927150724
def cert1136 : SearchTree := .node []
theorem tree1136 : Closed state1136 := by
  apply closeTree state1136 [] cert1136
  · simp
  · decide
def state1142 := stateFrom [21, 9, 2, 1, 0] 17323069698 8928674436
def cert1142 : SearchTree := .node []
theorem tree1142 : Closed state1142 := by
  apply closeTree state1142 [] cert1142
  · simp
  · decide
def state1145 := stateFrom [23, 9, 2, 1, 0] 17316200706 8938074756
def cert1145 : SearchTree := .node []
theorem tree1145 : Closed state1145 := by
  apply closeTree state1145 [] cert1145
  · simp
  · decide
def state1147 := stateFrom [24, 9, 2, 1, 0] 17319371010 8950651524
def cert1147 : SearchTree := .node []
theorem tree1147 : Closed state1147 := by
  apply closeTree state1147 [] cert1147
  · simp
  · decide
def state1150 := stateFrom [25, 9, 2, 1, 0] 17323069698 8975814276
def cert1150 : SearchTree := .node []
theorem tree1150 : Closed state1150 := by
  apply closeTree state1150 [] cert1150
  · simp
  · decide
def state1153 := stateFrom [26, 9, 2, 1, 0] 17331259650 8959035012
def cert1153 : SearchTree := .node []
theorem tree1153 : Closed state1153 := by
  apply closeTree state1153 [] cert1153
  · simp
  · decide
def state1155 := stateFrom [29, 9, 2, 1, 0] 17315168514 9462350532
def cert1155 : SearchTree := .node []
theorem tree1155 : Closed state1155 := by
  apply closeTree state1155 [] cert1155
  · simp
  · decide
def state1156 := stateFrom [31, 9, 2, 1, 0] 17855160642 12146705076
def cert1156 : SearchTree := .node []
theorem tree1156 : Closed state1156 := by
  apply closeTree state1156 [] cert1156
  · simp
  · decide
def state1158 := stateFrom [33, 9, 2, 1, 0] 19478350098 13220446860
def cert1158 : SearchTree := .node []
theorem tree1158 : Closed state1158 := by
  apply closeTree state1158 [] cert1158
  · simp
  · decide
def state1159 := stateFrom [9, 2, 1, 0] 17314087170 8925479556
def cert1159 : SearchTree := .node [(3, .node []), (6, .node [(10, .node [(31, .node [(30, .node [])])])]), (10, .hole 0), (12, .node []), (13, .node []), (15, .node []), (17, .hole 1), (20, .hole 2), (21, .hole 3), (23, .hole 4), (24, .hole 5), (25, .hole 6), (26, .hole 7), (29, .hole 8), (31, .hole 9), (33, .hole 10)]
theorem tree1159 : Closed state1159 := by
  apply closeTree state1159 [state1107, state1130, state1136, state1142, state1145, state1147, state1150, state1153, state1155, state1156, state1158] cert1159
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1107
    · exact tree1130
    · exact tree1136
    · exact tree1142
    · exact tree1145
    · exact tree1147
    · exact tree1150
    · exact tree1153
    · exact tree1155
    · exact tree1156
    · exact tree1158
  · decide
def state1229 := stateFrom [34, 24, 11, 10, 2, 1, 0] 17253294594 13077847308
def cert1229 : SearchTree := .node [(8, .node [])]
theorem tree1229 : Closed state1229 := by
  apply closeTree state1229 [] cert1229
  · simp
  · decide
def state1230 := stateFrom [24, 11, 10, 2, 1, 0] 17253294594 8782880004
def cert1230 : SearchTree := .node [(13, .node [(4, .node [])]), (21, .node [(7, .node []), (8, .node [])]), (26, .node [(4, .node []), (5, .node [])]), (34, .hole 0)]
theorem tree1230 : Closed state1230 := by
  apply closeTree state1230 [state1229] cert1230
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1229
  · decide
def state1256 := stateFrom [16, 28, 11, 10, 2, 1, 0] 17247961602 10665123300
def cert1256 : SearchTree := .node [(7, .node []), (15, .node [(25, .node [])]), (25, .node [(33, .node [])]), (32, .node []), (33, .node [])]
theorem tree1256 : Closed state1256 := by
  apply closeTree state1256 [] cert1256
  · simp
  · decide
def state1274 := stateFrom [17, 28, 11, 10, 2, 1, 0] 17247371778 9581465028
def cert1274 : SearchTree := .node [(8, .node [(16, .node [(7, .node [(25, .node [])]), (25, .node [])])]), (16, .node [])]
theorem tree1274 : Closed state1274 := by
  apply closeTree state1274 [] cert1274
  · simp
  · decide
def state1291 := stateFrom [26, 28, 11, 10, 2, 1, 0] 17247371778 9044594052
def cert1291 : SearchTree := .node [(8, .node []), (25, .node [])]
theorem tree1291 : Closed state1291 := by
  apply closeTree state1291 [] cert1291
  · simp
  · decide
def state1315 := stateFrom [16, 34, 28, 11, 10, 2, 1, 0] 17247371778 14960680428
def cert1315 : SearchTree := .node []
theorem tree1315 : Closed state1315 := by
  apply closeTree state1315 [] cert1315
  · simp
  · decide
def state1322 := stateFrom [25, 34, 28, 11, 10, 2, 1, 0] 17247371778 13886348748
def cert1322 : SearchTree := .node [(33, .node [(7, .node [(24, .node [])]), (24, .node [])])]
theorem tree1322 : Closed state1322 := by
  apply closeTree state1322 [] cert1322
  · simp
  · decide
def state1324 := stateFrom [33, 34, 28, 11, 10, 2, 1, 0] 17247371778 17108581884
def cert1324 : SearchTree := .node []
theorem tree1324 : Closed state1324 := by
  apply closeTree state1324 [] cert1324
  · simp
  · decide
def state1325 := stateFrom [34, 28, 11, 10, 2, 1, 0] 17247371778 13883153868
def cert1325 : SearchTree := .node [(8, .node [(15, .node []), (16, .node [(7, .node [])]), (33, .node [(7, .node [])])]), (15, .node [(25, .node [])]), (16, .hole 0), (25, .hole 1), (33, .hole 2)]
theorem tree1325 : Closed state1325 := by
  apply closeTree state1325 [state1315, state1322, state1324] cert1325
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree1315
    · exact tree1322
    · exact tree1324
  · decide
def state1326 := stateFrom [28, 11, 10, 2, 1, 0] 17247371778 9042922884
def cert1326 : SearchTree := .node [(13, .node [(4, .node [(31, .node [(5, .node [])])]), (30, .node []), (31, .node [])]), (16, .hole 0), (17, .hole 1), (26, .hole 2), (34, .hole 3)]
theorem tree1326 : Closed state1326 := by
  apply closeTree state1326 [state1256, state1274, state1291, state1325] cert1326
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree1256
    · exact tree1274
    · exact tree1291
    · exact tree1325
  · decide
def state1331 := stateFrom [11, 10, 2, 1, 0] 17246978562 8774487300
def cert1331 : SearchTree := .node [(24, .hole 0), (28, .hole 1)]
theorem tree1331 : Closed state1331 := by
  apply closeTree state1331 [state1230, state1326] cert1331
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree1230
    · exact tree1326
  · decide
def state1357 := stateFrom [21, 10, 2, 1, 0] 17264347650 8760902916
def cert1357 : SearchTree := .node []
theorem tree1357 : Closed state1357 := by
  apply closeTree state1357 [] cert1357
  · simp
  · decide
def state1361 := stateFrom [24, 10, 2, 1, 0] 17253294594 8782880004
def cert1361 : SearchTree := .node []
theorem tree1361 : Closed state1361 := by
  apply closeTree state1361 [] cert1361
  · simp
  · decide
def state1365 := stateFrom [25, 10, 2, 1, 0] 17256452610 8774487300
def cert1365 : SearchTree := .node []
theorem tree1365 : Closed state1365 := by
  apply closeTree state1365 [] cert1365
  · simp
  · decide
def state1368 := stateFrom [28, 10, 2, 1, 0] 17247371778 9026143620
def cert1368 : SearchTree := .node []
theorem tree1368 : Closed state1368 := by
  apply closeTree state1368 [] cert1368
  · simp
  · decide
def state1369 := stateFrom [30, 10, 2, 1, 0] 17516495490 10368320868
def cert1369 : SearchTree := .node []
theorem tree1369 : Closed state1369 := by
  apply closeTree state1369 [] cert1369
  · simp
  · decide
def state1371 := stateFrom [32, 10, 2, 1, 0] 18324922914 15200159004
def cert1371 : SearchTree := .node []
theorem tree1371 : Closed state1371 := by
  apply closeTree state1371 [] cert1371
  · simp
  · decide
def state1373 := stateFrom [10, 2, 1, 0] 17246978562 8757708036
def cert1373 : SearchTree := .node [(3, .node []), (6, .node []), (7, .node [(11, .node [])]), (11, .hole 0), (13, .node []), (14, .node []), (15, .node []), (17, .node []), (21, .hole 1), (24, .hole 2), (25, .hole 3), (28, .hole 4), (30, .hole 5), (32, .hole 6)]
theorem tree1373 : Closed state1373 := by
  apply closeTree state1373 [state1331, state1357, state1361, state1365, state1368, state1369, state1371] cert1373
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1331
    · exact tree1357
    · exact tree1361
    · exact tree1365
    · exact tree1368
    · exact tree1369
    · exact tree1371
  · decide
def state1447 := stateFrom [34, 12, 7, 11, 2, 1, 0] 20434650162 13920910284
def cert1447 : SearchTree := .node [(9, .node [])]
theorem tree1447 : Closed state1447 := by
  apply closeTree state1447 [] cert1447
  · simp
  · decide
def state1448 := stateFrom [12, 7, 11, 2, 1, 0] 20434650162 9487522500
def cert1448 : SearchTree := .node [(4, .node [(9, .node [])]), (20, .node []), (25, .node [(20, .node [])]), (30, .node [(20, .node [])]), (34, .hole 0)]
theorem tree1448 : Closed state1448 := by
  apply closeTree state1448 [state1447] cert1448
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1447
  · decide
def state1453 := stateFrom [7, 11, 2, 1, 0] 20434650162 9479129796
def cert1453 : SearchTree := .node [(12, .hole 0)]
theorem tree1453 : Closed state1453 := by
  apply closeTree state1453 [state1448] cert1453
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1448
  · decide
def state1517 := stateFrom [34, 29, 12, 11, 2, 1, 0] 17348035842 14860434156
def cert1517 : SearchTree := .node [(16, .node [])]
theorem tree1517 : Closed state1517 := by
  apply closeTree state1517 [] cert1517
  · simp
  · decide
end E34C.Sorted35

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state1518 := stateFrom [29, 12, 11, 2, 1, 0] 17348035842 9487522500
def cert1518 : SearchTree := .node [(8, .node [(16, .node []), (33, .node [])]), (17, .node [(7, .node []), (16, .node [])]), (25, .node [(7, .node [])]), (34, .hole 0)]
theorem tree1518 : Closed state1518 := by
  apply closeTree state1518 [state1517] cert1518
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1517
  · decide
def state1523 := stateFrom [12, 11, 2, 1, 0] 17213424642 8682215940
def cert1523 : SearchTree := .node [(27, .node [(15, .node [(5, .node [])]), (19, .node [(9, .node []), (29, .node [])])]), (29, .hole 0)]
theorem tree1523 : Closed state1523 := by
  apply closeTree state1523 [state1518] cert1523
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1518
  · decide
def state1539 := stateFrom [17, 11, 2, 1, 0] 17751376962 8674806276
def cert1539 : SearchTree := .node []
theorem tree1539 : Closed state1539 := by
  apply closeTree state1539 [] cert1539
  · simp
  · decide
def state1546 := stateFrom [18, 11, 2, 1, 0] 17482450050 8674216452
def cert1546 : SearchTree := .node []
theorem tree1546 : Closed state1546 := by
  apply closeTree state1546 [] cert1546
  · simp
  · decide
def state1555 := stateFrom [21, 11, 2, 1, 0] 17214014466 8677018116
def cert1555 : SearchTree := .node [(29, .node [])]
theorem tree1555 : Closed state1555 := by
  apply closeTree state1555 [] cert1555
  · simp
  · decide
def state1560 := stateFrom [24, 11, 2, 1, 0] 17217627138 8682215940
def cert1560 : SearchTree := .node []
theorem tree1560 : Closed state1560 := by
  apply closeTree state1560 [] cert1560
  · simp
  · decide
def state1564 := stateFrom [27, 11, 2, 1, 0] 17214014466 8808041220
def cert1564 : SearchTree := .node []
theorem tree1564 : Closed state1564 := by
  apply closeTree state1564 [] cert1564
  · simp
  · decide
def state1566 := stateFrom [29, 11, 2, 1, 0] 17348035842 9479129796
def cert1566 : SearchTree := .node []
theorem tree1566 : Closed state1566 := by
  apply closeTree state1566 [] cert1566
  · simp
  · decide
def state1568 := stateFrom [31, 11, 2, 1, 0] 17751376962 11895048756
def cert1568 : SearchTree := .node []
theorem tree1568 : Closed state1568 := by
  apply closeTree state1568 [] cert1568
  · simp
  · decide
def state1569 := stateFrom [32, 11, 2, 1, 0] 18289280034 15116274204
def cert1569 : SearchTree := .node []
theorem tree1569 : Closed state1569 := by
  apply closeTree state1569 [] cert1569
  · simp
  · decide
def state1571 := stateFrom [11, 2, 1, 0] 17213424642 8673823236
def cert1571 : SearchTree := .node [(3, .node [(21, .node [])]), (5, .node [(8, .node [(32, .node [])])]), (7, .hole 0), (8, .node []), (12, .hole 1), (14, .node []), (16, .node []), (17, .hole 2), (18, .hole 3), (21, .hole 4), (24, .hole 5), (27, .hole 6), (29, .hole 7), (31, .hole 8), (32, .hole 9)]
theorem tree1571 : Closed state1571 := by
  apply closeTree state1571 [state1453, state1523, state1539, state1546, state1555, state1560, state1564, state1566, state1568, state1569] cert1571
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1453
    · exact tree1523
    · exact tree1539
    · exact tree1546
    · exact tree1555
    · exact tree1560
    · exact tree1564
    · exact tree1566
    · exact tree1568
    · exact tree1569
  · decide
def state1655 := stateFrom [13, 12, 2, 1, 0] 17196648450 8636085252
def cert1655 : SearchTree := .node [(30, .node [(7, .node []), (17, .node [(10, .node []), (16, .node [])])])]
theorem tree1655 : Closed state1655 := by
  apply closeTree state1655 [] cert1655
  · simp
  · decide
def state1661 := stateFrom [15, 12, 2, 1, 0] 21495818250 8635077636
def cert1661 : SearchTree := .node []
theorem tree1661 : Closed state1661 := by
  apply closeTree state1661 [] cert1661
  · simp
  · decide
def state1665 := stateFrom [17, 12, 2, 1, 0] 18271471650 8632865796
def cert1665 : SearchTree := .node []
theorem tree1665 : Closed state1665 := by
  apply closeTree state1665 [] cert1665
  · simp
  · decide
def state1672 := stateFrom [18, 12, 2, 1, 0] 17734109250 8632275972
def cert1672 : SearchTree := .node []
theorem tree1672 : Closed state1672 := by
  apply closeTree state1672 [] cert1672
  · simp
  · decide
def state1685 := stateFrom [20, 12, 2, 1, 0] 17331259650 8633553924
def cert1685 : SearchTree := .node [(29, .node [(17, .node [])])]
theorem tree1685 : Closed state1685 := by
  apply closeTree state1685 [] cert1685
  · simp
  · decide
def state1688 := stateFrom [21, 12, 2, 1, 0] 17264347650 8635077636
def cert1688 : SearchTree := .node []
theorem tree1688 : Closed state1688 := by
  apply closeTree state1688 [] cert1688
  · simp
  · decide
def state1721 := stateFrom [32, 26, 23, 12, 2, 1, 0] 21493729290 12462372468
def cert1721 : SearchTree := .node [(8, .node [(18, .node [])]), (18, .node [])]
theorem tree1721 : Closed state1721 := by
  apply closeTree state1721 [] cert1721
  · simp
  · decide
def state1722 := stateFrom [26, 23, 12, 2, 1, 0] 21493729290 8703194628
def cert1722 : SearchTree := .node [(14, .node [(17, .node []), (28, .node [])]), (21, .node [(10, .node [(18, .node [])]), (18, .node [])]), (32, .hole 0)]
theorem tree1722 : Closed state1722 := by
  apply closeTree state1722 [state1721] cert1722
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1721
  · decide
def state1727 := stateFrom [23, 12, 2, 1, 0] 17198761986 8636085252
def cert1727 : SearchTree := .node [(26, .hole 0)]
theorem tree1727 : Closed state1727 := by
  apply closeTree state1727 [state1722] cert1727
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1722
  · decide
def state1732 := stateFrom [26, 12, 2, 1, 0] 17198761986 8698992132
def cert1732 : SearchTree := .node []
theorem tree1732 : Closed state1732 := by
  apply closeTree state1732 [] cert1732
  · simp
  · decide
def state1735 := stateFrom [28, 12, 2, 1, 0] 17264347650 9034536324
def cert1735 : SearchTree := .node []
theorem tree1735 : Closed state1735 := by
  apply closeTree state1735 [] cert1735
  · simp
  · decide
def state1737 := stateFrom [29, 12, 2, 1, 0] 17331259650 9437189316
def cert1737 : SearchTree := .node []
theorem tree1737 : Closed state1737 := by
  apply closeTree state1737 [] cert1737
  · simp
  · decide
def state1738 := stateFrom [30, 12, 2, 1, 0] 17465477250 10242495588
def cert1738 : SearchTree := .node []
theorem tree1738 : Closed state1738 := by
  apply closeTree state1738 [] cert1738
  · simp
  · decide
def state1739 := stateFrom [31, 12, 2, 1, 0] 17734109250 11853108276
def cert1739 : SearchTree := .node []
theorem tree1739 : Closed state1739 := by
  apply closeTree state1739 [] cert1739
  · simp
  · decide
def state1740 := stateFrom [32, 12, 2, 1, 0] 18271471650 15074333724
def cert1740 : SearchTree := .node []
theorem tree1740 : Closed state1740 := by
  apply closeTree state1740 [] cert1740
  · simp
  · decide
def state1741 := stateFrom [33, 12, 2, 1, 0] 19346245650 12926850060
def cert1741 : SearchTree := .node []
theorem tree1741 : Closed state1741 := by
  apply closeTree state1741 [] cert1741
  · simp
  · decide
def state1742 := stateFrom [12, 2, 1, 0] 17196648450 8631882756
def cert1742 : SearchTree := .node [(3, .node [(20, .node [(17, .node [])]), (29, .node [(17, .node [])])]), (5, .node []), (7, .node []), (8, .node []), (13, .hole 0), (15, .hole 1), (17, .hole 2), (18, .hole 3), (20, .hole 4), (21, .hole 5), (23, .hole 6), (26, .hole 7), (28, .hole 8), (29, .hole 9), (30, .hole 10), (31, .hole 11), (32, .hole 12), (33, .hole 13)]
theorem tree1742 : Closed state1742 := by
  apply closeTree state1742 [state1655, state1661, state1665, state1672, state1685, state1688, state1727, state1732, state1735, state1737, state1738, state1739, state1740, state1741] cert1742
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1655
    · exact tree1661
    · exact tree1665
    · exact tree1672
    · exact tree1685
    · exact tree1688
    · exact tree1727
    · exact tree1732
    · exact tree1735
    · exact tree1737
    · exact tree1738
    · exact tree1739
    · exact tree1740
    · exact tree1741
  · decide
def state1816 := stateFrom [25, 8, 13, 2, 1, 0] 18799267938 9047125380
def cert1816 : SearchTree := .node [(17, .node [(11, .node [])]), (23, .node [(11, .node [])]), (29, .node [(11, .node [])])]
theorem tree1816 : Closed state1816 := by
  apply closeTree state1816 [] cert1816
  · simp
  · decide
def state1820 := stateFrom [8, 13, 2, 1, 0] 18798874722 9013569924
def cert1820 : SearchTree := .node [(14, .node [(23, .node [(17, .node [])]), (29, .node [(11, .node []), (17, .node [])])]), (25, .hole 0)]
theorem tree1820 : Closed state1820 := by
  apply closeTree state1820 [state1816] cert1820
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1816
  · decide
def state1866 := stateFrom [29, 31, 14, 13, 2, 1, 0] 17725526082 12238580148
def cert1866 : SearchTree := .node [(11, .node [])]
theorem tree1866 : Closed state1866 := by
  apply closeTree state1866 [] cert1866
  · simp
  · decide
def state1868 := stateFrom [31, 14, 13, 2, 1, 0] 17725526082 11834255412
def cert1868 : SearchTree := .node [(6, .node [(5, .node [])]), (17, .node [(5, .node []), (11, .node [])]), (23, .node [(5, .node []), (11, .node [])]), (29, .hole 0)]
theorem tree1868 : Closed state1868 := by
  apply closeTree state1868 [state1866] cert1868
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1866
  · decide
def state1871 := stateFrom [14, 13, 2, 1, 0] 17188261890 8613029892
def cert1871 : SearchTree := .node [(31, .hole 0)]
theorem tree1871 : Closed state1871 := by
  apply closeTree state1871 [state1868] cert1871
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1868
  · decide
def state1895 := stateFrom [21, 13, 2, 1, 0] 17323069698 8614111236
def cert1895 : SearchTree := .node []
theorem tree1895 : Closed state1895 := by
  apply closeTree state1895 [] cert1895
  · simp
  · decide
def state1901 := stateFrom [22, 13, 2, 1, 0] 17256452610 8613029892
def cert1901 : SearchTree := .node []
theorem tree1901 : Closed state1901 := by
  apply closeTree state1901 [] cert1901
  · simp
  · decide
def state1934 := stateFrom [29, 31, 25, 13, 2, 1, 0] 17725526082 12268940724
def cert1934 : SearchTree := .node [(11, .node []), (28, .node [])]
theorem tree1934 : Closed state1934 := by
  apply closeTree state1934 [] cert1934
  · simp
  · decide
def state1950 := stateFrom [34, 31, 25, 13, 2, 1, 0] 17725526082 16229887548
def cert1950 : SearchTree := .node [(5, .node []), (11, .node []), (28, .node [])]
theorem tree1950 : Closed state1950 := by
  apply closeTree state1950 [] cert1950
  · simp
  · decide
def state1951 := stateFrom [31, 25, 13, 2, 1, 0] 17725526082 11865697332
def cert1951 : SearchTree := .node [(6, .node [(5, .node [])]), (17, .node [(5, .node []), (11, .node [])]), (23, .node [(5, .node []), (11, .node [])]), (29, .hole 0), (34, .hole 1)]
theorem tree1951 : Closed state1951 := by
  apply closeTree state1951 [state1934, state1950] cert1951
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree1934
    · exact tree1950
  · decide
def state1954 := stateFrom [25, 13, 2, 1, 0] 17188261890 8644471812
def cert1954 : SearchTree := .node [(31, .hole 0)]
theorem tree1954 : Closed state1954 := by
  apply closeTree state1954 [state1951] cert1954
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1951
  · decide
def state1958 := stateFrom [27, 13, 2, 1, 0] 17223930882 8812243716
def cert1958 : SearchTree := .node []
theorem tree1958 : Closed state1958 := by
  apply closeTree state1958 [] cert1958
  · simp
  · decide
def state1961 := stateFrom [29, 13, 2, 1, 0] 17323069698 9416222916
def cert1961 : SearchTree := .node []
theorem tree1961 : Closed state1961 := by
  apply closeTree state1961 [] cert1961
  · simp
  · decide
def state1962 := stateFrom [30, 13, 2, 1, 0] 17457090690 10221529188
def cert1962 : SearchTree := .node []
theorem tree1962 : Closed state1962 := by
  apply closeTree state1962 [] cert1962
  · simp
  · decide
def state1963 := stateFrom [31, 13, 2, 1, 0] 17725526082 11832141876
def cert1963 : SearchTree := .node []
theorem tree1963 : Closed state1963 := by
  apply closeTree state1963 [] cert1963
  · simp
  · decide
end E34C.Sorted35
