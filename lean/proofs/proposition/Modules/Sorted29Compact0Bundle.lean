import Sorted29CompactBase

namespace E34C.Sorted29
set_option maxRecDepth 10000
def state77 := stateFrom [5, 2, 1, 0] 301989906 218103852
def cert77 : SearchTree := .node [(6, .node []), (9, .node []), (18, .node []), (27, .node [])]
theorem tree77 : Closed state77 := by
  apply closeTree state77 [] cert77
  · simp
  · decide
def state103 := stateFrom [6, 2, 1, 0] 285212706 176160852
def cert103 : SearchTree := .node [(7, .node []), (11, .node []), (26, .node [])]
theorem tree103 : Closed state103 := by
  apply closeTree state103 [] cert103
  · simp
  · decide
def state146 := stateFrom [7, 2, 1, 0] 276824130 155189412
def cert146 : SearchTree := .node [(3, .node []), (8, .node [(25, .node [(23, .node [])])]), (13, .node []), (19, .node []), (25, .node [])]
theorem tree146 : Closed state146 := by
  apply closeTree state146 [] cert146
  · simp
  · decide
def state191 := stateFrom [8, 2, 1, 0] 272629890 144703812
def cert191 : SearchTree := .node [(3, .node []), (5, .node []), (9, .node [(24, .node [])]), (15, .node []), (17, .node []), (24, .node [])]
theorem tree191 : Closed state191 := by
  apply closeTree state191 [] cert191
  · simp
  · decide
def state228 := stateFrom [9, 2, 1, 0] 270532866 139461252
def cert228 : SearchTree := .node [(3, .node []), (10, .node []), (15, .node []), (17, .node []), (20, .node []), (23, .node [])]
theorem tree228 : Closed state228 := by
  apply closeTree state228 [] cert228
  · simp
  · decide
def state267 := stateFrom [10, 2, 1, 0] 269484546 136840452
def cert267 : SearchTree := .node [(3, .node []), (6, .node []), (11, .node []), (19, .node []), (22, .node [])]
theorem tree267 : Closed state267 := by
  apply closeTree state267 [] cert267
  · simp
  · decide
def state300 := stateFrom [11, 2, 1, 0] 268960770 135531012
def cert300 : SearchTree := .node [(3, .node []), (12, .node []), (21, .node [])]
theorem tree300 : Closed state300 := by
  apply closeTree state300 [] cert300
  · simp
  · decide
def state332 := stateFrom [12, 2, 1, 0] 268699650 134878212
def cert332 : SearchTree := .node [(3, .node []), (7, .node []), (13, .node []), (20, .node []), (23, .node [])]
theorem tree332 : Closed state332 := by
  apply closeTree state332 [] cert332
  · simp
  · decide
def state375 := stateFrom [19, 13, 2, 1, 0] 276959298 135080964
def cert375 : SearchTree := .node [(25, .node [(6, .node [(5, .node [])]), (17, .node [(5, .node []), (11, .node [])]), (23, .node [(11, .node [])])])]
theorem tree375 : Closed state375 := by
  apply closeTree state375 [] cert375
  · simp
  · decide
def state382 := stateFrom [13, 2, 1, 0] 268570626 134555652
def cert382 : SearchTree := .node [(3, .node []), (8, .node []), (14, .node []), (19, .hole 0), (22, .node []), (25, .node [])]
theorem tree382 : Closed state382 := by
  apply closeTree state382 [state375] cert382
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree375
  · decide
def state418 := stateFrom [14, 2, 1, 0] 268509186 134402052
def cert418 : SearchTree := .node [(3, .node []), (8, .node []), (15, .node []), (18, .node []), (27, .node [])]
theorem tree418 : Closed state418 := by
  apply closeTree state418 [] cert418
  · simp
  · decide
def state438 := stateFrom [17, 2, 1, 0] 268509186 134402052
def cert438 : SearchTree := .node [(18, .node []), (24, .node [])]
theorem tree438 : Closed state438 := by
  apply closeTree state438 [] cert438
  · simp
  · decide
def state474 := stateFrom [18, 2, 1, 0] 268570626 134555652
def cert474 : SearchTree := .node [(3, .node []), (6, .node []), (10, .node []), (14, .node []), (19, .node []), (25, .node [])]
theorem tree474 : Closed state474 := by
  apply closeTree state474 [] cert474
  · simp
  · decide
def state506 := stateFrom [19, 2, 1, 0] 268699650 134878212
def cert506 : SearchTree := .node [(3, .node []), (8, .node [(13, .node [(23, .node [(17, .node [])])])]), (13, .node []), (20, .node []), (25, .node [])]
theorem tree506 : Closed state506 := by
  apply closeTree state506 [] cert506
  · simp
  · decide
def state534 := stateFrom [20, 2, 1, 0] 268960770 135531012
def cert534 : SearchTree := .node [(3, .node []), (12, .node []), (21, .node [])]
theorem tree534 : Closed state534 := by
  apply closeTree state534 [] cert534
  · simp
  · decide
def state556 := stateFrom [21, 2, 1, 0] 269484546 136840452
def cert556 : SearchTree := .node [(3, .node []), (22, .node []), (26, .node [])]
theorem tree556 : Closed state556 := by
  apply closeTree state556 [] cert556
  · simp
  · decide
def state586 := stateFrom [22, 2, 1, 0] 270532866 139461252
def cert586 : SearchTree := .node [(3, .node []), (10, .node []), (12, .node []), (14, .node []), (23, .node [])]
theorem tree586 : Closed state586 := by
  apply closeTree state586 [] cert586
  · simp
  · decide
def state626 := stateFrom [28, 24, 9, 23, 2, 1, 0] 272679042 263718780
def cert626 : SearchTree := .node [(6, .node []), (13, .node [(21, .node [])]), (21, .node []), (27, .node [])]
theorem tree626 : Closed state626 := by
  apply closeTree state626 [] cert626
  · simp
  · decide
def state627 := stateFrom [24, 9, 23, 2, 1, 0] 272679042 162530148
def cert627 : SearchTree := .node [(7, .node [(6, .node []), (21, .node [])]), (14, .node [(13, .node [(21, .node [(6, .node [])])]), (21, .node [])]), (28, .hole 0)]
theorem tree627 : Closed state627 := by
  apply closeTree state627 [state626] cert627
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree626
  · decide
def state629 := stateFrom [9, 23, 2, 1, 0] 272679042 145752900
def cert629 : SearchTree := .node [(24, .hole 0)]
theorem tree629 : Closed state629 := by
  apply closeTree state629 [state627] cert629
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree627
  · decide
def state638 := stateFrom [23, 2, 1, 0] 272629890 144703812
def cert638 : SearchTree := .node [(3, .node []), (9, .hole 0), (24, .node []), (27, .node [])]
theorem tree638 : Closed state638 := by
  apply closeTree state638 [state629] cert638
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree629
  · decide
def state663 := stateFrom [24, 2, 1, 0] 276824130 155189412
def cert663 : SearchTree := .node [(3, .node []), (8, .node []), (13, .node []), (18, .node []), (25, .node [])]
theorem tree663 : Closed state663 := by
  apply closeTree state663 [] cert663
  · simp
  · decide
end E34C.Sorted29

namespace E34C.Sorted29
set_option maxRecDepth 10000
def state691 := stateFrom [25, 2, 1, 0] 285212706 176160852
def cert691 : SearchTree := .node [(3, .node []), (7, .node []), (20, .node []), (26, .node [])]
theorem tree691 : Closed state691 := by
  apply closeTree state691 [] cert691
  · simp
  · decide
def state725 := stateFrom [26, 2, 1, 0] 301989906 218103852
def cert725 : SearchTree := .node [(3, .node []), (6, .node []), (14, .node []), (22, .node []), (27, .node [])]
theorem tree725 : Closed state725 := by
  apply closeTree state725 [] cert725
  · simp
  · decide
def state751 := stateFrom [27, 2, 1, 0] 335544330 167772180
def cert751 : SearchTree := .node [(5, .node []), (24, .node [])]
theorem tree751 : Closed state751 := by
  apply closeTree state751 [] cert751
  · simp
  · decide
def state752 := stateFrom [2, 1, 0] 268435458 134217732
def cert752 : SearchTree := .node [(4, .node [(5, .node [(18, .node [])]), (7, .node []), (18, .node []), (19, .node [])]), (5, .hole 0), (6, .hole 1), (7, .hole 2), (8, .hole 3), (9, .hole 4), (10, .hole 5), (11, .hole 6), (12, .hole 7), (13, .hole 8), (14, .hole 9), (17, .hole 10), (18, .hole 11), (19, .hole 12), (20, .hole 13), (21, .hole 14), (22, .hole 15), (23, .hole 16), (24, .hole 17), (25, .hole 18), (26, .hole 19), (27, .hole 20)]
theorem tree752 : Closed state752 := by
  apply closeTree state752 [state77, state103, state146, state191, state228, state267, state300, state332, state382, state418, state438, state474, state506, state534, state556, state586, state638, state663, state691, state725, state751] cert752
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree77
    · exact tree103
    · exact tree146
    · exact tree191
    · exact tree228
    · exact tree267
    · exact tree300
    · exact tree332
    · exact tree382
    · exact tree418
    · exact tree438
    · exact tree474
    · exact tree506
    · exact tree534
    · exact tree556
    · exact tree586
    · exact tree638
    · exact tree663
    · exact tree691
    · exact tree725
    · exact tree751
  · decide
def state826 := stateFrom [7, 3, 1, 0] 411041862 104857752
def cert826 : SearchTree := .node [(5, .node []), (8, .node []), (9, .node [])]
theorem tree826 : Closed state826 := by
  apply closeTree state826 [] cert826
  · simp
  · decide
def state855 := stateFrom [9, 3, 1, 0] 404750598 76546632
def cert855 : SearchTree := .node [(11, .node [])]
theorem tree855 : Closed state855 := by
  apply closeTree state855 [] cert855
  · simp
  · decide
def state869 := stateFrom [10, 3, 1, 0] 403702278 71828616
def cert869 : SearchTree := .node [(12, .node [])]
theorem tree869 : Closed state869 := by
  apply closeTree state869 [] cert869
  · simp
  · decide
def state896 := stateFrom [11, 3, 1, 0] 403178502 69470472
def cert896 : SearchTree := .node [(12, .node [(13, .node [(19, .node [(18, .node [])])])]), (13, .node [])]
theorem tree896 : Closed state896 := by
  apply closeTree state896 [] cert896
  · simp
  · decide
def state910 := stateFrom [12, 3, 1, 0] 402917382 68293128
def cert910 : SearchTree := .node [(13, .node []), (14, .node []), (22, .node [])]
theorem tree910 : Closed state910 := by
  apply closeTree state910 [] cert910
  · simp
  · decide
def state923 := stateFrom [13, 3, 1, 0] 402788358 67707912
def cert923 : SearchTree := .node [(15, .node [])]
theorem tree923 : Closed state923 := by
  apply closeTree state923 [] cert923
  · simp
  · decide
def state940 := stateFrom [14, 3, 1, 0] 402726918 67422216
def cert940 : SearchTree := .node [(15, .node [])]
theorem tree940 : Closed state940 := by
  apply closeTree state940 [] cert940
  · simp
  · decide
def state977 := stateFrom [25, 27, 18, 17, 16, 3, 1, 0] 402702342 125779896
def cert977 : SearchTree := .node []
theorem tree977 : Closed state977 := by
  apply closeTree state977 [] cert977
  · simp
  · decide
def state978 := stateFrom [26, 27, 18, 17, 16, 3, 1, 0] 402702342 129974136
def cert978 : SearchTree := .node []
theorem tree978 : Closed state978 := by
  apply closeTree state978 [] cert978
  · simp
  · decide
def state979 := stateFrom [27, 18, 17, 16, 3, 1, 0] 402702342 85933608
def cert979 : SearchTree := .node [(12, .node [(25, .node [(11, .node [])])]), (13, .node [(25, .node [(11, .node [])]), (26, .node [(11, .node [])])]), (25, .hole 0), (26, .hole 1)]
theorem tree979 : Closed state979 := by
  apply closeTree state979 [state977, state978] cert979
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree977
    · exact tree978
  · decide
def state980 := stateFrom [18, 17, 16, 3, 1, 0] 402702342 67581960
def cert980 : SearchTree := .node [(27, .hole 0)]
theorem tree980 : Closed state980 := by
  apply closeTree state980 [state979] cert980
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree979
  · decide
def state986 := stateFrom [17, 16, 3, 1, 0] 402702342 67317768
def cert986 : SearchTree := .node [(18, .hole 0)]
theorem tree986 : Closed state986 := by
  apply closeTree state986 [state980] cert986
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree980
  · decide
def state997 := stateFrom [16, 3, 1, 0] 402702342 67182600
def cert997 : SearchTree := .node [(4, .node []), (17, .hole 0), (18, .node [])]
theorem tree997 : Closed state997 := by
  apply closeTree state997 [state986] cert997
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree986
  · decide
def state1019 := stateFrom [17, 3, 1, 0] 402726918 67293192
def cert1019 : SearchTree := .node [(4, .node []), (19, .node [])]
theorem tree1019 : Closed state1019 := by
  apply closeTree state1019 [] cert1019
  · simp
  · decide
def state1038 := stateFrom [18, 3, 1, 0] 402788358 67422216
def cert1038 : SearchTree := .node [(5, .node []), (19, .node []), (20, .node [])]
theorem tree1038 : Closed state1038 := by
  apply closeTree state1038 [] cert1038
  · simp
  · decide
def state1059 := stateFrom [19, 3, 1, 0] 402917382 67707912
def cert1059 : SearchTree := .node [(4, .node []), (17, .node []), (21, .node [])]
theorem tree1059 : Closed state1059 := by
  apply closeTree state1059 [] cert1059
  · simp
  · decide
def state1073 := stateFrom [20, 3, 1, 0] 403178502 68293128
def cert1073 : SearchTree := .node [(21, .node []), (22, .node [])]
theorem tree1073 : Closed state1073 := by
  apply closeTree state1073 [] cert1073
  · simp
  · decide
def state1098 := stateFrom [21, 3, 1, 0] 403702278 69470472
def cert1098 : SearchTree := .node [(12, .node [(22, .node [(9, .node [])])]), (22, .node [(23, .node [])]), (23, .node [])]
theorem tree1098 : Closed state1098 := by
  apply closeTree state1098 [] cert1098
  · simp
  · decide
def state1108 := stateFrom [22, 3, 1, 0] 404750598 71828616
def cert1108 : SearchTree := .node [(24, .node [])]
theorem tree1108 : Closed state1108 := by
  apply closeTree state1108 [] cert1108
  · simp
  · decide
def state1120 := stateFrom [23, 3, 1, 0] 406847622 76546632
def cert1120 : SearchTree := .node [(25, .node [])]
theorem tree1120 : Closed state1120 := by
  apply closeTree state1120 [] cert1120
  · simp
  · decide
def state1134 := stateFrom [24, 3, 1, 0] 411041862 85983528
def cert1134 : SearchTree := .node [(26, .node [])]
theorem tree1134 : Closed state1134 := by
  apply closeTree state1134 [] cert1134
  · simp
  · decide
def state1147 := stateFrom [25, 3, 1, 0] 419430438 104857752
def cert1147 : SearchTree := .node [(26, .node [])]
theorem tree1147 : Closed state1147 := by
  apply closeTree state1147 [] cert1147
  · simp
  · decide
def state1161 := stateFrom [26, 3, 1, 0] 436207638 75497544
def cert1161 : SearchTree := .node [(24, .node [])]
theorem tree1161 : Closed state1161 := by
  apply closeTree state1161 [] cert1161
  · simp
  · decide
def state1162 := stateFrom [3, 1, 0] 402653190 67108872
def cert1162 : SearchTree := .node [(6, .node [(4, .node []), (7, .node [(8, .node [])]), (8, .node [])]), (7, .hole 0), (8, .node [(10, .node [])]), (9, .hole 1), (10, .hole 2), (11, .hole 3), (12, .hole 4), (13, .hole 5), (14, .hole 6), (16, .hole 7), (17, .hole 8), (18, .hole 9), (19, .hole 10), (20, .hole 11), (21, .hole 12), (22, .hole 13), (23, .hole 14), (24, .hole 15), (25, .hole 16), (26, .hole 17)]
theorem tree1162 : Closed state1162 := by
  apply closeTree state1162 [state826, state855, state869, state896, state910, state923, state940, state997, state1019, state1038, state1059, state1073, state1098, state1108, state1120, state1134, state1147, state1161] cert1162
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree826
    · exact tree855
    · exact tree869
    · exact tree896
    · exact tree910
    · exact tree923
    · exact tree940
    · exact tree997
    · exact tree1019
    · exact tree1038
    · exact tree1059
    · exact tree1073
    · exact tree1098
    · exact tree1108
    · exact tree1120
    · exact tree1134
    · exact tree1147
    · exact tree1161
  · decide
def state1239 := stateFrom [9, 4, 1, 0] 337641738 51380784
def cert1239 : SearchTree := .node [(6, .node []), (7, .node [])]
theorem tree1239 : Closed state1239 := by
  apply closeTree state1239 [] cert1239
  · simp
  · decide
def state1256 := stateFrom [10, 4, 1, 0] 336593418 42468432
def cert1256 : SearchTree := .node [(7, .node [])]
theorem tree1256 : Closed state1256 := by
  apply closeTree state1256 [] cert1256
  · simp
  · decide
def state1267 := stateFrom [11, 4, 1, 0] 336069642 38013072
def cert1267 : SearchTree := .node []
theorem tree1267 : Closed state1267 := by
  apply closeTree state1267 [] cert1267
  · simp
  · decide
def state1277 := stateFrom [12, 4, 1, 0] 335808522 35787024
def cert1277 : SearchTree := .node []
theorem tree1277 : Closed state1277 := by
  apply closeTree state1277 [] cert1277
  · simp
  · decide
def state1288 := stateFrom [13, 4, 1, 0] 335679498 34677264
def cert1288 : SearchTree := .node []
theorem tree1288 : Closed state1288 := by
  apply closeTree state1288 [] cert1288
  · simp
  · decide
def state1298 := stateFrom [14, 4, 1, 0] 335618058 34128912
def cert1298 : SearchTree := .node []
theorem tree1298 : Closed state1298 := by
  apply closeTree state1298 [] cert1298
  · simp
  · decide
def state1314 := stateFrom [16, 4, 1, 0] 335593482 33763344
def cert1314 : SearchTree := .node [(18, .node []), (19, .node [])]
theorem tree1314 : Closed state1314 := by
  apply closeTree state1314 [] cert1314
  · simp
  · decide
def state1326 := stateFrom [18, 4, 1, 0] 335679498 33867792
def cert1326 : SearchTree := .node [(16, .node [])]
theorem tree1326 : Closed state1326 := by
  apply closeTree state1326 [] cert1326
  · simp
  · decide
def state1335 := stateFrom [19, 4, 1, 0] 335808522 34128912
def cert1335 : SearchTree := .node []
theorem tree1335 : Closed state1335 := by
  apply closeTree state1335 [] cert1335
  · simp
  · decide
def state1346 := stateFrom [20, 4, 1, 0] 336069642 34677264
def cert1346 : SearchTree := .node []
theorem tree1346 : Closed state1346 := by
  apply closeTree state1346 [] cert1346
  · simp
  · decide
def state1357 := stateFrom [21, 4, 1, 0] 336593418 35787024
def cert1357 : SearchTree := .node []
theorem tree1357 : Closed state1357 := by
  apply closeTree state1357 [] cert1357
  · simp
  · decide
def state1371 := stateFrom [22, 4, 1, 0] 337641738 38013072
def cert1371 : SearchTree := .node []
theorem tree1371 : Closed state1371 := by
  apply closeTree state1371 [] cert1371
  · simp
  · decide
def state1383 := stateFrom [23, 4, 1, 0] 339738762 42468432
def cert1383 : SearchTree := .node []
theorem tree1383 : Closed state1383 := by
  apply closeTree state1383 [] cert1383
  · simp
  · decide
def state1393 := stateFrom [24, 4, 1, 0] 343933002 51380784
def cert1393 : SearchTree := .node []
theorem tree1393 : Closed state1393 := by
  apply closeTree state1393 [] cert1393
  · simp
  · decide
def state1406 := stateFrom [25, 4, 1, 0] 352321578 35651856
def cert1406 : SearchTree := .node []
theorem tree1406 : Closed state1406 := by
  apply closeTree state1406 [] cert1406
  · simp
  · decide
def state1434 := stateFrom [27, 4, 1, 0] 335544330 176160852
def cert1434 : SearchTree := .node [(5, .node []), (7, .node []), (24, .node [])]
theorem tree1434 : Closed state1434 := by
  apply closeTree state1434 [] cert1434
  · simp
  · decide
end E34C.Sorted29
