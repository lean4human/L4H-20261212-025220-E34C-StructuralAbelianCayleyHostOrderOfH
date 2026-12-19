import Sorted35Compact12Bundle

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state7290 := stateFrom [31, 30, 3, 1, 0] 26575110342 7650410808
def cert7290 : SearchTree := .node [(32, .node [(6, .node [(12, .node []), (13, .node [])])])]
theorem tree7290 : Closed state7290 := by
  apply closeTree state7290 [] cert7290
  · simp
  · decide
def state7292 := stateFrom [30, 3, 1, 0] 26306674758 5502927144
def cert7292 : SearchTree := .node [(4, .node []), (5, .node []), (9, .node []), (28, .node []), (31, .hole 0), (32, .node [])]
theorem tree7292 : Closed state7292 := by
  apply closeTree state7292 [state7290] cert7292
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree7290
  · decide
def state7339 := stateFrom [31, 3, 1, 0] 26843545638 6710886552
def cert7339 : SearchTree := .node [(4, .node []), (8, .node []), (17, .node []), (26, .node []), (29, .node []), (32, .node [])]
theorem tree7339 : Closed state7339 := by
  apply closeTree state7339 [] cert7339
  · simp
  · decide
def state7386 := stateFrom [32, 3, 1, 0] 27917287446 4831838280
def cert7386 : SearchTree := .node [(7, .node []), (8, .node []), (17, .node []), (27, .node []), (28, .node []), (30, .node [])]
theorem tree7386 : Closed state7386 := by
  apply closeTree state7386 [] cert7386
  · simp
  · decide
def state7387 := stateFrom [3, 1, 0] 25769803782 4294967304
def cert7387 : SearchTree := .node [(6, .hole 0), (7, .hole 1), (8, .hole 2), (9, .hole 3), (10, .hole 4), (11, .hole 5), (12, .hole 6), (13, .hole 7), (14, .hole 8), (15, .hole 9), (16, .hole 10), (17, .node [(4, .node []), (5, .node []), (10, .node []), (15, .node []), (18, .node []), (22, .node [])]), (19, .hole 11), (20, .hole 12), (21, .hole 13), (22, .hole 14), (23, .hole 15), (24, .hole 16), (25, .hole 17), (26, .hole 18), (27, .hole 19), (28, .hole 20), (29, .hole 21), (30, .hole 22), (31, .hole 23), (32, .hole 24)]
theorem tree7387 : Closed state7387 := by
  apply closeTree state7387 [state5173, state5254, state5315, state5424, state5493, state5622, state5715, state5822, state5904, state5994, state6054, state6295, state6338, state6406, state6553, state6655, state6739, state6859, state6924, state7020, state7147, state7226, state7292, state7339, state7386] cert7387
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree5173
    · exact tree5254
    · exact tree5315
    · exact tree5424
    · exact tree5493
    · exact tree5622
    · exact tree5715
    · exact tree5822
    · exact tree5904
    · exact tree5994
    · exact tree6054
    · exact tree6295
    · exact tree6338
    · exact tree6406
    · exact tree6553
    · exact tree6655
    · exact tree6739
    · exact tree6859
    · exact tree6924
    · exact tree7020
    · exact tree7147
    · exact tree7226
    · exact tree7292
    · exact tree7339
    · exact tree7386
  · decide
def state7462 := stateFrom [30, 28, 6, 5, 8, 4, 1, 0] 30333206670 4023435120
def cert7462 : SearchTree := .node []
theorem tree7462 : Closed state7462 := by
  apply closeTree state7462 [] cert7462
  · simp
  · decide
def state7463 := stateFrom [31, 28, 6, 5, 8, 4, 1, 0] 30333206670 4023435120
def cert7463 : SearchTree := .node []
theorem tree7463 : Closed state7463 := by
  apply closeTree state7463 [] cert7463
  · simp
  · decide
def state7464 := stateFrom [28, 6, 5, 8, 4, 1, 0] 30333206670 3922770288
def cert7464 : SearchTree := .node [(25, .node [(30, .node []), (31, .node [])]), (26, .node [(30, .node []), (31, .node [])]), (27, .node [(31, .node [])]), (30, .hole 0), (31, .hole 1)]
theorem tree7464 : Closed state7464 := by
  apply closeTree state7464 [state7462, state7463] cert7464
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree7462
    · exact tree7463
  · decide
def state7465 := stateFrom [6, 5, 8, 4, 1, 0] 30333206670 3892314480
def cert7465 : SearchTree := .node [(28, .hole 0)]
theorem tree7465 : Closed state7465 := by
  apply closeTree state7465 [state7464] cert7465
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree7464
  · decide
def state7497 := stateFrom [5, 8, 4, 1, 0] 21743272074 3355443504
def cert7497 : SearchTree := .node [(6, .hole 0), (11, .node [(28, .node [(21, .node [(31, .node [])]), (31, .node [])])])]
theorem tree7497 : Closed state7497 := by
  apply closeTree state7497 [state7465] cert7497
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree7465
  · decide
def state7562 := stateFrom [11, 8, 4, 1, 0] 21743272074 2332036368
def cert7562 : SearchTree := .node [(25, .node [])]
theorem tree7562 : Closed state7562 := by
  apply closeTree state7562 [] cert7562
  · simp
  · decide
def state7575 := stateFrom [18, 8, 4, 1, 0] 21778941066 2282094864
def cert7575 : SearchTree := .node []
theorem tree7575 : Closed state7575 := by
  apply closeTree state7575 [] cert7575
  · simp
  · decide
def state7581 := stateFrom [24, 8, 4, 1, 0] 21744943242 2306873616
def cert7581 : SearchTree := .node []
theorem tree7581 : Closed state7581 := by
  apply closeTree state7581 [] cert7581
  · simp
  · decide
def state7584 := stateFrom [25, 8, 4, 1, 0] 21745778826 2332036368
def cert7584 : SearchTree := .node []
theorem tree7584 : Closed state7584 := by
  apply closeTree state7584 [] cert7584
  · simp
  · decide
def state7587 := stateFrom [30, 8, 4, 1, 0] 21814583946 3892314480
def cert7587 : SearchTree := .node []
theorem tree7587 : Closed state7587 := by
  apply closeTree state7587 [] cert7587
  · simp
  · decide
def state7588 := stateFrom [8, 4, 1, 0] 21743272074 2281701648
def cert7588 : SearchTree := .node [(5, .hole 0), (6, .node []), (9, .node [(10, .node []), (11, .node [(30, .node [])])]), (10, .node [(11, .node [])]), (11, .hole 1), (15, .node []), (18, .hole 2), (24, .hole 3), (25, .hole 4), (30, .hole 5)]
theorem tree7588 : Closed state7588 := by
  apply closeTree state7588 [state7497, state7562, state7575, state7581, state7584, state7587] cert7588
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree7497
    · exact tree7562
    · exact tree7575
    · exact tree7581
    · exact tree7584
    · exact tree7587
  · decide
def state7613 := stateFrom [32, 7, 6, 9, 4, 1, 0] 30198989070 4135589616
def cert7613 : SearchTree := .node [(29, .node []), (30, .node [])]
theorem tree7613 : Closed state7613 := by
  apply closeTree state7613 [] cert7613
  · simp
  · decide
def state7614 := stateFrom [7, 6, 9, 4, 1, 0] 30198989070 4093641456
def cert7614 : SearchTree := .node [(27, .node [(25, .node [(30, .node [])]), (26, .node []), (29, .node []), (30, .node [])]), (32, .hole 0)]
theorem tree7614 : Closed state7614 := by
  apply closeTree state7614 [state7613] cert7614
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree7613
  · decide
def state7624 := stateFrom [6, 9, 4, 1, 0] 30198989070 3825205872
def cert7624 : SearchTree := .node [(7, .hole 0)]
theorem tree7624 : Closed state7624 := by
  apply closeTree state7624 [state7614] cert7624
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree7614
  · decide
def state7668 := stateFrom [9, 4, 1, 0] 21609054474 3288334896
def cert7668 : SearchTree := .node [(6, .hole 0), (7, .node []), (10, .node []), (11, .node []), (12, .node []), (31, .node [])]
theorem tree7668 : Closed state7668 := by
  apply closeTree state7668 [state7624] cert7668
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree7624
  · decide
def state7712 := stateFrom [10, 4, 1, 0] 21541945866 2717910096
def cert7712 : SearchTree := .node [(7, .node []), (11, .node []), (13, .node []), (19, .node []), (30, .node [])]
theorem tree7712 : Closed state7712 := by
  apply closeTree state7712 [] cert7712
  · simp
  · decide
def state7750 := stateFrom [11, 4, 1, 0] 21508391946 2432698512
def cert7750 : SearchTree := .node [(5, .node []), (9, .node []), (14, .node []), (21, .node []), (29, .node [])]
theorem tree7750 : Closed state7750 := by
  apply closeTree state7750 [] cert7750
  · simp
  · decide
def state7810 := stateFrom [12, 4, 1, 0] 21491615754 2290094352
def cert7810 : SearchTree := .node [(5, .node []), (7, .node []), (9, .node []), (13, .node []), (15, .node []), (23, .node []), (26, .node []), (28, .node [])]
theorem tree7810 : Closed state7810 := by
  apply closeTree state7810 [] cert7810
  · simp
  · decide
def state7863 := stateFrom [13, 4, 1, 0] 21483229194 2218795536
def cert7863 : SearchTree := .node [(5, .node []), (10, .node []), (14, .node []), (15, .node [(16, .node [])]), (16, .node []), (25, .node []), (27, .node [])]
theorem tree7863 : Closed state7863 := by
  apply closeTree state7863 [] cert7863
  · simp
  · decide
def state7918 := stateFrom [15, 14, 4, 1, 0] 21495818250 2184234000
def cert7918 : SearchTree := .node [(26, .node [(34, .node [(10, .node [])])]), (27, .node [(34, .node [(10, .node [])])])]
theorem tree7918 : Closed state7918 := by
  apply closeTree state7918 [] cert7918
  · simp
  · decide
def state7943 := stateFrom [26, 14, 4, 1, 0] 21487431690 2250262032
def cert7943 : SearchTree := .node [(27, .node [(12, .node []), (34, .node [(10, .node [])])])]
theorem tree7943 : Closed state7943 := by
  apply closeTree state7943 [] cert7943
  · simp
  · decide
end E34C.Sorted35

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state7947 := stateFrom [14, 4, 1, 0] 21479038986 2183152656
def cert7947 : SearchTree := .node [(5, .node []), (9, .node []), (11, .node []), (15, .hole 0), (16, .node []), (17, .node []), (26, .hole 1), (27, .node [])]
theorem tree7947 : Closed state7947 := by
  apply closeTree state7947 [state7918, state7943] cert7947
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree7918
    · exact tree7943
  · decide
def state7983 := stateFrom [15, 4, 1, 0] 21476950026 2165344272
def cert7983 : SearchTree := .node [(5, .node []), (7, .node []), (16, .node []), (18, .node []), (27, .node []), (29, .node [])]
theorem tree7983 : Closed state7983 := by
  apply closeTree state7983 [] cert7983
  · simp
  · decide
def state8039 := stateFrom [16, 4, 1, 0] 21475917834 2156466192
def cert8039 : SearchTree := .node [(5, .node []), (10, .node []), (17, .node []), (18, .node [(19, .node [])]), (19, .node []), (24, .node []), (31, .node [])]
theorem tree8039 : Closed state8039 := by
  apply closeTree state8039 [] cert8039
  · simp
  · decide
def state8090 := stateFrom [17, 4, 1, 0] 21475426314 2152079376
def cert8090 : SearchTree := .node [(5, .node []), (7, .node []), (11, .node []), (14, .node []), (15, .node []), (18, .node []), (23, .node [])]
theorem tree8090 : Closed state8090 := by
  apply closeTree state8090 [] cert8090
  · simp
  · decide
def state8151 := stateFrom [21, 19, 4, 1, 0] 30065164302 2151268368
def cert8151 : SearchTree := .node [(22, .node [(32, .node [(14, .node []), (15, .node [(30, .node []), (31, .node [])]), (30, .node []), (31, .node [])])])]
theorem tree8151 : Closed state8151 := by
  apply closeTree state8151 [] cert8151
  · simp
  · decide
def state8164 := stateFrom [19, 4, 1, 0] 21475229706 2149154832
def cert8164 : SearchTree := .node [(5, .node []), (6, .node []), (16, .node []), (21, .hole 0), (22, .node []), (29, .node [])]
theorem tree8164 : Closed state8164 := by
  apply closeTree state8164 [state8151] cert8164
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree8151
  · decide
def state8222 := stateFrom [6, 21, 4, 1, 0] 30065852430 3760603248
def cert8222 : SearchTree := .node [(19, .node [])]
theorem tree8222 : Closed state8222 := by
  apply closeTree state8222 [] cert8222
  · simp
  · decide
def state8233 := stateFrom [19, 21, 4, 1, 0] 30065852430 2150580240
def cert8233 : SearchTree := .node []
theorem tree8233 : Closed state8233 := by
  apply closeTree state8233 [] cert8233
  · simp
  · decide
def state8241 := stateFrom [23, 21, 4, 1, 0] 30066442254 2162585616
def cert8241 : SearchTree := .node [(24, .node [])]
theorem tree8241 : Closed state8241 := by
  apply closeTree state8241 [] cert8241
  · simp
  · decide
def state8245 := stateFrom [24, 21, 4, 1, 0] 21475917834 2175162384
def cert8245 : SearchTree := .node []
theorem tree8245 : Closed state8245 := by
  apply closeTree state8245 [] cert8245
  · simp
  · decide
def state8251 := stateFrom [21, 4, 1, 0] 21475917834 2149990416
def cert8251 : SearchTree := .node [(5, .node [(6, .node []), (24, .node [(15, .node []), (32, .node [(12, .node [])]), (34, .node [(14, .node [])])])]), (6, .hole 0), (19, .hole 1), (23, .hole 2), (24, .hole 3)]
theorem tree8251 : Closed state8251 := by
  apply closeTree state8251 [state8222, state8233, state8241, state8245] cert8251
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree8222
    · exact tree8233
    · exact tree8241
    · exact tree8245
  · decide
def state8291 := stateFrom [22, 4, 1, 0] 21476950026 2152079376
def cert8291 : SearchTree := .node [(6, .node []), (7, .node []), (19, .node []), (23, .node []), (24, .node []), (25, .node [])]
theorem tree8291 : Closed state8291 := by
  apply closeTree state8291 [] cert8291
  · simp
  · decide
def state8334 := stateFrom [23, 4, 1, 0] 21479038986 2156466192
def cert8334 : SearchTree := .node [(5, .node []), (6, .node []), (10, .node []), (17, .node []), (21, .node []), (26, .node [])]
theorem tree8334 : Closed state8334 := by
  apply closeTree state8334 [] cert8334
  · simp
  · decide
def state8393 := stateFrom [22, 24, 4, 1, 0] 30073557006 2171660304
def cert8393 : SearchTree := .node []
theorem tree8393 : Closed state8393 := by
  apply closeTree state8393 [] cert8393
  · simp
  · decide
def state8397 := stateFrom [25, 24, 4, 1, 0] 21485342730 2198899728
def cert8397 : SearchTree := .node []
theorem tree8397 : Closed state8397 := by
  apply closeTree state8397 [] cert8397
  · simp
  · decide
def state8399 := stateFrom [26, 24, 4, 1, 0] 30077366286 2266009104
def cert8399 : SearchTree := .node []
theorem tree8399 : Closed state8399 := by
  apply closeTree state8399 [] cert8399
  · simp
  · decide
def state8401 := stateFrom [27, 24, 4, 1, 0] 21483229194 2366671632
def cert8401 : SearchTree := .node []
theorem tree8401 : Closed state8401 := by
  apply closeTree state8401 [] cert8401
  · simp
  · decide
def state8404 := stateFrom [24, 4, 1, 0] 21483229194 2165344272
def cert8404 : SearchTree := .node [(5, .node [(21, .node [])]), (6, .node []), (7, .node []), (14, .node []), (16, .node []), (21, .node [(22, .node [])]), (22, .hole 0), (25, .hole 1), (26, .hole 2), (27, .hole 3)]
theorem tree8404 : Closed state8404 := by
  apply closeTree state8404 [state8393, state8397, state8399, state8401] cert8404
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree8393
    · exact tree8397
    · exact tree8399
    · exact tree8401
  · decide
def state8449 := stateFrom [25, 4, 1, 0] 21491615754 2183152656
def cert8449 : SearchTree := .node [(5, .node []), (7, .node []), (22, .node []), (26, .node [(27, .node []), (28, .node [])]), (27, .node []), (28, .node [])]
theorem tree8449 : Closed state8449 := by
  apply closeTree state8449 [] cert8449
  · simp
  · decide
def state8501 := stateFrom [16, 26, 4, 1, 0] 21516784650 2220466704
def cert8501 : SearchTree := .node []
theorem tree8501 : Closed state8501 := by
  apply closeTree state8501 [] cert8501
  · simp
  · decide
def state8507 := stateFrom [23, 26, 4, 1, 0] 21508981770 2227188240
def cert8507 : SearchTree := .node []
theorem tree8507 : Closed state8507 := by
  apply closeTree state8507 [] cert8507
  · simp
  · decide
def state8511 := stateFrom [27, 26, 4, 1, 0] 21516784650 2353013520
def cert8511 : SearchTree := .node []
theorem tree8511 : Closed state8511 := by
  apply closeTree state8511 [] cert8511
  · simp
  · decide
def state8513 := stateFrom [29, 26, 4, 1, 0] 21508391946 3024102096
def cert8513 : SearchTree := .node []
theorem tree8513 : Closed state8513 := by
  apply closeTree state8513 [] cert8513
  · simp
  · decide
def state8514 := stateFrom [26, 4, 1, 0] 21508391946 2218795536
def cert8514 : SearchTree := .node [(7, .node [(23, .node [(19, .node [])])]), (14, .node [(15, .node [(34, .node [])])]), (15, .node [(27, .node [])]), (16, .hole 0), (23, .hole 1), (27, .hole 2), (29, .hole 3)]
theorem tree8514 : Closed state8514 := by
  apply closeTree state8514 [state8501, state8507, state8511, state8513] cert8514
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree8501
    · exact tree8507
    · exact tree8511
    · exact tree8513
  · decide
def state8548 := stateFrom [27, 4, 1, 0] 21541945866 2290094352
def cert8548 : SearchTree := .node [(5, .node []), (13, .node []), (18, .node []), (24, .node []), (30, .node [])]
theorem tree8548 : Closed state8548 := by
  apply closeTree state8548 [] cert8548
  · simp
  · decide
def state8595 := stateFrom [12, 28, 4, 1, 0] 21609644298 2441091216
def cert8595 : SearchTree := .node [(31, .node [(8, .node [(24, .node [])]), (16, .node [(24, .node [])]), (19, .node [])])]
theorem tree8595 : Closed state8595 := by
  apply closeTree state8595 [] cert8595
  · simp
  · decide
end E34C.Sorted35
