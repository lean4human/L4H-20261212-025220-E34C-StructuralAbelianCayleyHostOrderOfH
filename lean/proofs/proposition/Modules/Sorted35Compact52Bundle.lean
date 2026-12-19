import Sorted35Compact50Bundle

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state29363 := stateFrom [13, 32, 14, 27, 1, 5, 0] 3225821232 21687259914
def cert29363 : SearchTree := .node [(8, .node []), (26, .node [])]
theorem tree29363 : Closed state29363 := by
  apply closeTree state29363 [] cert29363
  · simp
  · decide
def state29369 := stateFrom [17, 32, 14, 27, 1, 5, 0] 3225821232 21721896714
def cert29369 : SearchTree := .node [(12, .node []), (21, .node []), (34, .node [])]
theorem tree29369 : Closed state29369 := by
  apply closeTree state29369 [] cert29369
  · simp
  · decide
def state29385 := stateFrom [26, 30, 32, 14, 27, 1, 5, 0] 3225821232 30847620942
def cert29385 : SearchTree := .node [(34, .node [(21, .node [])])]
theorem tree29385 : Closed state29385 := by
  apply closeTree state29385 [] cert29385
  · simp
  · decide
def state29387 := stateFrom [30, 32, 14, 27, 1, 5, 0] 3225821232 30839228238
def cert29387 : SearchTree := .node [(8, .node [(34, .node [(21, .node [])])]), (12, .node [(26, .node [])]), (25, .node []), (26, .hole 0), (34, .node [])]
theorem tree29387 : Closed state29387 := by
  apply closeTree state29387 [state29385] cert29387
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree29385
  · decide
def state29389 := stateFrom [32, 14, 27, 1, 5, 0] 3225821232 21678277386
def cert29389 : SearchTree := .node [(4, .node [(8, .node [(34, .node [])]), (21, .node []), (26, .node [(34, .node [])]), (34, .node [])]), (13, .hole 0), (17, .hole 1), (30, .hole 2)]
theorem tree29389 : Closed state29389 := by
  apply closeTree state29389 [state29363, state29369, state29387] cert29389
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree29363
    · exact tree29369
    · exact tree29387
  · decide
def state29392 := stateFrom [14, 27, 1, 5, 0] 3225428016 17383310082
def cert29392 : SearchTree := .node [(32, .hole 0)]
theorem tree29392 : Closed state29392 := by
  apply closeTree state29392 [state29389] cert29392
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree29389
  · decide
def state29408 := stateFrom [27, 1, 5, 0] 3225428016 17381196546
def cert29408 : SearchTree := .node [(6, .node []), (14, .hole 0), (23, .node []), (32, .node [])]
theorem tree29408 : Closed state29408 := by
  apply closeTree state29408 [state29392] cert29408
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree29392
  · decide
def state29446 := stateFrom [28, 1, 5, 0] 3229618224 17582522754
def cert29446 : SearchTree := .node [(6, .node []), (13, .node [(33, .node [])]), (16, .node []), (24, .node []), (32, .node []), (33, .node [])]
theorem tree29446 : Closed state29446 := by
  apply closeTree state29446 [] cert29446
  · simp
  · decide
def state29484 := stateFrom [29, 1, 5, 0] 3238004784 17985175746
def cert29484 : SearchTree := .node [(6, .node []), (12, .node []), (15, .node []), (25, .node []), (33, .node []), (34, .node [])]
theorem tree29484 : Closed state29484 := by
  apply closeTree state29484 [] cert29484
  · simp
  · decide
def state29524 := stateFrom [33, 1, 5, 0] 3489661104 30064771086
def cert29524 : SearchTree := .node [(6, .node []), (8, .node []), (26, .node []), (29, .node [])]
theorem tree29524 : Closed state29524 := by
  apply closeTree state29524 [] cert29524
  · simp
  · decide
def state29553 := stateFrom [34, 1, 5, 0] 3758096496 25769803782
def cert29553 : SearchTree := .node [(7, .node []), (28, .node [])]
theorem tree29553 : Closed state29553 := by
  apply closeTree state29553 [] cert29553
  · simp
  · decide
def state29554 := stateFrom [1, 5, 0] 3221225520 17179869186
def cert29554 : SearchTree := .node [(2, .hole 0), (7, .node [(11, .node []), (12, .node []), (16, .node []), (32, .node []), (34, .node [])]), (8, .hole 1), (9, .hole 2), (10, .hole 3), (11, .hole 4), (12, .hole 5), (13, .hole 6), (14, .hole 7), (15, .hole 8), (16, .hole 9), (17, .hole 10), (18, .hole 11), (19, .hole 12), (21, .hole 13), (22, .hole 14), (23, .hole 15), (24, .hole 16), (25, .hole 17), (26, .hole 18), (27, .hole 19), (28, .hole 20), (29, .hole 21), (33, .hole 22), (34, .hole 23)]
theorem tree29554 : Closed state29554 := by
  apply closeTree state29554 [state27941, state28032, state28184, state28412, state28451, state28493, state28537, state28570, state28646, state28677, state28735, state28816, state28897, state28926, state28976, state29157, state29212, state29288, state29322, state29408, state29446, state29484, state29524, state29553] cert29554
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree27941
    · exact tree28032
    · exact tree28184
    · exact tree28412
    · exact tree28451
    · exact tree28493
    · exact tree28537
    · exact tree28570
    · exact tree28646
    · exact tree28677
    · exact tree28735
    · exact tree28816
    · exact tree28897
    · exact tree28926
    · exact tree28976
    · exact tree29157
    · exact tree29212
    · exact tree29288
    · exact tree29322
    · exact tree29408
    · exact tree29446
    · exact tree29484
    · exact tree29524
    · exact tree29553
  · decide
def state29637 := stateFrom [20, 4, 2, 5, 0] 22549561386 10738499604
def cert29637 : SearchTree := .node []
theorem tree29637 : Closed state29637 := by
  apply closeTree state29637 [] cert29637
  · simp
  · decide
def state29640 := stateFrom [23, 4, 2, 5, 0] 22551281706 10746204180
def cert29640 : SearchTree := .node []
theorem tree29640 : Closed state29640 := by
  apply closeTree state29640 [] cert29640
  · simp
  · decide
def state29647 := stateFrom [31, 4, 2, 5, 0] 23219667306 10804527636
def cert29647 : SearchTree := .node []
theorem tree29647 : Closed state29647 := by
  apply closeTree state29647 [] cert29647
  · simp
  · decide
def state29648 := stateFrom [4, 2, 5, 0] 22548578346 10737418260
def cert29648 : SearchTree := .node [(7, .node [(12, .node []), (23, .node [])]), (9, .node []), (11, .node []), (12, .node []), (18, .node []), (19, .node []), (20, .hole 0), (23, .hole 1), (31, .hole 2)]
theorem tree29648 : Closed state29648 := by
  apply closeTree state29648 [state29637, state29640, state29647] cert29648
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree29637
    · exact tree29640
    · exact tree29647
  · decide
def state29761 := stateFrom [11, 8, 2, 5, 0] 5435818536 9277802820
def cert29761 : SearchTree := .node [(34, .node [(9, .node [(18, .node [])]), (26, .node [])])]
theorem tree29761 : Closed state29761 := by
  apply closeTree state29761 [] cert29761
  · simp
  · decide
def state29789 := stateFrom [15, 8, 2, 5, 0] 5641347240 9295660356
def cert29789 : SearchTree := .node []
theorem tree29789 : Closed state29789 := by
  apply closeTree state29789 [] cert29789
  · simp
  · decide
def state29795 := stateFrom [17, 8, 2, 5, 0] 5436899880 9269809476
def cert29795 : SearchTree := .node []
theorem tree29795 : Closed state29795 := by
  apply closeTree state29795 [] cert29795
  · simp
  · decide
def state29802 := stateFrom [18, 8, 2, 5, 0] 5402854440 9265619268
def cert29802 : SearchTree := .node []
theorem tree29802 : Closed state29802 := by
  apply closeTree state29802 [] cert29802
  · simp
  · decide
def state29807 := stateFrom [19, 8, 2, 5, 0] 5385881640 9263726916
def cert29807 : SearchTree := .node []
theorem tree29807 : Closed state29807 := by
  apply closeTree state29807 [] cert29807
  · simp
  · decide
def state29830 := stateFrom [20, 8, 2, 5, 0] 5377495080 9262104900
def cert29830 : SearchTree := .node [(25, .node [(12, .node [(29, .node [])]), (18, .node [(1, .node []), (6, .node [])])])]
theorem tree29830 : Closed state29830 := by
  apply closeTree state29830 [] cert29830
  · simp
  · decide
def state29835 := stateFrom [22, 8, 2, 5, 0] 5371904040 9265619268
def cert29835 : SearchTree := .node []
theorem tree29835 : Closed state29835 := by
  apply closeTree state29835 [] cert29835
  · simp
  · decide
def state29840 := stateFrom [23, 8, 2, 5, 0] 5371904040 9269809476
def cert29840 : SearchTree := .node []
theorem tree29840 : Closed state29840 := by
  apply closeTree state29840 [] cert29840
  · simp
  · decide
def state29843 := stateFrom [25, 8, 2, 5, 0] 5377495080 9295660356
def cert29843 : SearchTree := .node []
theorem tree29843 : Closed state29843 := by
  apply closeTree state29843 [] cert29843
  · simp
  · decide
def state29845 := stateFrom [26, 8, 2, 5, 0] 5385881640 9330246468
def cert29845 : SearchTree := .node []
theorem tree29845 : Closed state29845 := by
  apply closeTree state29845 [] cert29845
  · simp
  · decide
def state29848 := stateFrom [27, 8, 2, 5, 0] 5402854440 9265226052
def cert29848 : SearchTree := .node []
theorem tree29848 : Closed state29848 := by
  apply closeTree state29848 [] cert29848
  · simp
  · decide
def state29850 := stateFrom [28, 8, 2, 5, 0] 5436899880 9537851844
def cert29850 : SearchTree := .node []
theorem tree29850 : Closed state29850 := by
  apply closeTree state29850 [] cert29850
  · simp
  · decide
def state29851 := stateFrom [33, 8, 2, 5, 0] 7549748280 9529459140
def cert29851 : SearchTree := .node []
theorem tree29851 : Closed state29851 := by
  apply closeTree state29851 [] cert29851
  · simp
  · decide
def state29852 := stateFrom [34, 8, 2, 5, 0] 5435818536 26440892742
def cert29852 : SearchTree := .node []
theorem tree29852 : Closed state29852 := by
  apply closeTree state29852 [] cert29852
  · simp
  · decide
def state29853 := stateFrom [8, 2, 5, 0] 5368709160 9261023556
def cert29853 : SearchTree := .node [(7, .node [(11, .node []), (12, .node [(31, .node [])])]), (9, .node []), (11, .hole 0), (12, .node []), (13, .node [(18, .node [])]), (15, .hole 1), (17, .hole 2), (18, .hole 3), (19, .hole 4), (20, .hole 5), (22, .hole 6), (23, .hole 7), (25, .hole 8), (26, .hole 9), (27, .hole 10), (28, .hole 11), (33, .hole 12), (34, .hole 13)]
theorem tree29853 : Closed state29853 := by
  apply closeTree state29853 [state29761, state29789, state29795, state29802, state29807, state29830, state29835, state29840, state29843, state29845, state29848, state29850, state29851, state29852] cert29853
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree29761
    · exact tree29789
    · exact tree29795
    · exact tree29802
    · exact tree29807
    · exact tree29830
    · exact tree29835
    · exact tree29840
    · exact tree29843
    · exact tree29845
    · exact tree29848
    · exact tree29850
    · exact tree29851
    · exact tree29852
  · decide
def state29895 := stateFrom [9, 2, 5, 0] 7516192824 8925479556
def cert29895 : SearchTree := .node [(6, .node []), (12, .node []), (13, .node []), (33, .node []), (34, .node [])]
theorem tree29895 : Closed state29895 := by
  apply closeTree state29895 [] cert29895
  · simp
  · decide
def state29942 := stateFrom [13, 7, 10, 2, 5, 0] 5922359400 9030346116
def cert29942 : SearchTree := .node [(3, .node [(9, .node []), (27, .node [])]), (6, .node [(9, .node [])]), (30, .node [(27, .node [])])]
theorem tree29942 : Closed state29942 := by
  apply closeTree state29942 [] cert29942
  · simp
  · decide
def state30002 := stateFrom [30, 26, 7, 10, 2, 5, 0] 5386078248 11252324244
def cert30002 : SearchTree := .node [(27, .node [])]
theorem tree30002 : Closed state30002 := by
  apply closeTree state30002 [] cert30002
  · simp
  · decide
end E34C.Sorted35

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state30003 := stateFrom [26, 7, 10, 2, 5, 0] 5386078248 9095366532
def cert30003 : SearchTree := .node [(3, .node [(22, .node []), (27, .node [])]), (11, .node [(27, .node [])]), (19, .node [(14, .node [])]), (30, .hole 0)]
theorem tree30003 : Closed state30003 := by
  apply closeTree state30003 [state30002] cert30003
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree30002
  · decide
def state30007 := stateFrom [7, 10, 2, 5, 0] 5368709160 9026143620
def cert30007 : SearchTree := .node [(11, .node []), (13, .hole 0), (22, .node [(3, .node [(18, .node [])]), (23, .node [(11, .node []), (18, .node [])])]), (26, .hole 1)]
theorem tree30007 : Closed state30007 := by
  apply closeTree state30007 [state29942, state30003] cert30007
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree29942
    · exact tree30003
  · decide
def state30053 := stateFrom [15, 10, 2, 5, 0] 5372911656 8758789380
def cert30053 : SearchTree := .node []
theorem tree30053 : Closed state30053 := by
  apply closeTree state30053 [] cert30053
  · simp
  · decide
def state30059 := stateFrom [16, 10, 2, 5, 0] 5907693672 8775077124
def cert30059 : SearchTree := .node []
theorem tree30059 : Closed state30059 := by
  apply closeTree state30059 [] cert30059
  · simp
  · decide
def state30063 := stateFrom [17, 10, 2, 5, 0] 5638226088 8766493956
def cert30063 : SearchTree := .node []
theorem tree30063 : Closed state30063 := by
  apply closeTree state30063 [] cert30063
  · simp
  · decide
def state30068 := stateFrom [22, 10, 2, 5, 0] 5378183208 8762303748
def cert30068 : SearchTree := .node []
theorem tree30068 : Closed state30068 := by
  apply closeTree state30068 [] cert30068
  · simp
  · decide
def state30071 := stateFrom [23, 10, 2, 5, 0] 5375025192 8766493956
def cert30071 : SearchTree := .node []
theorem tree30071 : Closed state30071 := by
  apply closeTree state30071 [] cert30071
  · simp
  · decide
def state30075 := stateFrom [24, 10, 2, 5, 0] 5375025192 8775077124
def cert30075 : SearchTree := .node []
theorem tree30075 : Closed state30075 := by
  apply closeTree state30075 [] cert30075
  · simp
  · decide
def state30076 := stateFrom [26, 10, 2, 5, 0] 5386078248 8826930948
def cert30076 : SearchTree := .node []
theorem tree30076 : Closed state30076 := by
  apply closeTree state30076 [] cert30076
  · simp
  · decide
def state30079 := stateFrom [33, 10, 2, 5, 0] 7524585528 9026143620
def cert30079 : SearchTree := .node []
theorem tree30079 : Closed state30079 := by
  apply closeTree state30079 [] cert30079
  · simp
  · decide
def state30080 := stateFrom [34, 10, 2, 5, 0] 5385488424 26474448198
def cert30080 : SearchTree := .node []
theorem tree30080 : Closed state30080 := by
  apply closeTree state30080 [] cert30080
  · simp
  · decide
def state30081 := stateFrom [10, 2, 5, 0] 5368709160 8757708036
def cert30081 : SearchTree := .node [(6, .node []), (7, .hole 0), (9, .node []), (11, .node []), (13, .node [(34, .node [(3, .node []), (11, .node [(25, .node [])])])]), (15, .hole 1), (16, .hole 2), (17, .hole 3), (22, .hole 4), (23, .hole 5), (24, .hole 6), (26, .hole 7), (33, .hole 8), (34, .hole 9)]
theorem tree30081 : Closed state30081 := by
  apply closeTree state30081 [state30007, state30053, state30059, state30063, state30068, state30071, state30075, state30076, state30079, state30080] cert30081
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree30007
    · exact tree30053
    · exact tree30059
    · exact tree30063
    · exact tree30068
    · exact tree30071
    · exact tree30075
    · exact tree30076
    · exact tree30079
    · exact tree30080
  · decide
def state30119 := stateFrom [11, 2, 5, 0] 5905580136 8673823236
def cert30119 : SearchTree := .node [(7, .node []), (14, .node []), (16, .node []), (17, .node []), (24, .node []), (31, .node [])]
theorem tree30119 : Closed state30119 := by
  apply closeTree state30119 [] cert30119
  · simp
  · decide
def state30154 := stateFrom [12, 2, 5, 0] 5637144744 8631882756
def cert30154 : SearchTree := .node [(9, .node []), (15, .node []), (17, .node []), (19, .node []), (20, .node [])]
theorem tree30154 : Closed state30154 := by
  apply closeTree state30154 [] cert30154
  · simp
  · decide
def state30213 := stateFrom [13, 2, 5, 0] 5502927144 8610916356
def cert30213 : SearchTree := .node [(7, .node []), (16, .node []), (18, .node [(34, .node [])]), (25, .node []), (29, .node [(34, .node [])]), (34, .node [])]
theorem tree30213 : Closed state30213 := by
  apply closeTree state30213 [] cert30213
  · simp
  · decide
def state30245 := stateFrom [14, 2, 5, 0] 5435818536 8600440836
def cert30245 : SearchTree := .node [(11, .node []), (17, .node []), (19, .node []), (20, .node []), (22, .node []), (34, .node [])]
theorem tree30245 : Closed state30245 := by
  apply closeTree state30245 [] cert30245
  · simp
  · decide
def state30302 := stateFrom [20, 15, 2, 5, 0] 5402657832 8595218436
def cert30302 : SearchTree := .node []
theorem tree30302 : Closed state30302 := by
  apply closeTree state30302 [] cert30302
  · simp
  · decide
def state30307 := stateFrom [26, 15, 2, 5, 0] 5419043880 8664441348
def cert30307 : SearchTree := .node []
theorem tree30307 : Closed state30307 := by
  apply closeTree state30307 [] cert30307
  · simp
  · decide
def state30310 := stateFrom [27, 15, 2, 5, 0] 5410657320 8729436420
def cert30310 : SearchTree := .node []
theorem tree30310 : Closed state30310 := by
  apply closeTree state30310 [] cert30310
  · simp
  · decide
def state30313 := stateFrom [29, 15, 2, 5, 0] 5538596136 9148868676
def cert30313 : SearchTree := .node []
theorem tree30313 : Closed state30313 := by
  apply closeTree state30313 [] cert30313
  · simp
  · decide
def state30316 := stateFrom [34, 15, 2, 5, 0] 5402854440 26311958598
def cert30316 : SearchTree := .node []
theorem tree30316 : Closed state30316 := by
  apply closeTree state30316 [] cert30316
  · simp
  · decide
def state30317 := stateFrom [15, 2, 5, 0] 5402264616 8595218436
def cert30317 : SearchTree := .node [(7, .node [(12, .node [(3, .node [(28, .node []), (33, .node [])])])]), (12, .node []), (18, .node [(34, .node [])]), (20, .hole 0), (26, .hole 1), (27, .hole 2), (29, .hole 3), (34, .hole 4)]
theorem tree30317 : Closed state30317 := by
  apply closeTree state30317 [state30302, state30307, state30310, state30313, state30316] cert30317
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree30302
    · exact tree30307
    · exact tree30310
    · exact tree30313
    · exact tree30316
  · decide
def state30351 := stateFrom [16, 2, 5, 0] 5385488424 8592637956
def cert30351 : SearchTree := .node [(13, .node []), (19, .node []), (26, .node []), (27, .node []), (34, .node [])]
theorem tree30351 : Closed state30351 := by
  apply closeTree state30351 [] cert30351
  · simp
  · decide
def state30380 := stateFrom [17, 2, 5, 0] 5377101864 8591409156
def cert30380 : SearchTree := .node [(7, .node []), (14, .node []), (25, .node []), (27, .node []), (29, .node []), (31, .node [])]
theorem tree30380 : Closed state30380 := by
  apply closeTree state30380 [] cert30380
  · simp
  · decide
def state30423 := stateFrom [18, 2, 5, 0] 5372911656 8590917636
def cert30423 : SearchTree := .node [(7, .node [(15, .node [])]), (12, .node []), (15, .node [(26, .node [])]), (24, .node []), (26, .node [])]
theorem tree30423 : Closed state30423 := by
  apply closeTree state30423 [] cert30423
  · simp
  · decide
def state30473 := stateFrom [19, 2, 5, 0] 5370822696 8590917636
def cert30473 : SearchTree := .node [(7, .node []), (13, .node []), (16, .node []), (22, .node []), (24, .node []), (28, .node []), (34, .node [])]
theorem tree30473 : Closed state30473 := by
  apply closeTree state30473 [] cert30473
  · simp
  · decide
def state30502 := stateFrom [22, 2, 5, 0] 5369102376 8595218436
def cert30502 : SearchTree := .node [(12, .node []), (19, .node []), (25, .node []), (27, .node []), (34, .node [])]
theorem tree30502 : Closed state30502 := by
  apply closeTree state30502 [] cert30502
  · simp
  · decide
def state30540 := stateFrom [23, 2, 5, 0] 5369102376 8600440836
def cert30540 : SearchTree := .node [(6, .node []), (7, .node []), (20, .node []), (28, .node []), (34, .node [])]
theorem tree30540 : Closed state30540 := by
  apply closeTree state30540 [] cert30540
  · simp
  · decide
def state30575 := stateFrom [24, 2, 5, 0] 5369298984 8610916356
def cert30575 : SearchTree := .node [(7, .node []), (18, .node []), (27, .node []), (29, .node [(34, .node [])]), (34, .node [])]
theorem tree30575 : Closed state30575 := by
  apply closeTree state30575 [] cert30575
  · simp
  · decide
end E34C.Sorted35
