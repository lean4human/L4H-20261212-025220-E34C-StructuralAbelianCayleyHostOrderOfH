import Sorted35Compact48Bundle

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state28355 := stateFrom [17, 32, 14, 10, 1, 5, 0] 3225821232 21990332298
def cert28355 : SearchTree := .node [(12, .node []), (21, .node []), (34, .node [])]
theorem tree28355 : Closed state28355 := by
  apply closeTree state28355 [] cert28355
  · simp
  · decide
def state28370 := stateFrom [26, 30, 32, 14, 10, 1, 5, 0] 3225821232 30848702286
def cert28370 : SearchTree := .node [(34, .node [(21, .node [])])]
theorem tree28370 : Closed state28370 := by
  apply closeTree state28370 [] cert28370
  · simp
  · decide
def state28372 := stateFrom [30, 32, 14, 10, 1, 5, 0] 3225821232 30840309582
def cert28372 : SearchTree := .node [(8, .node [(34, .node [(21, .node [])])]), (12, .node [(26, .node [])]), (25, .node []), (26, .hole 0), (34, .node [])]
theorem tree28372 : Closed state28372 := by
  apply closeTree state28372 [state28370] cert28372
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree28370
  · decide
def state28374 := stateFrom [32, 14, 10, 1, 5, 0] 3225821232 21711832842
def cert28374 : SearchTree := .node [(4, .node [(8, .node [(34, .node [])]), (21, .node []), (26, .node [(34, .node [])]), (34, .node [])]), (13, .hole 0), (17, .hole 1), (30, .hole 2)]
theorem tree28374 : Closed state28374 := by
  apply closeTree state28374 [state28350, state28355, state28372] cert28374
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree28350
    · exact tree28355
    · exact tree28372
  · decide
def state28377 := stateFrom [14, 10, 1, 5, 0] 3225428016 17282647554
def cert28377 : SearchTree := .node [(32, .hole 0)]
theorem tree28377 : Closed state28377 := by
  apply closeTree state28377 [state28374] cert28377
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree28374
  · decide
def state28404 := stateFrom [23, 10, 1, 5, 0] 3225428016 17289319938
def cert28404 : SearchTree := .node []
theorem tree28404 : Closed state28404 := by
  apply closeTree state28404 [] cert28404
  · simp
  · decide
def state28405 := stateFrom [24, 10, 1, 5, 0] 3231731760 17297903106
def cert28405 : SearchTree := .node []
theorem tree28405 : Closed state28405 := by
  apply closeTree state28405 [] cert28405
  · simp
  · decide
def state28406 := stateFrom [28, 10, 1, 5, 0] 3355836720 17557362306
def cert28406 : SearchTree := .node []
theorem tree28406 : Closed state28406 := by
  apply closeTree state28406 [] cert28406
  · simp
  · decide
def state28409 := stateFrom [32, 10, 1, 5, 0] 3225428016 21709719306
def cert28409 : SearchTree := .node []
theorem tree28409 : Closed state28409 := by
  apply closeTree state28409 [] cert28409
  · simp
  · decide
def state28410 := stateFrom [33, 10, 1, 5, 0] 7524585528 26138904198
def cert28410 : SearchTree := .node []
theorem tree28410 : Closed state28410 := by
  apply closeTree state28410 [] cert28410
  · simp
  · decide
def state28411 := stateFrom [34, 10, 1, 5, 0] 11827939380 17817404994
def cert28411 : SearchTree := .node []
theorem tree28411 : Closed state28411 := by
  apply closeTree state28411 [] cert28411
  · simp
  · decide
def state28412 := stateFrom [10, 1, 5, 0] 3221225520 17280534018
def cert28412 : SearchTree := .node [(6, .hole 0), (7, .node []), (8, .node []), (12, .node []), (13, .node []), (14, .hole 1), (15, .node []), (16, .node []), (21, .node []), (22, .node []), (23, .hole 2), (24, .hole 3), (28, .hole 4), (32, .hole 5), (33, .hole 6), (34, .hole 7)]
theorem tree28412 : Closed state28412 := by
  apply closeTree state28412 [state28295, state28377, state28404, state28405, state28406, state28409, state28410, state28411] cert28412
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree28295
    · exact tree28377
    · exact tree28404
    · exact tree28405
    · exact tree28406
    · exact tree28409
    · exact tree28410
    · exact tree28411
  · decide
def state28451 := stateFrom [11, 1, 5, 0] 3758096496 17230203906
def cert28451 : SearchTree := .node [(7, .node []), (15, .node []), (16, .node []), (17, .node []), (20, .node [])]
theorem tree28451 : Closed state28451 := by
  apply closeTree state28451 [] cert28451
  · simp
  · decide
def state28493 := stateFrom [12, 1, 5, 0] 3489661104 17205041154
def cert28493 : SearchTree := .node [(8, .node []), (16, .node []), (17, .node []), (19, .node []), (20, .node []), (21, .node []), (29, .node []), (32, .node [])]
theorem tree28493 : Closed state28493 := by
  apply closeTree state28493 [] cert28493
  · simp
  · decide
def state28535 := stateFrom [33, 13, 1, 5, 0] 7651492152 26050834566
def cert28535 : SearchTree := .node []
theorem tree28535 : Closed state28535 := by
  apply closeTree state28535 [] cert28535
  · simp
  · decide
def state28537 := stateFrom [13, 1, 5, 0] 3355443504 17192464386
def cert28537 : SearchTree := .node [(6, .node []), (7, .node []), (17, .node []), (20, .node []), (21, .node []), (22, .node []), (28, .node [(33, .node [])]), (33, .hole 0)]
theorem tree28537 : Closed state28537 := by
  apply closeTree state28537 [state28535] cert28537
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree28535
  · decide
def state28570 := stateFrom [14, 1, 5, 0] 3288334896 17186185218
def cert28570 : SearchTree := .node [(6, .node []), (19, .node []), (25, .node []), (32, .node [])]
theorem tree28570 : Closed state28570 := by
  apply closeTree state28570 [] cert28570
  · simp
  · decide
def state28630 := stateFrom [20, 15, 1, 5, 0] 3255370800 17183064066
def cert28630 : SearchTree := .node []
theorem tree28630 : Closed state28630 := by
  apply closeTree state28630 [] cert28630
  · simp
  · decide
def state28634 := stateFrom [23, 15, 1, 5, 0] 3393201456 17191849986
def cert28634 : SearchTree := .node []
theorem tree28634 : Closed state28634 := by
  apply closeTree state28634 [] cert28634
  · simp
  · decide
def state28639 := stateFrom [26, 15, 1, 5, 0] 3271560240 17250173442
def cert28639 : SearchTree := .node []
theorem tree28639 : Closed state28639 := by
  apply closeTree state28639 [] cert28639
  · simp
  · decide
def state28643 := stateFrom [32, 15, 1, 5, 0] 3255174192 21612249354
def cert28643 : SearchTree := .node []
theorem tree28643 : Closed state28643 := by
  apply closeTree state28643 [] cert28643
  · simp
  · decide
def state28646 := stateFrom [15, 1, 5, 0] 3254780976 17183064066
def cert28646 : SearchTree := .node [(6, .node [(11, .node [(4, .node [(29, .node []), (34, .node [])])])]), (8, .node []), (11, .node []), (19, .node []), (20, .hole 0), (23, .hole 1), (26, .hole 2), (32, .hole 3)]
theorem tree28646 : Closed state28646 := by
  apply closeTree state28646 [state28630, state28634, state28639, state28643] cert28646
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree28630
    · exact tree28634
    · exact tree28639
    · exact tree28643
  · decide
def state28677 := stateFrom [16, 1, 5, 0] 3238004784 17181540354
def cert28677 : SearchTree := .node [(6, .node []), (12, .node []), (25, .node []), (26, .node []), (27, .node [])]
theorem tree28677 : Closed state28677 := by
  apply closeTree state28677 [] cert28677
  · simp
  · decide
def state28728 := stateFrom [30, 29, 24, 17, 1, 5, 0] 3498053808 17772260418
def cert28728 : SearchTree := .node [(2, .node [(18, .node [(14, .node [])]), (26, .node [(14, .node [])])]), (18, .node []), (26, .node [])]
theorem tree28728 : Closed state28728 := by
  apply closeTree state28728 [] cert28728
  · simp
  · decide
def state28729 := stateFrom [29, 24, 17, 1, 5, 0] 3498053808 17734502466
def cert28729 : SearchTree := .node [(4, .node [(11, .node [(27, .node [])]), (16, .node [(27, .node [])]), (27, .node [])]), (30, .hole 0)]
theorem tree28729 : Closed state28729 := by
  apply closeTree state28729 [state28728] cert28729
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree28728
  · decide
def state28730 := stateFrom [24, 17, 1, 5, 0] 3498053808 17197631490
def cert28730 : SearchTree := .node [(29, .hole 0)]
theorem tree28730 : Closed state28730 := by
  apply closeTree state28730 [state28729] cert28730
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree28729
  · decide
def state28735 := stateFrom [17, 1, 5, 0] 3229618224 17180852226
def cert28735 : SearchTree := .node [(6, .node []), (13, .node []), (21, .node []), (24, .hole 0), (29, .node []), (32, .node [])]
theorem tree28735 : Closed state28735 := by
  apply closeTree state28735 [state28730] cert28735
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree28730
  · decide
def state28804 := stateFrom [23, 18, 1, 5, 0] 3225428016 17188655106
def cert28804 : SearchTree := .node [(28, .node []), (32, .node [(30, .node [(17, .node [])])])]
theorem tree28804 : Closed state28804 := by
  apply closeTree state28804 [] cert28804
  · simp
  · decide
def state28816 := stateFrom [18, 1, 5, 0] 3225428016 17180262402
def cert28816 : SearchTree := .node [(6, .node [(14, .node [])]), (12, .node []), (14, .node []), (23, .hole 0), (26, .node []), (28, .node []), (32, .node [])]
theorem tree28816 : Closed state28816 := by
  apply closeTree state28816 [state28804] cert28816
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree28804
  · decide
def state28883 := stateFrom [23, 19, 1, 5, 0] 3227541552 17189244930
def cert28883 : SearchTree := .node [(32, .node [(4, .node []), (13, .node [(17, .node [])])])]
theorem tree28883 : Closed state28883 := by
  apply closeTree state28883 [] cert28883
  · simp
  · decide
end E34C.Sorted35

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state28892 := stateFrom [29, 19, 1, 5, 0] 3525330096 17734502466
def cert28892 : SearchTree := .node []
theorem tree28892 : Closed state28892 := by
  apply closeTree state28892 [] cert28892
  · simp
  · decide
def state28894 := stateFrom [32, 19, 1, 5, 0] 3227541552 21610037514
def cert28894 : SearchTree := .node []
theorem tree28894 : Closed state28894 := by
  apply closeTree state28894 [] cert28894
  · simp
  · decide
def state28895 := stateFrom [33, 19, 1, 5, 0] 7518306360 26039222406
def cert28895 : SearchTree := .node []
theorem tree28895 : Closed state28895 := by
  apply closeTree state28895 [] cert28895
  · simp
  · decide
def state28897 := stateFrom [19, 1, 5, 0] 3223339056 17180852226
def cert28897 : SearchTree := .node [(6, .node [(15, .node []), (32, .node [(13, .node [])])]), (15, .node []), (22, .node []), (23, .hole 0), (24, .node []), (28, .node []), (29, .hole 1), (32, .hole 2), (33, .hole 3)]
theorem tree28897 : Closed state28897 := by
  apply closeTree state28897 [state28883, state28892, state28894, state28895] cert28897
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree28883
    · exact tree28892
    · exact tree28894
    · exact tree28895
  · decide
def state28926 := stateFrom [21, 1, 5, 0] 3221815344 17183064066
def cert28926 : SearchTree := .node [(11, .node []), (17, .node []), (25, .node []), (26, .node []), (32, .node [])]
theorem tree28926 : Closed state28926 := by
  apply closeTree state28926 [] cert28926
  · simp
  · decide
def state28976 := stateFrom [22, 1, 5, 0] 3221618736 17186185218
def cert28976 : SearchTree := .node [(6, .node []), (13, .node []), (19, .node []), (26, .node []), (27, .node [(32, .node [])]), (32, .node [])]
theorem tree28976 : Closed state28976 := by
  apply closeTree state28976 [] cert28976
  · simp
  · decide
def state29025 := stateFrom [26, 32, 6, 23, 1, 5, 0] 3288728112 22195270986
def cert29025 : SearchTree := .node [(8, .node []), (21, .node [])]
theorem tree29025 : Closed state29025 := by
  apply closeTree state29025 [] cert29025
  · simp
  · decide
def state29037 := stateFrom [30, 32, 6, 23, 1, 5, 0] 3288728112 31067225550
def cert29037 : SearchTree := .node [(13, .node []), (21, .node [])]
theorem tree29037 : Closed state29037 := by
  apply closeTree state29037 [] cert29037
  · simp
  · decide
def state29039 := stateFrom [32, 6, 23, 1, 5, 0] 3288728112 22158520650
def cert29039 : SearchTree := .node [(4, .node [(8, .node []), (13, .node [(34, .node [])]), (34, .node [])]), (17, .node [(8, .node []), (13, .node [])]), (26, .hole 0), (30, .hole 1)]
theorem tree29039 : Closed state29039 := by
  apply closeTree state29039 [state29025, state29037] cert29039
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree29025
    · exact tree29037
  · decide
def state29042 := stateFrom [6, 23, 1, 5, 0] 3221618736 17729335362
def cert29042 : SearchTree := .node [(27, .node [(4, .node [])]), (32, .hole 0)]
theorem tree29042 : Closed state29042 := by
  apply closeTree state29042 [state29039] cert29042
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree29039
  · decide
def state29093 := stateFrom [34, 4, 32, 27, 23, 1, 5, 0] 3288728112 31034259918
def cert29093 : SearchTree := .node []
theorem tree29093 : Closed state29093 := by
  apply closeTree state29093 [] cert29093
  · simp
  · decide
def state29094 := stateFrom [4, 32, 27, 23, 1, 5, 0] 3288728112 21890675082
def cert29094 : SearchTree := .node [(8, .node [(21, .node [])]), (13, .node [(21, .node []), (34, .node [])]), (21, .node [(34, .node [])]), (25, .node []), (34, .hole 0)]
theorem tree29094 : Closed state29094 := by
  apply closeTree state29094 [state29093] cert29094
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree29093
  · decide
def state29114 := stateFrom [21, 17, 32, 27, 23, 1, 5, 0] 3288728112 30802574670
def cert29114 : SearchTree := .node [(34, .node [])]
theorem tree29114 : Closed state29114 := by
  apply closeTree state29114 [] cert29114
  · simp
  · decide
def state29117 := stateFrom [17, 32, 27, 23, 1, 5, 0] 3288728112 22193747274
def cert29117 : SearchTree := .node [(8, .node [(21, .node [])]), (12, .node [(13, .node [])]), (13, .node [(21, .node []), (34, .node [])]), (21, .hole 0), (34, .node [])]
theorem tree29117 : Closed state29117 := by
  apply closeTree state29117 [state29114] cert29117
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree29114
  · decide
def state29144 := stateFrom [34, 30, 32, 27, 23, 1, 5, 0] 3288728112 31067225550
def cert29144 : SearchTree := .node []
theorem tree29144 : Closed state29144 := by
  apply closeTree state29144 [] cert29144
  · simp
  · decide
def state29145 := stateFrom [30, 32, 27, 23, 1, 5, 0] 3288728112 31050446286
def cert29145 : SearchTree := .node [(13, .node [(21, .node []), (34, .node [(8, .node [])])]), (16, .node []), (21, .node [(34, .node [])]), (25, .node []), (34, .hole 0)]
theorem tree29145 : Closed state29145 := by
  apply closeTree state29145 [state29144] cert29145
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree29144
  · decide
def state29147 := stateFrom [32, 27, 23, 1, 5, 0] 3288728112 21621649674
def cert29147 : SearchTree := .node [(4, .hole 0), (17, .hole 1), (26, .node [(8, .node [(21, .node [])]), (11, .node []), (21, .node []), (24, .node [])]), (30, .hole 2)]
theorem tree29147 : Closed state29147 := by
  apply closeTree state29147 [state29094, state29117, state29145] cert29147
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree29094
    · exact tree29117
    · exact tree29145
  · decide
def state29150 := stateFrom [27, 23, 1, 5, 0] 3288728112 17326682370
def cert29150 : SearchTree := .node [(32, .hole 0)]
theorem tree29150 : Closed state29150 := by
  apply closeTree state29150 [state29147] cert29150
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree29147
  · decide
def state29157 := stateFrom [23, 1, 5, 0] 3221618736 17192464386
def cert29157 : SearchTree := .node [(6, .hole 0), (12, .node []), (19, .node [(28, .node [(26, .node [])])]), (27, .hole 1), (28, .node []), (32, .node [])]
theorem tree29157 : Closed state29157 := by
  apply closeTree state29157 [state29042, state29150] cert29157
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree29042
    · exact tree29150
  · decide
def state29209 := stateFrom [29, 24, 1, 5, 0] 3490250928 17741912130
def cert29209 : SearchTree := .node []
theorem tree29209 : Closed state29209 := by
  apply closeTree state29209 [] cert29209
  · simp
  · decide
def state29210 := stateFrom [33, 24, 1, 5, 0] 7583892024 26063411334
def cert29210 : SearchTree := .node []
theorem tree29210 : Closed state29210 := by
  apply closeTree state29210 [] cert29210
  · simp
  · decide
def state29212 := stateFrom [24, 1, 5, 0] 3221815344 17205041154
def cert29212 : SearchTree := .node [(6, .node []), (8, .node []), (17, .node []), (20, .node [(28, .node [(27, .node [(11, .node [])])])]), (28, .node []), (29, .hole 0), (33, .hole 1)]
theorem tree29212 : Closed state29212 := by
  apply closeTree state29212 [state29209, state29210] cert29212
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree29209
    · exact tree29210
  · decide
def state29265 := stateFrom [16, 25, 1, 5, 0] 3289416240 17230793730
def cert29265 : SearchTree := .node [(21, .node [(4, .node [(8, .node []), (19, .node []), (24, .node [])]), (15, .node [(19, .node []), (24, .node [])])])]
theorem tree29265 : Closed state29265 := by
  apply closeTree state29265 [] cert29265
  · simp
  · decide
def state29287 := stateFrom [34, 25, 1, 5, 0] 11879350836 17767074882
def cert29287 : SearchTree := .node []
theorem tree29287 : Closed state29287 := by
  apply closeTree state29287 [] cert29287
  · simp
  · decide
def state29288 := stateFrom [25, 1, 5, 0] 3222306864 17230203906
def cert29288 : SearchTree := .node [(6, .node []), (13, .node []), (16, .hole 0), (17, .node []), (21, .node []), (28, .node []), (29, .node []), (32, .node []), (33, .node []), (34, .hole 1)]
theorem tree29288 : Closed state29288 := by
  apply closeTree state29288 [state29265, state29287] cert29288
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree29265
    · exact tree29287
  · decide
def state29322 := stateFrom [26, 1, 5, 0] 3223339056 17280534018
def cert29322 : SearchTree := .node [(6, .node []), (15, .node []), (20, .node []), (22, .node []), (32, .node [])]
theorem tree29322 : Closed state29322 := by
  apply closeTree state29322 [] cert29322
  · simp
  · decide
end E34C.Sorted35
