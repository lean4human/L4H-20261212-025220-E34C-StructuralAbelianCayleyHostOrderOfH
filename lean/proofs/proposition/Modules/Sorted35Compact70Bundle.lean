import Sorted35Compact68Bundle

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state39681 := stateFrom [34, 1, 7, 0] 939524544 25769803782
def cert39681 : SearchTree := .node [(5, .node []), (9, .node []), (20, .node []), (21, .node []), (22, .node []), (26, .node []), (30, .node [])]
theorem tree39681 : Closed state39681 := by
  apply closeTree state39681 [] cert39681
  · simp
  · decide
def state39682 := stateFrom [1, 7, 0] 805306560 17179869186
def cert39682 : SearchTree := .node [(2, .hole 0), (3, .node [(8, .node []), (9, .node []), (10, .node []), (30, .node []), (32, .node [])]), (5, .hole 1), (9, .hole 2), (10, .hole 3), (11, .hole 4), (12, .hole 5), (13, .hole 6), (14, .hole 7), (15, .hole 8), (16, .hole 9), (17, .hole 10), (18, .hole 11), (19, .hole 12), (20, .hole 13), (22, .hole 14), (23, .hole 15), (24, .hole 16), (25, .hole 17), (26, .hole 18), (27, .hole 19), (31, .hole 20), (32, .hole 21), (33, .hole 22), (34, .hole 23)]
theorem tree39682 : Closed state39682 := by
  apply closeTree state39682 [state38152, state38269, state38305, state38355, state38419, state38462, state38592, state38819, state38844, state38902, state38956, state39043, state39131, state39246, state39267, state39357, state39397, state39447, state39473, state39503, state39542, state39592, state39630, state39681] cert39682
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree38152
    · exact tree38269
    · exact tree38305
    · exact tree38355
    · exact tree38419
    · exact tree38462
    · exact tree38592
    · exact tree38819
    · exact tree38844
    · exact tree38902
    · exact tree38956
    · exact tree39043
    · exact tree39131
    · exact tree39246
    · exact tree39267
    · exact tree39357
    · exact tree39397
    · exact tree39447
    · exact tree39473
    · exact tree39503
    · exact tree39542
    · exact tree39592
    · exact tree39630
    · exact tree39681
  · decide
def state39778 := stateFrom [25, 34, 9, 4, 2, 7, 0] 5670700200 28130104086
def cert39778 : SearchTree := .node [(15, .node []), (20, .node [(22, .node [])]), (22, .node [])]
theorem tree39778 : Closed state39778 := by
  apply closeTree state39778 [] cert39778
  · simp
  · decide
def state39780 := stateFrom [34, 9, 4, 2, 7, 0] 5670700200 28118614806
def cert39780 : SearchTree := .node [(3, .node [(8, .node []), (13, .node []), (33, .node [])]), (25, .hole 0)]
theorem tree39780 : Closed state39780 := by
  apply closeTree state39780 [state39778] cert39780
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree39778
  · decide
def state39781 := stateFrom [9, 4, 2, 7, 0] 5637144744 10804527636
def cert39781 : SearchTree := .node [(16, .node []), (34, .hole 0)]
theorem tree39781 : Closed state39781 := by
  apply closeTree state39781 [state39780] cert39781
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree39780
  · decide
def state39828 := stateFrom [4, 2, 7, 0] 5637144744 10737418260
def cert39828 : SearchTree := .node [(9, .hole 0), (11, .node []), (16, .node []), (17, .node []), (18, .node []), (25, .node []), (27, .node []), (34, .node [])]
theorem tree39828 : Closed state39828 := by
  apply closeTree state39828 [state39781] cert39828
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree39781
  · decide
def state39875 := stateFrom [6, 2, 7, 0] 18522046626 11274289236
def cert39875 : SearchTree := .node [(9, .node []), (11, .node []), (13, .node []), (18, .node []), (32, .node [])]
theorem tree39875 : Closed state39875 := by
  apply closeTree state39875 [] cert39875
  · simp
  · decide
def state39937 := stateFrom [8, 2, 7, 0] 18522046626 9261023556
def cert39937 : SearchTree := .node [(3, .node []), (9, .node []), (11, .node []), (13, .node []), (15, .node []), (19, .node []), (23, .node [])]
theorem tree39937 : Closed state39937 := by
  apply closeTree state39937 [] cert39937
  · simp
  · decide
def state39991 := stateFrom [10, 2, 7, 0] 5637144744 8757708036
def cert39991 : SearchTree := .node [(6, .node []), (9, .node []), (13, .node []), (15, .node []), (17, .node []), (21, .node []), (25, .node []), (34, .node [])]
theorem tree39991 : Closed state39991 := by
  apply closeTree state39991 [] cert39991
  · simp
  · decide
def state40048 := stateFrom [33, 11, 2, 7, 0] 3493863600 8673823236
def cert40048 : SearchTree := .node []
theorem tree40048 : Closed state40048 := by
  apply closeTree state40048 [] cert40048
  · simp
  · decide
def state40050 := stateFrom [11, 2, 7, 0] 3489661104 8673823236
def cert40050 : SearchTree := .node [(6, .node []), (8, .node []), (10, .node []), (15, .node []), (16, .node []), (24, .node []), (25, .node []), (32, .node []), (33, .hole 0)]
theorem tree40050 : Closed state40050 := by
  apply closeTree state40050 [state40048] cert40050
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree40048
  · decide
def state40172 := stateFrom [21, 28, 32, 17, 12, 2, 7, 0] 1343258784 15161318940
def cert40172 : SearchTree := .node [(23, .node []), (33, .node [])]
theorem tree40172 : Closed state40172 := by
  apply closeTree state40172 [] cert40172
  · simp
  · decide
def state40178 := stateFrom [23, 28, 32, 17, 12, 2, 7, 0] 1343258784 15698189916
def cert40178 : SearchTree := .node [(33, .node [(3, .node [(18, .node [])]), (18, .node [])])]
theorem tree40178 : Closed state40178 := by
  apply closeTree state40178 [] cert40178
  · simp
  · decide
def state40181 := stateFrom [33, 28, 32, 17, 12, 2, 7, 0] 1343258784 32341188126
def cert40181 : SearchTree := .node []
theorem tree40181 : Closed state40181 := by
  apply closeTree state40181 [] cert40181
  · simp
  · decide
def state40183 := stateFrom [28, 32, 17, 12, 2, 7, 0] 1343258784 15161318940
def cert40183 : SearchTree := .node [(8, .node [(21, .node []), (33, .node [(3, .node [])])]), (13, .node [(21, .node []), (23, .node [(18, .node [])])]), (21, .hole 0), (23, .hole 1), (33, .hole 2)]
theorem tree40183 : Closed state40183 := by
  apply closeTree state40183 [state40172, state40178, state40181] cert40183
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree40172
    · exact tree40178
    · exact tree40181
  · decide
def state40187 := stateFrom [32, 17, 12, 2, 7, 0] 1343258784 12927243276
def cert40187 : SearchTree := .node [(8, .node [(23, .node [])]), (13, .node [(33, .node [])]), (15, .node [(8, .node [])]), (20, .node [(13, .node [])]), (28, .hole 0)]
theorem tree40187 : Closed state40187 := by
  apply closeTree state40187 [state40183] cert40187
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree40183
  · decide
def state40189 := stateFrom [17, 12, 2, 7, 0] 1343258784 8632275972
def cert40189 : SearchTree := .node [(32, .hole 0)]
theorem tree40189 : Closed state40189 := by
  apply closeTree state40189 [state40187] cert40189
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree40187
  · decide
def state40195 := stateFrom [18, 12, 2, 7, 0] 1879638240 8649055236
def cert40195 : SearchTree := .node []
theorem tree40195 : Closed state40195 := by
  apply closeTree state40195 [] cert40195
  · simp
  · decide
def state40208 := stateFrom [19, 12, 2, 7, 0] 1342570656 8632472580
def cert40208 : SearchTree := .node [(32, .node [])]
theorem tree40208 : Closed state40208 := by
  apply closeTree state40208 [] cert40208
  · simp
  · decide
def state40213 := stateFrom [20, 12, 2, 7, 0] 1476788640 8637166596
def cert40213 : SearchTree := .node []
theorem tree40213 : Closed state40213 := by
  apply closeTree state40213 [] cert40213
  · simp
  · decide
def state40217 := stateFrom [21, 12, 2, 7, 0] 1409876640 8633996292
def cert40217 : SearchTree := .node []
theorem tree40217 : Closed state40217 := by
  apply closeTree state40217 [] cert40217
  · simp
  · decide
def state40221 := stateFrom [23, 12, 2, 7, 0] 1361070240 8632472580
def cert40221 : SearchTree := .node []
theorem tree40221 : Closed state40221 := by
  apply closeTree state40221 [] cert40221
  · simp
  · decide
def state40225 := stateFrom [26, 12, 2, 7, 0] 1361070240 8699581956
def cert40225 : SearchTree := .node []
theorem tree40225 : Closed state40225 := by
  apply closeTree state40225 [] cert40225
  · simp
  · decide
def state40227 := stateFrom [29, 12, 2, 7, 0] 1476788640 9172956228
def cert40227 : SearchTree := .node []
theorem tree40227 : Closed state40227 := by
  apply closeTree state40227 [] cert40227
  · simp
  · decide
def state40230 := stateFrom [31, 12, 2, 7, 0] 1879638240 10796145684
def cert40230 : SearchTree := .node []
theorem tree40230 : Closed state40230 := by
  apply closeTree state40230 [] cert40230
  · simp
  · decide
def state40232 := stateFrom [32, 12, 2, 7, 0] 1343258784 12926850060
def cert40232 : SearchTree := .node []
theorem tree40232 : Closed state40232 := by
  apply closeTree state40232 [] cert40232
  · simp
  · decide
def state40233 := stateFrom [33, 12, 2, 7, 0] 3491774640 8698992132
def cert40233 : SearchTree := .node []
theorem tree40233 : Closed state40233 := by
  apply closeTree state40233 [] cert40233
  · simp
  · decide
def state40234 := stateFrom [34, 12, 2, 7, 0] 5641347240 25945969926
def cert40234 : SearchTree := .node []
theorem tree40234 : Closed state40234 := by
  apply closeTree state40234 [] cert40234
  · simp
  · decide
def state40235 := stateFrom [12, 2, 7, 0] 1342177440 8631882756
def cert40235 : SearchTree := .node [(3, .node []), (8, .node []), (9, .node [(17, .node [])]), (11, .node []), (13, .node []), (15, .node []), (16, .node []), (17, .hole 0), (18, .hole 1), (19, .hole 2), (20, .hole 3), (21, .hole 4), (23, .hole 5), (26, .hole 6), (29, .hole 7), (31, .hole 8), (32, .hole 9), (33, .hole 10), (34, .hole 11)]
theorem tree40235 : Closed state40235 := by
  apply closeTree state40235 [state40189, state40195, state40208, state40213, state40217, state40221, state40225, state40227, state40230, state40232, state40233, state40234] cert40235
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree40189
    · exact tree40195
    · exact tree40208
    · exact tree40213
    · exact tree40217
    · exact tree40221
    · exact tree40225
    · exact tree40227
    · exact tree40230
    · exact tree40232
    · exact tree40233
    · exact tree40234
  · decide
def state40290 := stateFrom [18, 13, 2, 7, 0] 1879638240 8611309572
def cert40290 : SearchTree := .node [(25, .node [])]
theorem tree40290 : Closed state40290 := by
  apply closeTree state40290 [] cert40290
  · simp
  · decide
def state40301 := stateFrom [20, 13, 2, 7, 0] 1879441632 8611997700
def cert40301 : SearchTree := .node []
theorem tree40301 : Closed state40301 := by
  apply closeTree state40301 [] cert40301
  · simp
  · decide
def state40311 := stateFrom [25, 13, 2, 7, 0] 1887441120 8644865028
def cert40311 : SearchTree := .node [(32, .node [])]
theorem tree40311 : Closed state40311 := by
  apply closeTree state40311 [] cert40311
  · simp
  · decide
def state40315 := stateFrom [31, 13, 2, 7, 0] 1879441632 10758400020
def cert40315 : SearchTree := .node []
theorem tree40315 : Closed state40315 := by
  apply closeTree state40315 [] cert40315
  · simp
  · decide
def state40317 := stateFrom [32, 13, 2, 7, 0] 1879638240 12939439116
def cert40317 : SearchTree := .node []
theorem tree40317 : Closed state40317 := by
  apply closeTree state40317 [] cert40317
  · simp
  · decide
end E34C.Sorted35

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state40320 := stateFrom [13, 2, 7, 0] 1879048416 8610916356
def cert40320 : SearchTree := .node [(8, .node [(20, .node []), (31, .node [(23, .node [(11, .node [])]), (29, .node [])])]), (9, .node []), (18, .hole 0), (19, .node []), (20, .hole 1), (25, .hole 2), (31, .hole 3), (32, .hole 4)]
theorem tree40320 : Closed state40320 := by
  apply closeTree state40320 [state40290, state40301, state40311, state40315, state40317] cert40320
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree40290
    · exact tree40301
    · exact tree40311
    · exact tree40315
    · exact tree40317
  · decide
def state40392 := stateFrom [20, 29, 9, 14, 2, 7, 0] 1477476768 9225796164
def cert40392 : SearchTree := .node [(13, .node [(25, .node [])]), (25, .node [])]
theorem tree40392 : Closed state40392 := by
  apply closeTree state40392 [] cert40392
  · simp
  · decide
def state40407 := stateFrom [28, 29, 9, 14, 2, 7, 0] 1477476768 26389082694
def cert40407 : SearchTree := .node [(13, .node [])]
theorem tree40407 : Closed state40407 := by
  apply closeTree state40407 [] cert40407
  · simp
  · decide
def state40409 := stateFrom [29, 9, 14, 2, 7, 0] 1477476768 9208623684
def cert40409 : SearchTree := .node [(5, .node [(13, .node [(25, .node [])]), (25, .node [])]), (8, .node [(23, .node [])]), (20, .hole 0), (25, .node []), (28, .hole 1)]
theorem tree40409 : Closed state40409 := by
  apply closeTree state40409 [state40392, state40407] cert40409
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree40392
    · exact tree40407
  · decide
def state40413 := stateFrom [9, 14, 2, 7, 0] 1342177440 8667550212
def cert40413 : SearchTree := .node [(19, .node [(10, .node [(3, .node []), (15, .node [])])]), (29, .hole 0)]
theorem tree40413 : Closed state40413 := by
  apply closeTree state40413 [state40409] cert40413
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree40409
  · decide
def state40446 := stateFrom [17, 14, 2, 7, 0] 5638226088 8634389508
def cert40446 : SearchTree := .node []
theorem tree40446 : Closed state40446 := by
  apply closeTree state40446 [] cert40446
  · simp
  · decide
def state40452 := stateFrom [18, 14, 2, 7, 0] 3490250928 8617613316
def cert40452 : SearchTree := .node []
theorem tree40452 : Closed state40452 := by
  apply closeTree state40452 [] cert40452
  · simp
  · decide
def state40457 := stateFrom [19, 14, 2, 7, 0] 1342570656 8601030660
def cert40457 : SearchTree := .node []
theorem tree40457 : Closed state40457 := by
  apply closeTree state40457 [] cert40457
  · simp
  · decide
def state40459 := stateFrom [20, 14, 2, 7, 0] 1879441632 8605724676
def cert40459 : SearchTree := .node []
theorem tree40459 : Closed state40459 := by
  apply closeTree state40459 [] cert40459
  · simp
  · decide
def state40466 := stateFrom [21, 14, 2, 7, 0] 1342767264 8600440836
def cert40466 : SearchTree := .node []
theorem tree40466 : Closed state40466 := by
  apply closeTree state40466 [] cert40466
  · simp
  · decide
def state40469 := stateFrom [24, 14, 2, 7, 0] 1379935392 8617613316
def cert40469 : SearchTree := .node []
theorem tree40469 : Closed state40469 := by
  apply closeTree state40469 [] cert40469
  · simp
  · decide
def state40471 := stateFrom [27, 14, 2, 7, 0] 1379935392 8735740164
def cert40471 : SearchTree := .node []
theorem tree40471 : Closed state40471 := by
  apply closeTree state40471 [] cert40471
  · simp
  · decide
def state40473 := stateFrom [29, 14, 2, 7, 0] 1477476768 9141514308
def cert40473 : SearchTree := .node []
theorem tree40473 : Closed state40473 := by
  apply closeTree state40473 [] cert40473
  · simp
  · decide
def state40476 := stateFrom [31, 14, 2, 7, 0] 1879441632 10764703764
def cert40476 : SearchTree := .node []
theorem tree40476 : Closed state40476 := by
  apply closeTree state40476 [] cert40476
  · simp
  · decide
def state40478 := stateFrom [32, 14, 2, 7, 0] 1342570656 12928963596
def cert40478 : SearchTree := .node []
theorem tree40478 : Closed state40478 := by
  apply closeTree state40478 [] cert40478
  · simp
  · decide
def state40479 := stateFrom [33, 14, 2, 7, 0] 3490250928 8667550212
def cert40479 : SearchTree := .node []
theorem tree40479 : Closed state40479 := by
  apply closeTree state40479 [] cert40479
  · simp
  · decide
def state40480 := stateFrom [34, 14, 2, 7, 0] 5638226088 25914528006
def cert40480 : SearchTree := .node []
theorem tree40480 : Closed state40480 := by
  apply closeTree state40480 [] cert40480
  · simp
  · decide
def state40481 := stateFrom [14, 2, 7, 0] 1342177440 8600440836
def cert40481 : SearchTree := .node [(8, .node [(19, .node [(6, .node [(23, .node [])])])]), (9, .hole 0), (10, .node []), (11, .node []), (13, .node []), (15, .node []), (17, .hole 1), (18, .hole 2), (19, .hole 3), (20, .hole 4), (21, .hole 5), (24, .hole 6), (27, .hole 7), (29, .hole 8), (31, .hole 9), (32, .hole 10), (33, .hole 11), (34, .hole 12)]
theorem tree40481 : Closed state40481 := by
  apply closeTree state40481 [state40413, state40446, state40452, state40457, state40459, state40466, state40469, state40471, state40473, state40476, state40478, state40479, state40480] cert40481
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree40413
    · exact tree40446
    · exact tree40452
    · exact tree40457
    · exact tree40459
    · exact tree40466
    · exact tree40469
    · exact tree40471
    · exact tree40473
    · exact tree40476
    · exact tree40478
    · exact tree40479
    · exact tree40480
  · decide
def state40518 := stateFrom [15, 2, 7, 0] 1476395424 8595218436
def cert40518 : SearchTree := .node [(10, .node []), (16, .node []), (20, .node []), (23, .node []), (29, .node []), (32, .node [])]
theorem tree40518 : Closed state40518 := by
  apply closeTree state40518 [] cert40518
  · simp
  · decide
def state40539 := stateFrom [16, 2, 7, 0] 1409286816 8592637956
def cert40539 : SearchTree := .node [(11, .node []), (25, .node [])]
theorem tree40539 : Closed state40539 := by
  apply closeTree state40539 [] cert40539
  · simp
  · decide
def state40574 := stateFrom [17, 2, 7, 0] 1375732896 8591409156
def cert40574 : SearchTree := .node [(9, .node []), (24, .node [(27, .node [(25, .node [(18, .node [])])])]), (27, .node []), (29, .node [])]
theorem tree40574 : Closed state40574 := by
  apply closeTree state40574 [] cert40574
  · simp
  · decide
def state40616 := stateFrom [23, 18, 2, 7, 0] 1361070240 8599310340
def cert40616 : SearchTree := .node [(32, .node [(5, .node [(19, .node [])])])]
theorem tree40616 : Closed state40616 := by
  apply closeTree state40616 [] cert40616
  · simp
  · decide
def state40630 := stateFrom [32, 18, 2, 7, 0] 1361070240 12919440396
def cert40630 : SearchTree := .node []
theorem tree40630 : Closed state40630 := by
  apply closeTree state40630 [] cert40630
  · simp
  · decide
def state40632 := stateFrom [18, 2, 7, 0] 1358956704 8590917636
def cert40632 : SearchTree := .node [(10, .node []), (13, .node [(25, .node [(5, .node [(17, .node [])])])]), (23, .hole 0), (25, .node []), (26, .node []), (29, .node []), (32, .hole 1)]
theorem tree40632 : Closed state40632 := by
  apply closeTree state40632 [state40616, state40630] cert40632
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree40616
    · exact tree40630
  · decide
def state40691 := stateFrom [23, 31, 25, 19, 2, 7, 0] 1887441120 10925067540
def cert40691 : SearchTree := .node [(11, .node []), (16, .node [(17, .node [])]), (17, .node [])]
theorem tree40691 : Closed state40691 := by
  apply closeTree state40691 [] cert40691
  · simp
  · decide
def state40706 := stateFrom [29, 31, 25, 19, 2, 7, 0] 1887441120 10927156500
def cert40706 : SearchTree := .node [(17, .node []), (22, .node []), (34, .node [])]
theorem tree40706 : Closed state40706 := by
  apply closeTree state40706 [] cert40706
  · simp
  · decide
def state40708 := stateFrom [31, 25, 19, 2, 7, 0] 1887441120 10788736020
def cert40708 : SearchTree := .node [(5, .node [(11, .node []), (17, .node [])]), (6, .node [(11, .node []), (34, .node [])]), (23, .hole 0), (28, .node [(21, .node [])]), (29, .hole 1)]
theorem tree40708 : Closed state40708 := by
  apply closeTree state40708 [state40691, state40706] cert40708
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree40691
    · exact tree40706
  · decide
def state40712 := stateFrom [25, 19, 2, 7, 0] 1887441120 8624473092
def cert40712 : SearchTree := .node [(31, .hole 0)]
theorem tree40712 : Closed state40712 := by
  apply closeTree state40712 [state40708] cert40712
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree40708
  · decide
def state40725 := stateFrom [19, 2, 7, 0] 1350570144 8590917636
def cert40725 : SearchTree := .node [(8, .node []), (9, .node []), (16, .node []), (24, .node []), (25, .hole 0), (26, .node []), (31, .node []), (32, .node []), (33, .node [])]
theorem tree40725 : Closed state40725 := by
  apply closeTree state40725 [state40712] cert40725
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree40712
  · decide
def state40795 := stateFrom [23, 32, 25, 20, 2, 7, 0] 1354772640 12989744652
def cert40795 : SearchTree := .node [(1, .node []), (11, .node []), (16, .node [])]
theorem tree40795 : Closed state40795 := by
  apply closeTree state40795 [] cert40795
  · simp
  · decide
def state40804 := stateFrom [28, 32, 25, 20, 2, 7, 0] 1354772640 15270856476
def cert40804 : SearchTree := .node [(16, .node []), (21, .node [])]
theorem tree40804 : Closed state40804 := by
  apply closeTree state40804 [] cert40804
  · simp
  · decide
def state40807 := stateFrom [32, 25, 20, 2, 7, 0] 1354772640 12919931916
def cert40807 : SearchTree := .node [(5, .node [(17, .node [])]), (22, .node [(17, .node [(34, .node [])]), (34, .node [])]), (23, .hole 0), (28, .hole 1)]
theorem tree40807 : Closed state40807 := by
  apply closeTree state40807 [state40795, state40804] cert40807
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree40795
    · exact tree40804
  · decide
def state40810 := stateFrom [25, 20, 2, 7, 0] 1354772640 8624964612
def cert40810 : SearchTree := .node [(32, .hole 0)]
theorem tree40810 : Closed state40810 := by
  apply closeTree state40810 [state40807] cert40810
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree40807
  · decide
end E34C.Sorted35
