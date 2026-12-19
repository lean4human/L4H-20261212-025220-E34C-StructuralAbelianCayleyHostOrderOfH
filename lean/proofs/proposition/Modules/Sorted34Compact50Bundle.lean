import Sorted34Compact48Bundle

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state29312 := stateFrom [22, 21, 20, 5, 2, 0] 15032844302 544796704
def cert29312 : SearchTree := .node [(16, .node [(14, .node []), (15, .node [])]), (31, .node [(15, .node []), (30, .node [])]), (32, .hole 0)]
theorem tree29312 : Closed state29312 := by
  apply closeTree state29312 [state29311] cert29312
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree29311
  · decide
def state29338 := stateFrom [23, 21, 20, 5, 2, 0] 15032713230 548988960
def cert29338 : SearchTree := .node [(16, .node [(14, .node []), (15, .node [])]), (31, .node [(29, .node [])]), (32, .node [(15, .node []), (30, .node [])])]
theorem tree29338 : Closed state29338 := by
  apply closeTree state29338 [] cert29338
  · simp
  · decide
def state29341 := stateFrom [21, 20, 5, 2, 0] 15032713230 540598304
def cert29341 : SearchTree := .node [(22, .hole 0), (23, .hole 1)]
theorem tree29341 : Closed state29341 := by
  apply closeTree state29341 [state29312, state29338] cert29341
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree29312
    · exact tree29338
  · decide
def state29359 := stateFrom [22, 20, 5, 2, 0] 6442909708 542691360
def cert29359 : SearchTree := .node [(23, .node [(16, .node [(14, .node []), (15, .node [])]), (32, .node [(15, .node [])])])]
theorem tree29359 : Closed state29359 := by
  apply closeTree state29359 [] cert29359
  · simp
  · decide
def state29366 := stateFrom [20, 5, 2, 0] 6442778636 538492960
def cert29366 : SearchTree := .node [(7, .node []), (8, .node []), (17, .node []), (21, .hole 0), (22, .hole 1), (23, .node [])]
theorem tree29366 : Closed state29366 := by
  apply closeTree state29366 [state29341, state29359] cert29366
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree29341
    · exact tree29359
  · decide
def state29420 := stateFrom [22, 20, 21, 5, 2, 0] 15033073678 544567328
def cert29420 : SearchTree := .node [(15, .node [(13, .node []), (14, .node []), (16, .node [])]), (31, .node [(16, .node [])]), (32, .node [(30, .node [])])]
theorem tree29420 : Closed state29420 := by
  apply closeTree state29420 [] cert29420
  · simp
  · decide
def state29424 := stateFrom [20, 21, 5, 2, 0] 15032942606 540368928
def cert29424 : SearchTree := .node [(22, .hole 0)]
theorem tree29424 : Closed state29424 := by
  apply closeTree state29424 [state29420] cert29424
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree29420
  · decide
def state29440 := stateFrom [21, 5, 2, 0] 6443008012 539303968
def cert29440 : SearchTree := .node [(1, .node []), (6, .node []), (20, .hole 0), (22, .node [(24, .node [])]), (24, .node [])]
theorem tree29440 : Closed state29440 := by
  apply closeTree state29440 [state29424] cert29440
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree29424
  · decide
def state29505 := stateFrom [19, 22, 5, 2, 0] 6443515916 541757472
def cert29505 : SearchTree := .node [(21, .node [(32, .node [(30, .node [])])]), (25, .node [(14, .node [])])]
theorem tree29505 : Closed state29505 := by
  apply closeTree state29505 [] cert29505
  · simp
  · decide
def state29522 := stateFrom [23, 22, 5, 2, 0] 15033778190 551696416
def cert29522 : SearchTree := .node []
theorem tree29522 : Closed state29522 := by
  apply closeTree state29522 [] cert29522
  · simp
  · decide
def state29525 := stateFrom [24, 22, 5, 2, 0] 6444072972 557978656
def cert29525 : SearchTree := .node []
theorem tree29525 : Closed state29525 := by
  apply closeTree state29525 [] cert29525
  · simp
  · decide
def state29527 := stateFrom [25, 22, 5, 2, 0] 6443515916 583146016
def cert29527 : SearchTree := .node []
theorem tree29527 : Closed state29527 := by
  apply closeTree state29527 [] cert29527
  · simp
  · decide
def state29529 := stateFrom [30, 22, 5, 2, 0] 6544179980 1883377776
def cert29529 : SearchTree := .node []
theorem tree29529 : Closed state29529 := by
  apply closeTree state29529 [] cert29529
  · simp
  · decide
def state29530 := stateFrom [22, 5, 2, 0] 6443515916 541200416
def cert29530 : SearchTree := .node [(6, .node []), (7, .node []), (8, .node [(19, .node [(14, .node [])])]), (19, .hole 0), (21, .node [(23, .node [(32, .node [])])]), (23, .hole 1), (24, .hole 2), (25, .hole 3), (30, .hole 4)]
theorem tree29530 : Closed state29530 := by
  apply closeTree state29530 [state29505, state29522, state29525, state29527, state29529] cert29530
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree29505
    · exact tree29522
    · exact tree29525
    · exact tree29527
    · exact tree29529
  · decide
def state29565 := stateFrom [23, 5, 2, 0] 6444556300 545589280
def cert29565 : SearchTree := .node [(8, .node []), (20, .node [(22, .node [])]), (22, .node []), (26, .node [])]
theorem tree29565 : Closed state29565 := by
  apply closeTree state29565 [] cert29565
  · simp
  · decide
def state29608 := stateFrom [24, 5, 2, 0] 6446649356 554206240
def cert29608 : SearchTree := .node [(7, .node []), (8, .node []), (17, .node []), (21, .node []), (23, .node []), (26, .node []), (27, .node [])]
theorem tree29608 : Closed state29608 := by
  apply closeTree state29608 [] cert29608
  · simp
  · decide
def state29647 := stateFrom [25, 5, 2, 0] 6450841612 571490848
def cert29647 : SearchTree := .node [(7, .node []), (8, .node []), (22, .node []), (27, .node []), (28, .node [])]
theorem tree29647 : Closed state29647 := by
  apply closeTree state29647 [] cert29647
  · simp
  · decide
def state29692 := stateFrom [26, 5, 2, 0] 6459229196 606085408
def cert29692 : SearchTree := .node [(7, .node []), (8, .node []), (15, .node []), (23, .node []), (28, .node []), (29, .node [])]
theorem tree29692 : Closed state29692 := by
  apply closeTree state29692 [] cert29692
  · simp
  · decide
def state29722 := stateFrom [27, 5, 2, 0] 6476005900 675287200
def cert29722 : SearchTree := .node [(7, .node []), (16, .node []), (29, .node []), (30, .node [])]
theorem tree29722 : Closed state29722 := by
  apply closeTree state29722 [] cert29722
  · simp
  · decide
def state29758 := stateFrom [28, 5, 2, 0] 6509560076 813697120
def cert29758 : SearchTree := .node [(7, .node []), (13, .node []), (18, .node []), (19, .node []), (25, .node []), (30, .node [])]
theorem tree29758 : Closed state29758 := by
  apply closeTree state29758 [] cert29758
  · simp
  · decide
def state29809 := stateFrom [29, 5, 2, 0] 6576668812 553649184
def cert29809 : SearchTree := .node [(1, .node []), (12, .node []), (17, .node []), (22, .node []), (26, .node [])]
theorem tree29809 : Closed state29809 := by
  apply closeTree state29809 [] cert29809
  · simp
  · decide
def state29845 := stateFrom [30, 5, 2, 0] 6710886476 1644167728
def cert29845 : SearchTree := .node [(7, .node []), (11, .node []), (13, .node []), (22, .node []), (24, .node []), (27, .node []), (29, .node [])]
theorem tree29845 : Closed state29845 := by
  apply closeTree state29845 [] cert29845
  · simp
  · decide
def state29936 := stateFrom [18, 33, 5, 2, 0] 6445113356 9395568738
def cert29936 : SearchTree := .node [(20, .node [(19, .node [(6, .node [])])])]
theorem tree29936 : Closed state29936 := by
  apply closeTree state29936 [] cert29936
  · simp
  · decide
def state29952 := stateFrom [22, 33, 5, 2, 0] 6450972684 9400504418
def cert29952 : SearchTree := .node []
theorem tree29952 : Closed state29952 := by
  apply closeTree state29952 [] cert29952
  · simp
  · decide
def state29955 := stateFrom [24, 33, 5, 2, 0] 6476562956 9416217698
def cert29955 : SearchTree := .node []
theorem tree29955 : Closed state29955 := by
  apply closeTree state29955 [] cert29955
  · simp
  · decide
def state29957 := stateFrom [25, 33, 5, 2, 0] 6510625036 9437186658
def cert29957 : SearchTree := .node []
theorem tree29957 : Closed state29957 := by
  apply closeTree state29957 [] cert29957
  · simp
  · decide
def state29959 := stateFrom [29, 33, 5, 2, 0] 7532971036 9529458914
def cert29959 : SearchTree := .node []
theorem tree29959 : Closed state29959 := by
  apply closeTree state29959 [] cert29959
  · simp
  · decide
def state29960 := stateFrom [30, 33, 5, 2, 0] 6476005900 10468982898
def cert29960 : SearchTree := .node []
theorem tree29960 : Closed state29960 := by
  apply closeTree state29960 [] cert29960
  · simp
  · decide
end E34C.Sorted34

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state29961 := stateFrom [33, 5, 2, 0] 6442450956 9395241058
def cert29961 : SearchTree := .node [(1, .node []), (7, .node []), (8, .node []), (9, .node []), (13, .node []), (16, .node []), (18, .hole 0), (19, .node []), (20, .node []), (22, .hole 1), (24, .hole 2), (25, .hole 3), (29, .hole 4), (30, .hole 5)]
theorem tree29961 : Closed state29961 := by
  apply closeTree state29961 [state29936, state29952, state29955, state29957, state29959, state29960] cert29961
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree29936
    · exact tree29952
    · exact tree29955
    · exact tree29957
    · exact tree29959
    · exact tree29960
  · decide
def state29962 := stateFrom [5, 2, 0] 6442450956 536870944
def cert29962 : SearchTree := .node [(6, .node [(8, .node []), (9, .node []), (22, .node [])]), (9, .hole 0), (10, .hole 1), (11, .hole 2), (12, .hole 3), (13, .hole 4), (14, .hole 5), (15, .hole 6), (16, .hole 7), (17, .hole 8), (19, .hole 9), (20, .hole 10), (21, .hole 11), (22, .hole 12), (23, .hole 13), (24, .hole 14), (25, .hole 15), (26, .hole 16), (27, .hole 17), (28, .hole 18), (29, .hole 19), (30, .hole 20), (33, .hole 21)]
theorem tree29962 : Closed state29962 := by
  apply closeTree state29962 [state28733, state28841, state28899, state28933, state28977, state29007, state29056, state29079, state29135, state29263, state29366, state29440, state29530, state29565, state29608, state29647, state29692, state29722, state29758, state29809, state29845, state29961] cert29962
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree28733
    · exact tree28841
    · exact tree28899
    · exact tree28933
    · exact tree28977
    · exact tree29007
    · exact tree29056
    · exact tree29079
    · exact tree29135
    · exact tree29263
    · exact tree29366
    · exact tree29440
    · exact tree29530
    · exact tree29565
    · exact tree29608
    · exact tree29647
    · exact tree29692
    · exact tree29722
    · exact tree29758
    · exact tree29809
    · exact tree29845
    · exact tree29961
  · decide
def state30001 := stateFrom [10, 7, 6, 2, 0] 8053063740 9076475330
def cert30001 : SearchTree := .node []
theorem tree30001 : Closed state30001 := by
  apply closeTree state30001 [] cert30001
  · simp
  · decide
def state30009 := stateFrom [11, 7, 6, 2, 0] 5905580084 9034533570
def cert30009 : SearchTree := .node []
theorem tree30009 : Closed state30009 := by
  apply closeTree state30009 [] cert30009
  · simp
  · decide
def state30022 := stateFrom [7, 6, 2, 0] 5905580084 8992587970
def cert30022 : SearchTree := .node [(9, .node [(11, .node [(29, .node [(27, .node [])]), (30, .node [(27, .node [(28, .node [])]), (28, .node [])])])]), (10, .hole 0), (11, .hole 1)]
theorem tree30022 : Closed state30022 := by
  apply closeTree state30022 [state30001, state30009] cert30022
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree30001
    · exact tree30009
  · decide
def state30070 := stateFrom [8, 9, 6, 2, 0] 14092861590 2516583240
def cert30070 : SearchTree := .node [(10, .node [(30, .node [(28, .node [(31, .node [])]), (31, .node [])])]), (13, .node [])]
theorem tree30070 : Closed state30070 := by
  apply closeTree state30070 [] cert30070
  · simp
  · decide
def state30107 := stateFrom [11, 9, 6, 2, 0] 6039797940 2457864776
def cert30107 : SearchTree := .node [(13, .node [(27, .node [(22, .node []), (25, .node [])])])]
theorem tree30107 : Closed state30107 := by
  apply closeTree state30107 [] cert30107
  · simp
  · decide
def state30128 := stateFrom [9, 6, 2, 0] 5502926996 2449474120
def cert30128 : SearchTree := .node [(1, .node []), (5, .node []), (8, .hole 0), (10, .node [(11, .node [])]), (11, .hole 1), (13, .node []), (16, .node []), (33, .node [])]
theorem tree30128 : Closed state30128 := by
  apply closeTree state30128 [state30070, state30107] cert30128
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree30070
    · exact tree30107
  · decide
def state30188 := stateFrom [13, 11, 6, 2, 0] 5536481940 815802464
def cert30188 : SearchTree := .node [(15, .node [(16, .node []), (25, .node [(16, .node []), (23, .node [])])])]
theorem tree30188 : Closed state30188 := by
  apply closeTree state30188 [] cert30188
  · simp
  · decide
def state30204 := stateFrom [31, 11, 6, 2, 0] 5403329044 2961180776
def cert30204 : SearchTree := .node []
theorem tree30204 : Closed state30204 := by
  apply closeTree state30204 [] cert30204
  · simp
  · decide
def state30206 := stateFrom [11, 6, 2, 0] 5402264084 813697120
def cert30206 : SearchTree := .node [(7, .node [(8, .node []), (10, .node [])]), (8, .node [(10, .node [])]), (10, .node []), (13, .hole 0), (15, .node []), (19, .node []), (31, .hole 1)]
theorem tree30206 : Closed state30206 := by
  apply closeTree state30206 [state30188, state30204] cert30206
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree30188
    · exact tree30204
  · decide
def state30290 := stateFrom [22, 12, 6, 2, 0] 5385815060 273698880
def cert30290 : SearchTree := .node []
theorem tree30290 : Closed state30290 := by
  apply closeTree state30290 [] cert30290
  · simp
  · decide
def state30293 := stateFrom [25, 12, 6, 2, 0] 5388149780 314579520
def cert30293 : SearchTree := .node []
theorem tree30293 : Closed state30293 := by
  apply closeTree state30293 [] cert30293
  · simp
  · decide
def state30295 := stateFrom [27, 12, 6, 2, 0] 5388149780 440406720
def cert30295 : SearchTree := .node []
theorem tree30295 : Closed state30295 := by
  apply closeTree state30295 [] cert30295
  · simp
  · decide
def state30299 := stateFrom [12, 6, 2, 0] 5385487380 272633920
def cert30299 : SearchTree := .node [(5, .node []), (8, .node [(9, .node [])]), (9, .node []), (14, .node [(16, .node []), (22, .node [])]), (16, .node []), (22, .hole 0), (25, .hole 1), (27, .hole 2)]
theorem tree30299 : Closed state30299 := by
  apply closeTree state30299 [state30290, state30293, state30295] cert30299
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree30290
    · exact tree30293
    · exact tree30295
  · decide
def state30346 := stateFrom [15, 13, 6, 2, 0] 5410654740 405315776
def cert30346 : SearchTree := .node [(17, .node [(23, .node [(12, .node []), (14, .node [])]), (30, .node [(5, .node []), (7, .node [])])])]
theorem tree30346 : Closed state30346 := by
  apply closeTree state30346 [] cert30346
  · simp
  · decide
def state30371 := stateFrom [29, 13, 6, 2, 0] 5377427476 941629664
def cert30371 : SearchTree := .node [(31, .node [])]
theorem tree30371 : Closed state30371 := by
  apply closeTree state30371 [] cert30371
  · simp
  · decide
def state30373 := stateFrom [13, 6, 2, 0] 5377099796 404758720
def cert30373 : SearchTree := .node [(8, .node []), (9, .node []), (10, .node []), (15, .hole 0), (17, .node []), (22, .node [(31, .node [])]), (24, .node []), (29, .hole 1), (31, .node [])]
theorem tree30373 : Closed state30373 := by
  apply closeTree state30373 [state30346, state30371] cert30373
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree30346
    · exact tree30371
  · decide
def state30484 := stateFrom [15, 6, 2, 0] 5370814484 302547520
def cert30484 : SearchTree := .node [(8, .node []), (10, .node []), (11, .node []), (17, .node [(19, .node [])]), (19, .node []), (28, .node [])]
theorem tree30484 : Closed state30484 := by
  apply closeTree state30484 [] cert30484
  · simp
  · decide
def state30513 := stateFrom [16, 6, 2, 0] 5369774100 285541440
def cert30513 : SearchTree := .node [(11, .node []), (18, .node []), (28, .node [])]
theorem tree30513 : Closed state30513 := by
  apply closeTree state30513 [] cert30513
  · simp
  · decide
def state30550 := stateFrom [17, 6, 2, 0] 5369266196 276957248
def cert30550 : SearchTree := .node [(8, .node []), (10, .node []), (13, .node []), (25, .node []), (27, .node [])]
theorem tree30550 : Closed state30550 := by
  apply closeTree state30550 [] cert30550
  · simp
  · decide
def state30603 := stateFrom [30, 23, 15, 19, 6, 2, 0] 5469504276 430484672
def cert30603 : SearchTree := .node [(5, .node []), (22, .node [])]
theorem tree30603 : Closed state30603 := by
  apply closeTree state30603 [] cert30603
  · simp
  · decide
def state30605 := stateFrom [23, 15, 19, 6, 2, 0] 5469504276 279488576
def cert30605 : SearchTree := .node [(9, .node [(1, .node []), (5, .node []), (18, .node [])]), (26, .node [(18, .node []), (22, .node [])]), (30, .hole 0)]
theorem tree30605 : Closed state30605 := by
  apply closeTree state30605 [state30603] cert30605
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree30603
  · decide
def state30611 := stateFrom [15, 19, 6, 2, 0] 5402395156 271097920
def cert30611 : SearchTree := .node [(23, .hole 0)]
theorem tree30611 : Closed state30611 := by
  apply closeTree state30611 [state30605] cert30611
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree30605
  · decide
end E34C.Sorted34
