import Sorted16x2Compact6Bundle

namespace E34C.Sorted16x2
set_option maxRecDepth 10000
def state5134 := stateFrom [9, 4, 2, 0] 1207959684 838861360
def cert5134 : SearchTree := .node [(6, .node []), (10, .node [(11, .node [])]), (11, .node [(31, .node [])]), (14, .hole 0), (20, .node []), (21, .hole 1), (24, .node []), (25, .node []), (31, .hole 2)]
theorem tree5134 : Closed state5134 := by
  apply closeTree state5134 [state5108, state5123, state5133] cert5134
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree5108
    · exact tree5123
    · exact tree5133
  · decide
def state5213 := stateFrom [14, 29, 13, 11, 4, 2, 0] 1107640836 3103308984
def cert5213 : SearchTree := .node [(7, .node [(12, .node []), (28, .node [])]), (12, .node [(23, .node [])]), (23, .node [(28, .node [])]), (28, .node [])]
theorem tree5213 : Closed state5213 := by
  apply closeTree state5213 [] cert5213
  · simp
  · decide
def state5236 := stateFrom [30, 29, 13, 11, 4, 2, 0] 1107640836 3165169912
def cert5236 : SearchTree := .node [(7, .node [(12, .node []), (28, .node [])]), (12, .node [(23, .node [])]), (23, .node [(28, .node [])]), (28, .node [])]
theorem tree5236 : Closed state5236 := by
  apply closeTree state5236 [] cert5236
  · simp
  · decide
def state5237 := stateFrom [29, 13, 11, 4, 2, 0] 1107640836 950020272
def cert5237 : SearchTree := .node [(14, .hole 0), (30, .hole 1)]
theorem tree5237 : Closed state5237 := by
  apply closeTree state5237 [state5213, state5236] cert5237
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree5213
    · exact tree5236
  · decide
def state5238 := stateFrom [13, 11, 4, 2, 0] 1107296772 413149328
def cert5238 : SearchTree := .node [(29, .hole 0)]
theorem tree5238 : Closed state5238 := by
  apply closeTree state5238 [state5237] cert5238
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5237
  · decide
def state5249 := stateFrom [11, 4, 2, 0] 1107296772 411043984
def cert5249 : SearchTree := .node [(5, .node []), (6, .node []), (10, .node []), (13, .hole 0), (17, .node []), (22, .node []), (29, .node [])]
theorem tree5249 : Closed state5249 := by
  apply closeTree state5249 [state5238] cert5249
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5238
  · decide
def state5277 := stateFrom [12, 4, 2, 0] 1077937156 286265616
def cert5277 : SearchTree := .node [(5, .node []), (9, .node []), (13, .node []), (14, .node [(15, .node [])]), (15, .node []), (26, .node [])]
theorem tree5277 : Closed state5277 := by
  apply closeTree state5277 [] cert5277
  · simp
  · decide
def state5323 := stateFrom [22, 13, 4, 2, 0] 1082411012 309343760
def cert5323 : SearchTree := .node []
theorem tree5323 : Closed state5323 := by
  apply closeTree state5323 [] cert5323
  · simp
  · decide
def state5326 := stateFrom [27, 13, 4, 2, 0] 1082411012 438313616
def cert5326 : SearchTree := .node []
theorem tree5326 : Closed state5326 := by
  apply closeTree state5326 [] cert5326
  · simp
  · decide
def state5327 := stateFrom [28, 13, 4, 2, 0] 1099041028 371204688
def cert5327 : SearchTree := .node []
theorem tree5327 : Closed state5327 := by
  apply closeTree state5327 [] cert5327
  · simp
  · decide
def state5328 := stateFrom [31, 13, 4, 2, 0] 1216628868 2988450360
def cert5328 : SearchTree := .node []
theorem tree5328 : Closed state5328 := by
  apply closeTree state5328 [] cert5328
  · simp
  · decide
def state5329 := stateFrom [13, 4, 2, 0] 1082132484 304095760
def cert5329 : SearchTree := .node [(6, .node [(22, .node [])]), (12, .node []), (14, .node [(15, .node [])]), (15, .node [(31, .node [])]), (21, .node []), (22, .hole 0), (27, .hole 1), (28, .hole 2), (31, .hole 3)]
theorem tree5329 : Closed state5329 := by
  apply closeTree state5329 [state5323, state5326, state5327, state5328] cert5329
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree5323
    · exact tree5326
    · exact tree5327
    · exact tree5328
  · decide
def state5351 := stateFrom [14, 4, 2, 0] 1074794500 272909328
def cert5351 : SearchTree := .node [(5, .node []), (6, .node []), (11, .node []), (15, .node []), (16, .node [])]
theorem tree5351 : Closed state5351 := by
  apply closeTree state5351 [] cert5351
  · simp
  · decide
def state5392 := stateFrom [20, 15, 4, 2, 0] 1210130564 278714384
def cert5392 : SearchTree := .node []
theorem tree5392 : Closed state5392 := by
  apply closeTree state5392 [] cert5392
  · simp
  · decide
def state5396 := stateFrom [25, 15, 4, 2, 0] 1080042500 310938128
def cert5396 : SearchTree := .node []
theorem tree5396 : Closed state5396 := by
  apply closeTree state5396 [] cert5396
  · simp
  · decide
def state5398 := stateFrom [26, 15, 4, 2, 0] 1080042500 361269584
def cert5398 : SearchTree := .node []
theorem tree5398 : Closed state5398 := by
  apply closeTree state5398 [] cert5398
  · simp
  · decide
def state5399 := stateFrom [29, 15, 4, 2, 0] 1109680644 948471984
def cert5399 : SearchTree := .node []
theorem tree5399 : Closed state5399 := by
  apply closeTree state5399 [] cert5399
  · simp
  · decide
def state5401 := stateFrom [15, 4, 2, 0] 1075847172 277383184
def cert5401 : SearchTree := .node [(5, .node [(25, .node [(1, .node [(11, .node [])])])]), (6, .node []), (10, .node []), (14, .node []), (17, .node []), (20, .hole 0), (25, .hole 1), (26, .hole 2), (29, .hole 3)]
theorem tree5401 : Closed state5401 := by
  apply closeTree state5401 [state5392, state5396, state5398, state5399] cert5401
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree5392
    · exact tree5396
    · exact tree5398
    · exact tree5399
  · decide
def state5440 := stateFrom [16, 4, 2, 0] 1074020356 269553680
def cert5440 : SearchTree := .node [(1, .node []), (5, .node []), (6, .node []), (10, .node []), (11, .node []), (13, .node []), (22, .node []), (26, .node [])]
theorem tree5440 : Closed state5440 := by
  apply closeTree state5440 [] cert5440
  · simp
  · decide
def state5473 := stateFrom [15, 20, 5, 18, 4, 2, 0] 1074495494 3103030456
def cert5473 : SearchTree := .node [(13, .node [(14, .node []), (31, .node [])]), (14, .node [(28, .node [])]), (28, .node [(31, .node [])]), (31, .node [])]
theorem tree5473 : Closed state5473 := by
  apply closeTree state5473 [] cert5473
  · simp
  · decide
def state5493 := stateFrom [30, 20, 5, 18, 4, 2, 0] 1074495494 3159643384
def cert5493 : SearchTree := .node [(13, .node [(14, .node []), (31, .node [])]), (14, .node [(28, .node [])]), (28, .node [(31, .node [])]), (31, .node [])]
theorem tree5493 : Closed state5493 := by
  apply closeTree state5493 [] cert5493
  · simp
  · decide
def state5494 := stateFrom [20, 5, 18, 4, 2, 0] 1074495494 2954121272
def cert5494 : SearchTree := .node [(15, .hole 0), (30, .hole 1)]
theorem tree5494 : Closed state5494 := by
  apply closeTree state5494 [state5473, state5493] cert5494
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree5473
    · exact tree5493
  · decide
def state5500 := stateFrom [5, 18, 4, 2, 0] 1074364422 2953068600
def cert5500 : SearchTree := .node [(20, .hole 0)]
theorem tree5500 : Closed state5500 := by
  apply closeTree state5500 [state5494] cert5500
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5494
  · decide
def state5568 := stateFrom [23, 7, 20, 13, 18, 4, 2, 0] 1241580164 3036478584
def cert5568 : SearchTree := .node []
theorem tree5568 : Closed state5568 := by
  apply closeTree state5568 [] cert5568
  · simp
  · decide
def state5569 := stateFrom [7, 20, 13, 18, 4, 2, 0] 1241580164 3032283256
def cert5569 : SearchTree := .node [(5, .node [(14, .node []), (23, .node [(28, .node [])])]), (12, .node [(23, .node [(21, .node [])])]), (14, .node []), (23, .hole 0)]
theorem tree5569 : Closed state5569 := by
  apply closeTree state5569 [state5568] cert5569
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5568
  · decide
def state5586 := stateFrom [28, 30, 20, 13, 18, 4, 2, 0] 1241580164 369032528
def cert5586 : SearchTree := .node []
theorem tree5586 : Closed state5586 := by
  apply closeTree state5586 [] cert5586
  · simp
  · decide
def state5587 := stateFrom [30, 20, 13, 18, 4, 2, 0] 1241580164 352123984
def cert5587 : SearchTree := .node [(5, .node [(14, .node [(12, .node [])]), (23, .node [])]), (14, .node [(28, .node [(21, .node [])])]), (23, .node []), (28, .hole 0)]
theorem tree5587 : Closed state5587 := by
  apply closeTree state5587 [state5586] cert5587
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5586
  · decide
def state5588 := stateFrom [20, 13, 18, 4, 2, 0] 1241580164 280262672
def cert5588 : SearchTree := .node [(7, .hole 0), (30, .hole 1)]
theorem tree5588 : Closed state5588 := by
  apply closeTree state5588 [state5569, state5587] cert5588
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree5569
    · exact tree5587
  · decide
def state5592 := stateFrom [13, 18, 4, 2, 0] 1241580164 279210000
def cert5592 : SearchTree := .node [(20, .hole 0)]
theorem tree5592 : Closed state5592 := by
  apply closeTree state5592 [state5588] cert5592
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5588
  · decide
def state5596 := stateFrom [15, 18, 4, 2, 0] 1619068964 271376400
def cert5596 : SearchTree := .node []
theorem tree5596 : Closed state5596 := by
  apply closeTree state5596 [] cert5596
  · simp
  · decide
end E34C.Sorted16x2

namespace E34C.Sorted16x2
set_option maxRecDepth 10000
def state5608 := stateFrom [20, 18, 4, 2, 0] 1073807364 269766672
def cert5608 : SearchTree := .node [(28, .node [])]
theorem tree5608 : Closed state5608 := by
  apply closeTree state5608 [] cert5608
  · simp
  · decide
def state5609 := stateFrom [24, 18, 4, 2, 0] 1141968964 289686800
def cert5609 : SearchTree := .node []
theorem tree5609 : Closed state5609 := by
  apply closeTree state5609 [] cert5609
  · simp
  · decide
def state5610 := stateFrom [28, 18, 4, 2, 0] 1094780164 335822928
def cert5610 : SearchTree := .node []
theorem tree5610 : Closed state5610 := by
  apply closeTree state5610 [] cert5610
  · simp
  · decide
def state5611 := stateFrom [18, 4, 2, 0] 1073807364 268714000
def cert5611 : SearchTree := .node [(1, .node []), (5, .hole 0), (6, .node [(13, .node []), (28, .node [])]), (7, .node []), (9, .node []), (12, .node [(20, .node [])]), (13, .hole 1), (15, .hole 2), (20, .hole 3), (24, .hole 4), (28, .hole 5)]
theorem tree5611 : Closed state5611 := by
  apply closeTree state5611 [state5500, state5592, state5596, state5608, state5609, state5610] cert5611
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree5500
    · exact tree5592
    · exact tree5596
    · exact tree5608
    · exact tree5609
    · exact tree5610
  · decide
def state5642 := stateFrom [5, 20, 4, 2, 0] 1074151430 2953908280
def cert5642 : SearchTree := .node [(22, .node [(1, .node [(31, .node [])]), (14, .node [(31, .node [])]), (15, .node []), (30, .node [(31, .node [])])])]
theorem tree5642 : Closed state5642 := by
  apply closeTree state5642 [] cert5642
  · simp
  · decide
def state5672 := stateFrom [13, 6, 20, 4, 2, 0] 1241793156 347158608
def cert5672 : SearchTree := .node [(7, .node []), (14, .node [(23, .node [])]), (25, .node [(23, .node [])]), (30, .node [(23, .node [])])]
theorem tree5672 : Closed state5672 := by
  apply closeTree state5672 [] cert5672
  · simp
  · decide
def state5690 := stateFrom [6, 20, 4, 2, 0] 1074020356 336662608
def cert5690 : SearchTree := .node [(7, .node []), (13, .hole 0), (15, .node []), (28, .node [])]
theorem tree5690 : Closed state5690 := by
  apply closeTree state5690 [state5672] cert5690
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5672
  · decide
def state5719 := stateFrom [20, 4, 2, 0] 1074020356 269553680
def cert5719 : SearchTree := .node [(5, .hole 0), (6, .hole 1), (7, .node [(22, .node [])]), (12, .node []), (13, .node []), (15, .node [(22, .node [])]), (22, .node []), (28, .node [])]
theorem tree5719 : Closed state5719 := by
  apply closeTree state5719 [state5642, state5690] cert5719
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree5642
    · exact tree5690
  · decide
def state5772 := stateFrom [24, 22, 4, 2, 0] 1074794500 289686800
def cert5772 : SearchTree := .node []
theorem tree5772 : Closed state5772 := by
  apply closeTree state5772 [] cert5772
  · simp
  · decide
def state5773 := stateFrom [22, 4, 2, 0] 1074794500 272909328
def cert5773 : SearchTree := .node [(5, .node []), (6, .node []), (7, .node []), (10, .node [(16, .node [(26, .node [])])]), (15, .node []), (16, .node []), (24, .hole 0)]
theorem tree5773 : Closed state5773 := by
  apply closeTree state5773 [state5772] cert5773
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5772
  · decide
def state5821 := stateFrom [23, 15, 14, 24, 4, 2, 0] 1086327814 2470245144
def cert5821 : SearchTree := .node [(21, .node [])]
theorem tree5821 : Closed state5821 := by
  apply closeTree state5821 [] cert5821
  · simp
  · decide
def state5824 := stateFrom [15, 14, 24, 4, 2, 0] 1086327814 289206544
def cert5824 : SearchTree := .node [(1, .node []), (10, .node [(20, .node []), (21, .node [])]), (11, .node [(20, .node []), (21, .node [])]), (23, .hole 0)]
theorem tree5824 : Closed state5824 := by
  apply closeTree state5824 [state5821] cert5824
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5821
  · decide
def state5825 := stateFrom [14, 24, 4, 2, 0] 1077937156 286544144
def cert5825 : SearchTree := .node [(15, .hole 0)]
theorem tree5825 : Closed state5825 := by
  apply closeTree state5825 [state5824] cert5825
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5824
  · decide
def state5830 := stateFrom [24, 4, 2, 0] 1077937156 286265616
def cert5830 : SearchTree := .node [(5, .node [(14, .node [(1, .node [])])]), (6, .node []), (9, .node []), (14, .hole 0), (15, .node []), (26, .node [])]
theorem tree5830 : Closed state5830 := by
  apply closeTree state5830 [state5825] cert5830
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5825
  · decide
def state5862 := stateFrom [26, 4, 2, 0] 1090519300 339739728
def cert5862 : SearchTree := .node [(1, .node []), (6, .node []), (12, .node [(28, .node [])]), (28, .node [])]
theorem tree5862 : Closed state5862 := by
  apply closeTree state5862 [] cert5862
  · simp
  · decide
def state5897 := stateFrom [28, 4, 2, 0] 1140850756 285212944
def cert5897 : SearchTree := .node [(1, .node []), (5, .node []), (7, .node []), (10, .node []), (13, .node []), (16, .node []), (22, .node [])]
theorem tree5897 : Closed state5897 := by
  apply closeTree state5897 [] cert5897
  · simp
  · decide
def state5898 := stateFrom [4, 2, 0] 1073741828 268435472
def cert5898 : SearchTree := .node [(5, .hole 0), (7, .hole 1), (8, .hole 2), (9, .hole 3), (10, .node [(5, .node []), (9, .node []), (12, .node [(28, .node [])]), (28, .node [])]), (11, .hole 4), (12, .hole 5), (13, .hole 6), (14, .hole 7), (15, .hole 8), (16, .hole 9), (18, .hole 10), (20, .hole 11), (22, .hole 12), (24, .hole 13), (26, .hole 14), (28, .hole 15)]
theorem tree5898 : Closed state5898 := by
  apply closeTree state5898 [state4902, state4977, state5039, state5134, state5249, state5277, state5329, state5351, state5401, state5440, state5611, state5719, state5773, state5830, state5862, state5897] cert5898
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree4902
    · exact tree4977
    · exact tree5039
    · exact tree5134
    · exact tree5249
    · exact tree5277
    · exact tree5329
    · exact tree5351
    · exact tree5401
    · exact tree5440
    · exact tree5611
    · exact tree5719
    · exact tree5773
    · exact tree5830
    · exact tree5862
    · exact tree5897
  · decide
def state5960 := stateFrom [14, 8, 5, 2, 0] 3296725068 554979616
def cert5960 : SearchTree := .node []
theorem tree5960 : Closed state5960 := by
  apply closeTree state5960 [] cert5960
  · simp
  · decide
def state5970 := stateFrom [8, 5, 2, 0] 3288334412 553648416
def cert5970 : SearchTree := .node [(7, .node [(9, .node []), (11, .node [])]), (9, .node [(11, .node [])]), (10, .node [(11, .node [])]), (11, .node []), (14, .hole 0)]
theorem tree5970 : Closed state5970 := by
  apply closeTree state5970 [state5960] cert5970
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5960
  · decide
def state6039 := stateFrom [10, 5, 2, 0] 3238002956 675284128
def cert6039 : SearchTree := .node [(9, .node []), (11, .node []), (13, .node [])]
theorem tree6039 : Closed state6039 := by
  apply closeTree state6039 [] cert6039
  · simp
  · decide
def state6070 := stateFrom [11, 5, 2, 0] 3254780428 612370528
def cert6070 : SearchTree := .node [(7, .node []), (10, .node []), (12, .node [])]
theorem tree6070 : Closed state6070 := by
  apply closeTree state6070 [] cert6070
  · simp
  · decide
def state6095 := stateFrom [12, 5, 2, 0] 3225420812 571478560
def cert6095 : SearchTree := .node [(14, .node [(15, .node [])]), (15, .node [])]
theorem tree6095 : Closed state6095 := by
  apply closeTree state6095 [] cert6095
  · simp
  · decide
def state6134 := stateFrom [13, 5, 2, 0] 3229616140 555753760
def cert6134 : SearchTree := .node [(7, .node []), (9, .node []), (14, .node [(15, .node [])]), (15, .node [])]
theorem tree6134 : Closed state6134 := by
  apply closeTree state6134 [] cert6134
  · simp
  · decide
def state6174 := stateFrom [15, 5, 2, 0] 3223330828 541623328
def cert6174 : SearchTree := .node [(7, .node []), (14, .node []), (16, .node []), (24, .node []), (26, .node [])]
theorem tree6174 : Closed state6174 := by
  apply closeTree state6174 [] cert6174
  · simp
  · decide
end E34C.Sorted16x2
