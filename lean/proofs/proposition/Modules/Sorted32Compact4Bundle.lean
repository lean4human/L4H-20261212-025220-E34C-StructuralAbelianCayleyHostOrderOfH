import Sorted32Compact2Bundle

namespace E34C.Sorted32
set_option maxRecDepth 10000
def state2182 := stateFrom [6, 3, 1, 0] 3355443238 603979848
def cert2182 : SearchTree := .node [(4, .node []), (7, .node [(8, .node [(27, .node [(23, .node [(26, .node [])]), (25, .node []), (26, .node [])])])]), (8, .hole 0), (10, .hole 1), (11, .hole 2)]
theorem tree2182 : Closed state2182 := by
  apply closeTree state2182 [state2157, state2164, state2169] cert2182
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree2157
    · exact tree2164
    · exact tree2169
  · decide
def state2267 := stateFrom [8, 3, 1, 0] 3254780038 687866152
def cert2267 : SearchTree := .node [(9, .node [(10, .node [(30, .node [])])]), (10, .node [])]
theorem tree2267 : Closed state2267 := by
  apply closeTree state2267 [] cert2267
  · simp
  · decide
def state2317 := stateFrom [11, 9, 3, 1, 0] 3238002950 618663496
def cert2317 : SearchTree := .node []
theorem tree2317 : Closed state2317 := by
  apply closeTree state2317 [] cert2317
  · simp
  · decide
def state2324 := stateFrom [17, 9, 3, 1, 0] 3238281478 612598344
def cert2324 : SearchTree := .node []
theorem tree2324 : Closed state2324 := by
  apply closeTree state2324 [] cert2324
  · simp
  · decide
def state2331 := stateFrom [9, 3, 1, 0] 3238002950 612368968
def cert2331 : SearchTree := .node [(4, .node []), (7, .node [(11, .node [(30, .node [(26, .node [])])])]), (10, .node [(11, .node [(24, .node [])])]), (11, .hole 0), (17, .hole 1)]
theorem tree2331 : Closed state2331 := by
  apply closeTree state2331 [state2317, state2324] cert2331
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree2317
    · exact tree2324
  · decide
def state2375 := stateFrom [26, 10, 3, 1, 0] 3229680134 641729736
def cert2375 : SearchTree := .node []
theorem tree2375 : Closed state2375 := by
  apply closeTree state2375 [] cert2375
  · simp
  · decide
def state2378 := stateFrom [10, 3, 1, 0] 3229614598 574620808
def cert2378 : SearchTree := .node [(4, .node []), (8, .node []), (11, .node [(12, .node [(23, .node [(22, .node [])])])]), (12, .node []), (19, .node []), (26, .hole 0)]
theorem tree2378 : Closed state2378 := by
  apply closeTree state2378 [state2375] cert2378
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2375
  · decide
def state2424 := stateFrom [11, 3, 1, 0] 3225420806 555747592
def cert2424 : SearchTree := .node [(5, .node []), (7, .node []), (12, .node [(13, .node [])]), (13, .node [])]
theorem tree2424 : Closed state2424 := by
  apply closeTree state2424 [] cert2424
  · simp
  · decide
def state2465 := stateFrom [14, 12, 3, 1, 0] 3223324678 547123720
def cert2465 : SearchTree := .node []
theorem tree2465 : Closed state2465 := by
  apply closeTree state2465 [] cert2465
  · simp
  · decide
def state2474 := stateFrom [12, 3, 1, 0] 3223324678 546312712
def cert2474 : SearchTree := .node [(13, .node [(14, .node [(21, .node [(19, .node []), (20, .node [])]), (30, .node [(9, .node []), (20, .node [])])])]), (14, .hole 0)]
theorem tree2474 : Closed state2474 := by
  apply closeTree state2474 [state2465] cert2474
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2465
  · decide
def state2505 := stateFrom [13, 3, 1, 0] 3222278150 541598728
def cert2505 : SearchTree := .node [(11, .node []), (14, .node [(15, .node [])]), (15, .node []), (24, .node [])]
theorem tree2505 : Closed state2505 := by
  apply closeTree state2505 [] cert2505
  · simp
  · decide
def state2532 := stateFrom [16, 14, 3, 1, 0] 3221757958 539478024
def cert2532 : SearchTree := .node []
theorem tree2532 : Closed state2532 := by
  apply closeTree state2532 [] cert2532
  · simp
  · decide
def state2537 := stateFrom [14, 3, 1, 0] 3221757958 539248648
def cert2537 : SearchTree := .node [(15, .node [(16, .node [(19, .node [(6, .node []), (7, .node [])]), (30, .node [(10, .node []), (11, .node [])])])]), (16, .hole 0)]
theorem tree2537 : Closed state2537 := by
  apply closeTree state2537 [state2532] cert2537
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2532
  · decide
def state2584 := stateFrom [15, 3, 1, 0] 3221504006 538087432
def cert2584 : SearchTree := .node [(4, .node []), (13, .node []), (16, .node [(17, .node [])]), (17, .node [])]
theorem tree2584 : Closed state2584 := by
  apply closeTree state2584 [] cert2584
  · simp
  · decide
def state2621 := stateFrom [16, 3, 1, 0] 3221389318 537468936
def cert2621 : SearchTree := .node [(4, .node []), (5, .node []), (14, .node []), (20, .node [])]
theorem tree2621 : Closed state2621 := by
  apply closeTree state2621 [] cert2621
  · simp
  · decide
def state2691 := stateFrom [17, 3, 1, 0] 3221291014 537313288
def cert2691 : SearchTree := .node [(4, .node []), (5, .node []), (10, .node []), (15, .node [(19, .node [(30, .node [])])]), (19, .node []), (26, .node [])]
theorem tree2691 : Closed state2691 := by
  apply closeTree state2691 [] cert2691
  · simp
  · decide
def state2720 := stateFrom [5, 4, 19, 3, 1, 0] 3221667846 940122168
def cert2720 : SearchTree := .node [(14, .node [(13, .node [(29, .node [])]), (29, .node [])]), (30, .node [(13, .node [(29, .node [])]), (29, .node [])])]
theorem tree2720 : Closed state2720 := by
  apply closeTree state2720 [] cert2720
  · simp
  · decide
def state2750 := stateFrom [21, 4, 19, 3, 1, 0] 3221667846 809056280
def cert2750 : SearchTree := .node [(14, .node [(13, .node [(29, .node [])]), (29, .node [])]), (30, .node [(13, .node [(29, .node [])]), (29, .node [])])]
theorem tree2750 : Closed state2750 := by
  apply closeTree state2750 [] cert2750
  · simp
  · decide
def state2756 := stateFrom [4, 19, 3, 1, 0] 3221667846 805904408
def cert2756 : SearchTree := .node [(5, .hole 0), (21, .hole 1)]
theorem tree2756 : Closed state2756 := by
  apply closeTree state2756 [state2720, state2750] cert2756
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree2720
    · exact tree2750
  · decide
def state2804 := stateFrom [20, 5, 19, 3, 1, 0] 3221667846 941174840
def cert2804 : SearchTree := .node [(14, .node [(13, .node [(29, .node [])]), (29, .node [])]), (30, .node [(13, .node [(29, .node [])]), (29, .node [])])]
theorem tree2804 : Closed state2804 := by
  apply closeTree state2804 [] cert2804
  · simp
  · decide
def state2809 := stateFrom [5, 19, 3, 1, 0] 3221504006 940122168
def cert2809 : SearchTree := .node [(17, .node [(14, .node [(26, .node [])]), (30, .node [])]), (20, .hole 0)]
theorem tree2809 : Closed state2809 := by
  apply closeTree state2809 [state2804] cert2809
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2804
  · decide
end E34C.Sorted32

namespace E34C.Sorted32
set_option maxRecDepth 10000
def state2870 := stateFrom [21, 20, 19, 3, 1, 0] 3221667846 540620808
def cert2870 : SearchTree := .node [(14, .node [(13, .node [(29, .node [])]), (29, .node [])]), (30, .node [(13, .node [(29, .node [])]), (29, .node [])])]
theorem tree2870 : Closed state2870 := by
  apply closeTree state2870 [] cert2870
  · simp
  · decide
def state2876 := stateFrom [20, 19, 3, 1, 0] 3221667846 538521608
def cert2876 : SearchTree := .node [(21, .hole 0)]
theorem tree2876 : Closed state2876 := by
  apply closeTree state2876 [state2870] cert2876
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2870
  · decide
def state2887 := stateFrom [19, 3, 1, 0] 3221504006 537468936
def cert2887 : SearchTree := .node [(4, .hole 0), (5, .hole 1), (17, .node [(21, .node [(14, .node []), (30, .node [(26, .node [])])])]), (20, .hole 2), (21, .node [])]
theorem tree2887 : Closed state2887 := by
  apply closeTree state2887 [state2756, state2809, state2876] cert2887
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree2756
    · exact tree2809
    · exact tree2876
  · decide
def state2926 := stateFrom [20, 3, 1, 0] 3221757958 538087432
def cert2926 : SearchTree := .node [(4, .node [(22, .node [])]), (16, .node []), (21, .node [(22, .node [])]), (22, .node [])]
theorem tree2926 : Closed state2926 := by
  apply closeTree state2926 [] cert2926
  · simp
  · decide
def state2979 := stateFrom [23, 21, 3, 1, 0] 3222278150 551833096
def cert2979 : SearchTree := .node []
theorem tree2979 : Closed state2979 := by
  apply closeTree state2979 [] cert2979
  · simp
  · decide
def state2984 := stateFrom [21, 3, 1, 0] 3222278150 539248648
def cert2984 : SearchTree := .node [(4, .node [(5, .node []), (19, .node [])]), (5, .node []), (19, .node []), (22, .node [(23, .node [(12, .node [])])]), (23, .hole 0)]
theorem tree2984 : Closed state2984 := by
  apply closeTree state2984 [state2979] cert2984
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2979
  · decide
def state3022 := stateFrom [22, 3, 1, 0] 3223324678 541598728
def cert3022 : SearchTree := .node [(4, .node []), (5, .node []), (20, .node []), (23, .node [(24, .node [])]), (24, .node [])]
theorem tree3022 : Closed state3022 := by
  apply closeTree state3022 [] cert3022
  · simp
  · decide
def state3066 := stateFrom [13, 23, 3, 1, 0] 3225420806 546845192
def cert3066 : SearchTree := .node [(24, .node [(10, .node [(9, .node []), (20, .node [])]), (30, .node [(9, .node []), (19, .node []), (20, .node [])])])]
theorem tree3066 : Closed state3066 := by
  apply closeTree state3066 [] cert3066
  · simp
  · decide
def state3091 := stateFrom [23, 3, 1, 0] 3225420806 546312712
def cert3091 : SearchTree := .node [(4, .node []), (13, .hole 0), (21, .node []), (24, .node [(25, .node [(10, .node [(9, .node []), (20, .node [])])])]), (25, .node [])]
theorem tree3091 : Closed state3091 := by
  apply closeTree state3091 [state3066] cert3091
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3066
  · decide
def state3118 := stateFrom [24, 3, 1, 0] 3229614598 555747592
def cert3118 : SearchTree := .node [(4, .node []), (22, .node []), (25, .node [(26, .node [])]), (26, .node [])]
theorem tree3118 : Closed state3118 := by
  apply closeTree state3118 [] cert3118
  · simp
  · decide
def state3153 := stateFrom [25, 3, 1, 0] 3238002950 574620808
def cert3153 : SearchTree := .node [(4, .node []), (17, .node []), (23, .node []), (26, .node [(27, .node [(8, .node [(7, .node [])])])]), (27, .node [])]
theorem tree3153 : Closed state3153 := by
  apply closeTree state3153 [] cert3153
  · simp
  · decide
def state3183 := stateFrom [26, 3, 1, 0] 3254780038 612368968
def cert3183 : SearchTree := .node [(10, .node []), (19, .node []), (27, .node [(28, .node [])]), (28, .node [])]
theorem tree3183 : Closed state3183 := by
  apply closeTree state3183 [] cert3183
  · simp
  · decide
def state3230 := stateFrom [27, 3, 1, 0] 3288334406 687866152
def cert3230 : SearchTree := .node [(4, .node []), (5, .node []), (28, .node [(29, .node [(6, .node [])])]), (29, .node [])]
theorem tree3230 : Closed state3230 := by
  apply closeTree state3230 [] cert3230
  · simp
  · decide
def state3256 := stateFrom [28, 3, 1, 0] 3355443238 838860952
def cert3256 : SearchTree := .node [(4, .node []), (26, .node []), (29, .node [])]
theorem tree3256 : Closed state3256 := by
  apply closeTree state3256 [] cert3256
  · simp
  · decide
def state3286 := stateFrom [29, 3, 1, 0] 3489660950 603979848
def cert3286 : SearchTree := .node [(7, .node []), (16, .node []), (25, .node []), (27, .node [])]
theorem tree3286 : Closed state3286 := by
  apply closeTree state3286 [] cert3286
  · simp
  · decide
def state3287 := stateFrom [3, 1, 0] 3221225478 536870920
def cert3287 : SearchTree := .node [(6, .hole 0), (7, .node [(5, .node []), (8, .node [(9, .node [])]), (9, .node []), (29, .node [])]), (8, .hole 1), (9, .hole 2), (10, .hole 3), (11, .hole 4), (12, .hole 5), (13, .hole 6), (14, .hole 7), (15, .hole 8), (16, .hole 9), (17, .hole 10), (19, .hole 11), (20, .hole 12), (21, .hole 13), (22, .hole 14), (23, .hole 15), (24, .hole 16), (25, .hole 17), (26, .hole 18), (27, .hole 19), (28, .hole 20), (29, .hole 21)]
theorem tree3287 : Closed state3287 := by
  apply closeTree state3287 [state2182, state2267, state2331, state2378, state2424, state2474, state2505, state2537, state2584, state2621, state2691, state2887, state2926, state2984, state3022, state3091, state3118, state3153, state3183, state3230, state3256, state3286] cert3287
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2182
    · exact tree2267
    · exact tree2331
    · exact tree2378
    · exact tree2424
    · exact tree2474
    · exact tree2505
    · exact tree2537
    · exact tree2584
    · exact tree2621
    · exact tree2691
    · exact tree2887
    · exact tree2926
    · exact tree2984
    · exact tree3022
    · exact tree3091
    · exact tree3118
    · exact tree3153
    · exact tree3183
    · exact tree3230
    · exact tree3256
    · exact tree3286
  · decide
def state3384 := stateFrom [8, 4, 1, 0] 2717909130 285212944
def cert3384 : SearchTree := .node [(5, .node [(6, .node []), (11, .node [])]), (6, .node []), (9, .node []), (11, .node []), (15, .node []), (22, .node [])]
theorem tree3384 : Closed state3384 := by
  apply closeTree state3384 [] cert3384
  · simp
  · decide
def state3428 := stateFrom [9, 4, 1, 0] 2701132042 411042352
def cert3428 : SearchTree := .node [(6, .node [(7, .node [(29, .node [(26, .node []), (27, .node [])])])]), (7, .node []), (12, .node [])]
theorem tree3428 : Closed state3428 := by
  apply closeTree state3428 [] cert3428
  · simp
  · decide
def state3476 := stateFrom [11, 4, 1, 0] 2688549898 304089232
def cert3476 : SearchTree := .node [(5, .node []), (14, .node [])]
theorem tree3476 : Closed state3476 := by
  apply closeTree state3476 [] cert3476
  · simp
  · decide
def state3500 := stateFrom [12, 4, 1, 0] 2686453770 286265616
def cert3500 : SearchTree := .node [(5, .node []), (13, .node []), (15, .node [])]
theorem tree3500 : Closed state3500 := by
  apply closeTree state3500 [] cert3500
  · simp
  · decide
end E34C.Sorted32
