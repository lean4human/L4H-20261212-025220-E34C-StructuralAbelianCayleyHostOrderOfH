import Sorted34Compact72Bundle

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state44862 := stateFrom [3, 1, 17, 0] 1523712 15032385550
def cert44862 : SearchTree := .node [(11, .node []), (13, .node []), (15, .node []), (19, .node []), (21, .node []), (23, .node []), (28, .node []), (29, .node [])]
theorem tree44862 : Closed state44862 := by
  apply closeTree state44862 [] cert44862
  · simp
  · decide
def state44939 := stateFrom [21, 5, 1, 17, 0] 5722112 10202652722
def cert44939 : SearchTree := .node []
theorem tree44939 : Closed state44939 := by
  apply closeTree state44939 [] cert44939
  · simp
  · decide
def state44942 := stateFrom [23, 5, 1, 17, 0] 4657152 10477373554
def cert44942 : SearchTree := .node []
theorem tree44942 : Closed state44942 := by
  apply closeTree state44942 [] cert44942
  · simp
  · decide
def state44944 := stateFrom [24, 5, 1, 17, 0] 13604864 10351543474
def cert44944 : SearchTree := .node []
theorem tree44944 : Closed state44944 := by
  apply closeTree state44944 [] cert44944
  · simp
  · decide
def state44946 := stateFrom [27, 5, 1, 17, 0] 71766272 10351543474
def cert44946 : SearchTree := .node []
theorem tree44946 : Closed state44946 := by
  apply closeTree state44946 [] cert44946
  · simp
  · decide
def state44948 := stateFrom [5, 1, 17, 0] 4657152 10200547378
def cert44948 : SearchTree := .node [(3, .node [(20, .node [])]), (7, .node []), (13, .node []), (14, .node []), (15, .node []), (19, .node []), (20, .node []), (21, .hole 0), (23, .hole 1), (24, .hole 2), (27, .hole 3)]
theorem tree44948 : Closed state44948 := by
  apply closeTree state44948 [state44939, state44942, state44944, state44946] cert44948
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree44939
    · exact tree44942
    · exact tree44944
    · exact tree44946
  · decide
def state44975 := stateFrom [6, 1, 17, 0] 8849408 9395241058
def cert44975 : SearchTree := .node [(13, .node []), (19, .node []), (22, .node []), (24, .node [])]
theorem tree44975 : Closed state44975 := by
  apply closeTree state44975 [] cert44975
  · simp
  · decide
def state45021 := stateFrom [25, 7, 1, 17, 0] 17236992 9093252034
def cert45021 : SearchTree := .node []
theorem tree45021 : Closed state45021 := by
  apply closeTree state45021 [] cert45021
  · simp
  · decide
def state45022 := stateFrom [30, 7, 1, 17, 0] 562498592 10068435154
def cert45022 : SearchTree := .node []
theorem tree45022 : Closed state45022 := by
  apply closeTree state45022 [] cert45022
  · simp
  · decide
def state45023 := stateFrom [31, 7, 1, 17, 0] 1090978832 11141136586
def cert45023 : SearchTree := .node []
theorem tree45023 : Closed state45023 := by
  apply closeTree state45023 [] cert45023
  · simp
  · decide
def state45024 := stateFrom [32, 7, 1, 17, 0] 2198275592 13288112326
def cert45024 : SearchTree := .node []
theorem tree45024 : Closed state45024 := by
  apply closeTree state45024 [] cert45024
  · simp
  · decide
def state45025 := stateFrom [7, 1, 17, 0] 17236992 8992587970
def cert45025 : SearchTree := .node [(3, .node []), (4, .node [(21, .node [])]), (11, .node []), (15, .node []), (19, .node []), (21, .node []), (23, .node []), (25, .hole 0), (30, .hole 1), (31, .hole 2), (32, .hole 3)]
theorem tree45025 : Closed state45025 := by
  apply closeTree state45025 [state45021, state45022, state45023, state45024] cert45025
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree45021
    · exact tree45022
    · exact tree45023
    · exact tree45024
  · decide
def state45067 := stateFrom [8, 1, 17, 0] 34013696 8791261570
def cert45067 : SearchTree := .node [(10, .node []), (12, .node []), (13, .node []), (19, .node []), (24, .node []), (30, .node [])]
theorem tree45067 : Closed state45067 := by
  apply closeTree state45067 [] cert45067
  · simp
  · decide
def state45097 := stateFrom [10, 1, 17, 0] 134676608 8640267778
def cert45097 : SearchTree := .node [(3, .node []), (8, .node []), (28, .node []), (31, .node [])]
theorem tree45097 : Closed state45097 := by
  apply closeTree state45097 [] cert45097
  · simp
  · decide
def state45159 := stateFrom [27, 19, 11, 1, 17, 0] 336003392 13044845702
def cert45159 : SearchTree := .node [(8, .node [(24, .node [])]), (16, .node [(22, .node [(24, .node [])]), (24, .node [])]), (26, .node [(20, .node [])])]
theorem tree45159 : Closed state45159 := by
  apply closeTree state45159 [] cert45159
  · simp
  · decide
def state45161 := stateFrom [19, 11, 1, 17, 0] 336003392 12910627846
def cert45161 : SearchTree := .node [(27, .hole 0)]
theorem tree45161 : Closed state45161 := by
  apply closeTree state45161 [state45159] cert45161
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree45159
  · decide
def state45171 := stateFrom [11, 1, 17, 0] 268894272 8615103490
def cert45171 : SearchTree := .node [(4, .node []), (5, .node []), (7, .node []), (13, .node []), (19, .hole 0), (27, .node []), (29, .node [])]
theorem tree45171 : Closed state45171 := by
  apply closeTree state45171 [state45161] cert45171
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree45161
  · decide
def state45204 := stateFrom [12, 1, 17, 0] 537329696 8602523650
def cert45204 : SearchTree := .node [(7, .node []), (15, .node []), (19, .node []), (28, .node []), (30, .node [])]
theorem tree45204 : Closed state45204 := by
  apply closeTree state45204 [] cert45204
  · simp
  · decide
def state45247 := stateFrom [16, 31, 5, 13, 1, 17, 0] 1141309712 11290605610
def cert45247 : SearchTree := .node [(12, .node [(24, .node []), (32, .node [])]), (20, .node []), (24, .node []), (32, .node [])]
theorem tree45247 : Closed state45247 := by
  apply closeTree state45247 [] cert45247
  · simp
  · decide
def state45265 := stateFrom [31, 5, 13, 1, 17, 0] 1141309712 11281657898
def cert45265 : SearchTree := .node [(4, .node [(12, .node []), (20, .node [])]), (8, .node [(12, .node [])]), (16, .hole 0), (26, .node [(10, .node [])])]
theorem tree45265 : Closed state45265 := by
  apply closeTree state45265 [state45247] cert45265
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree45247
  · decide
def state45266 := stateFrom [5, 13, 1, 17, 0] 1141309712 9133109282
def cert45266 : SearchTree := .node [(31, .hole 0)]
theorem tree45266 : Closed state45266 := by
  apply closeTree state45266 [state45265] cert45266
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree45265
  · decide
def state45287 := stateFrom [13, 1, 17, 0] 1074200592 8596238338
def cert45287 : SearchTree := .node [(5, .hole 0), (7, .node []), (19, .node []), (24, .node []), (29, .node []), (31, .node [])]
theorem tree45287 : Closed state45287 := by
  apply closeTree state45287 [state45266] cert45287
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree45266
  · decide
def state45328 := stateFrom [30, 14, 1, 17, 0] 2684813352 9666846738
def cert45328 : SearchTree := .node []
theorem tree45328 : Closed state45328 := by
  apply closeTree state45328 [] cert45328
  · simp
  · decide
def state45329 := stateFrom [32, 14, 1, 17, 0] 2147942408 12888629254
def cert45329 : SearchTree := .node []
theorem tree45329 : Closed state45329 := by
  apply closeTree state45329 [] cert45329
  · simp
  · decide
def state45330 := stateFrom [14, 1, 17, 0] 2147942408 8593104898
def cert45330 : SearchTree := .node [(4, .node [(11, .node [(3, .node [(6, .node []), (13, .node [])])])]), (5, .node []), (11, .node []), (19, .node []), (30, .hole 0), (32, .hole 1)]
theorem tree45330 : Closed state45330 := by
  apply closeTree state45330 [state45328, state45329] cert45330
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree45328
    · exact tree45329
  · decide
def state45369 := stateFrom [15, 1, 17, 0] 4295426052 8591556610
def cert45369 : SearchTree := .node [(3, .node []), (8, .node []), (11, .node []), (13, .node []), (25, .node []), (27, .node []), (31, .node [])]
theorem tree45369 : Closed state45369 := by
  apply closeTree state45369 [] cert45369
  · simp
  · decide
def state45397 := stateFrom [20, 1, 17, 0] 2147942408 8591556610
def cert45397 : SearchTree := .node [(4, .node []), (22, .node []), (23, .node []), (32, .node [])]
theorem tree45397 : Closed state45397 := by
  apply closeTree state45397 [] cert45397
  · simp
  · decide
def state45448 := stateFrom [30, 5, 3, 21, 1, 17, 0] 5369167892 11449430698
def cert45448 : SearchTree := .node [(12, .node []), (14, .node [(26, .node []), (28, .node [])]), (26, .node []), (28, .node [])]
theorem tree45448 : Closed state45448 := by
  apply closeTree state45448 [] cert45448
  · simp
  · decide
end E34C.Sorted34

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state45459 := stateFrom [5, 3, 21, 1, 17, 0] 5369167892 11281657898
def cert45459 : SearchTree := .node [(2, .node [(6, .node [])]), (16, .node [(12, .node []), (14, .node [])]), (30, .hole 0), (32, .node [(14, .node [])])]
theorem tree45459 : Closed state45459 := by
  apply closeTree state45459 [state45448] cert45459
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree45448
  · decide
def state45466 := stateFrom [3, 21, 1, 17, 0] 5369167892 10740588554
def cert45466 : SearchTree := .node [(5, .hole 0)]
theorem tree45466 : Closed state45466 := by
  apply closeTree state45466 [state45459] cert45466
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree45459
  · decide
def state45490 := stateFrom [21, 1, 17, 0] 1074200592 8593104898
def cert45490 : SearchTree := .node [(3, .hole 0), (5, .node []), (11, .node []), (25, .node []), (28, .node []), (31, .node [])]
theorem tree45490 : Closed state45490 := by
  apply closeTree state45490 [state45466] cert45490
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree45466
  · decide
def state45532 := stateFrom [31, 22, 1, 17, 0] 1644626480 10744786954
def cert45532 : SearchTree := .node []
theorem tree45532 : Closed state45532 := by
  apply closeTree state45532 [] cert45532
  · simp
  · decide
def state45534 := stateFrom [22, 1, 17, 0] 537329696 8596238338
def cert45534 : SearchTree := .node [(3, .node [(20, .node [])]), (4, .node []), (6, .node []), (19, .node []), (20, .node []), (27, .node []), (30, .node []), (31, .hole 0)]
theorem tree45534 : Closed state45534 := by
  apply closeTree state45534 [state45532] cert45534
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree45532
  · decide
def state45577 := stateFrom [23, 1, 17, 0] 268894272 8602523650
def cert45577 : SearchTree := .node [(5, .node []), (7, .node []), (15, .node []), (19, .node []), (21, .node []), (27, .node []), (29, .node []), (32, .node [])]
theorem tree45577 : Closed state45577 := by
  apply closeTree state45577 [] cert45577
  · simp
  · decide
def state45616 := stateFrom [31, 24, 1, 17, 0] 1208418448 10763652106
def cert45616 : SearchTree := .node []
theorem tree45616 : Closed state45616 := by
  apply closeTree state45616 [] cert45616
  · simp
  · decide
def state45618 := stateFrom [24, 1, 17, 0] 134676608 8615103490
def cert45618 : SearchTree := .node [(4, .node [(21, .node [])]), (6, .node []), (8, .node []), (19, .node []), (20, .node []), (21, .node []), (28, .node []), (31, .hole 0)]
theorem tree45618 : Closed state45618 := by
  apply closeTree state45618 [state45616] cert45618
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree45616
  · decide
def state45661 := stateFrom [25, 1, 17, 0] 67567872 8640267778
def cert45661 : SearchTree := .node [(3, .node []), (7, .node []), (13, .node []), (19, .node []), (27, .node []), (29, .node []), (30, .node [])]
theorem tree45661 : Closed state45661 := by
  apply closeTree state45661 [] cert45661
  · simp
  · decide
def state45694 := stateFrom [27, 1, 17, 0] 17236992 8791261570
def cert45694 : SearchTree := .node [(3, .node []), (11, .node []), (14, .node []), (25, .node []), (31, .node [])]
theorem tree45694 : Closed state45694 := by
  apply closeTree state45694 [] cert45694
  · simp
  · decide
def state45729 := stateFrom [23, 19, 10, 28, 1, 17, 0] 42404352 14921807094
def cert45729 : SearchTree := .node [(7, .node [(14, .node [])]), (14, .node []), (32, .node [])]
theorem tree45729 : Closed state45729 := by
  apply closeTree state45729 [] cert45729
  · simp
  · decide
def state45738 := stateFrom [25, 19, 10, 28, 1, 17, 0] 42404352 15519483342
def cert45738 : SearchTree := .node [(7, .node [(14, .node [(32, .node [])])]), (14, .node [])]
theorem tree45738 : Closed state45738 := by
  apply closeTree state45738 [] cert45738
  · simp
  · decide
def state45740 := stateFrom [19, 10, 28, 1, 17, 0] 42404352 13304890566
def cert45740 : SearchTree := .node [(9, .node [(20, .node []), (32, .node [])]), (16, .node [(7, .node []), (32, .node [])]), (23, .hole 0), (25, .hole 1)]
theorem tree45740 : Closed state45740 := by
  apply closeTree state45740 [state45729, state45738] cert45740
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree45729
    · exact tree45738
  · decide
def state45744 := stateFrom [10, 28, 1, 17, 0] 42404352 9009366210
def cert45744 : SearchTree := .node [(19, .hole 0)]
theorem tree45744 : Closed state45744 := by
  apply closeTree state45744 [state45740] cert45744
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree45740
  · decide
def state45763 := stateFrom [28, 1, 17, 0] 8849408 8992587970
def cert45763 : SearchTree := .node [(5, .node []), (10, .hole 0), (12, .node []), (13, .node []), (19, .node []), (24, .node [])]
theorem tree45763 : Closed state45763 := by
  apply closeTree state45763 [state45744] cert45763
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree45744
  · decide
def state45793 := stateFrom [29, 1, 17, 0] 4657152 9395241058
def cert45793 : SearchTree := .node [(11, .node []), (13, .node []), (15, .node []), (19, .node []), (32, .node [])]
theorem tree45793 : Closed state45793 := by
  apply closeTree state45793 [] cert45793
  · simp
  · decide
def state45829 := stateFrom [16, 22, 14, 30, 1, 17, 0] 69673216 16917254270
def cert45829 : SearchTree := .node [(3, .node []), (24, .node [(29, .node [(11, .node [])])]), (29, .node [])]
theorem tree45829 : Closed state45829 := by
  apply closeTree state45829 [] cert45829
  · simp
  · decide
def state45836 := stateFrom [21, 22, 14, 30, 1, 17, 0] 69673216 12521067194
def cert45836 : SearchTree := .node [(3, .node []), (29, .node [])]
theorem tree45836 : Closed state45836 := by
  apply closeTree state45836 [] cert45836
  · simp
  · decide
def state45843 := stateFrom [22, 14, 30, 1, 17, 0] 69673216 12353294394
def cert45843 : SearchTree := .node [(8, .node [(24, .node [(29, .node [(3, .node []), (11, .node [])])]), (29, .node [])]), (16, .hole 0), (21, .hole 1), (26, .node [(10, .node [])])]
theorem tree45843 : Closed state45843 := by
  apply closeTree state45843 [state45829, state45836] cert45843
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree45829
    · exact tree45836
  · decide
def state45845 := stateFrom [14, 30, 1, 17, 0] 2564096 12349095994
def cert45845 : SearchTree := .node [(22, .hole 0)]
theorem tree45845 : Closed state45845 := by
  apply closeTree state45845 [state45843] cert45845
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree45843
  · decide
def state45857 := stateFrom [30, 1, 17, 0] 2564096 10200547378
def cert45857 : SearchTree := .node [(7, .node []), (12, .node []), (14, .hole 0), (19, .node []), (22, .node []), (24, .node [])]
theorem tree45857 : Closed state45857 := by
  apply closeTree state45857 [state45845] cert45857
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree45845
  · decide
def state45903 := stateFrom [21, 11, 31, 1, 17, 0] 18301952 12090091610
def cert45903 : SearchTree := .node [(10, .node [(30, .node [])]), (20, .node [(2, .node [(30, .node [])]), (30, .node [])]), (24, .node [(8, .node [])])]
theorem tree45903 : Closed state45903 := by
  apply closeTree state45903 [] cert45903
  · simp
  · decide
def state45905 := stateFrom [11, 31, 1, 17, 0] 18301952 12087986266
def cert45905 : SearchTree := .node [(21, .hole 0)]
theorem tree45905 : Closed state45905 := by
  apply closeTree state45905 [state45903] cert45905
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree45903
  · decide
end E34C.Sorted34
