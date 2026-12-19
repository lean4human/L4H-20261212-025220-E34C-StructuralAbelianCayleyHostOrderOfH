import Sorted35Compact38Bundle

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state22677 := stateFrom [19, 27, 7, 26, 17, 1, 0] 17215095810 9605354436
def cert22677 : SearchTree := .node [(3, .node [(9, .node [])]), (9, .node [])]
theorem tree22677 : Closed state22677 := by
  apply closeTree state22677 [] cert22677
  · simp
  · decide
def state22689 := stateFrom [27, 7, 26, 17, 1, 0] 17215095810 1007027136
def cert22689 : SearchTree := .node [(15, .node [(5, .node [(31, .node [])]), (30, .node []), (31, .node [])]), (19, .hole 0), (34, .node [(9, .node []), (24, .node [])])]
theorem tree22689 : Closed state22689 := by
  apply closeTree state22689 [state22677] cert22689
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree22677
  · decide
def state22693 := stateFrom [7, 26, 17, 1, 0] 17214014466 872809152
def cert22693 : SearchTree := .node [(27, .hole 0)]
theorem tree22693 : Closed state22693 := by
  apply closeTree state22693 [state22689] cert22693
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree22689
  · decide
def state22730 := stateFrom [26, 17, 1, 0] 17214014466 67502592
def cert22730 : SearchTree := .node [(4, .node []), (6, .node []), (7, .hole 0), (18, .node []), (21, .node []), (23, .node []), (27, .node []), (33, .node [])]
theorem tree22730 : Closed state22730 := by
  apply closeTree state22730 [state22693] cert22730
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree22693
  · decide
def state22777 := stateFrom [27, 17, 1, 0] 17247568386 168166656
def cert22777 : SearchTree := .node [(8, .node []), (11, .node []), (18, .node []), (28, .node []), (33, .node [])]
theorem tree22777 : Closed state22777 := by
  apply closeTree state22777 [] cert22777
  · simp
  · decide
def state22818 := stateFrom [28, 17, 1, 0] 17314676994 285608064
def cert22818 : SearchTree := .node [(5, .node []), (12, .node []), (13, .node []), (18, .node []), (25, .node []), (29, .node []), (33, .node [])]
theorem tree22818 : Closed state22818 := by
  apply closeTree state22818 [] cert22818
  · simp
  · decide
def state22849 := stateFrom [29, 17, 1, 0] 17448894594 545656896
def cert22849 : SearchTree := .node [(10, .node []), (18, .node []), (24, .node []), (30, .node []), (31, .node []), (33, .node [])]
theorem tree22849 : Closed state22849 := by
  apply closeTree state22849 [] cert22849
  · simp
  · decide
def state22891 := stateFrom [24, 23, 30, 17, 1, 0] 17985765570 1103509536
def cert22891 : SearchTree := .node [(6, .node [(12, .node []), (13, .node [])]), (34, .node [(15, .node [(27, .node [(21, .node [])])]), (27, .node [])])]
theorem tree22891 : Closed state22891 := by
  apply closeTree state22891 [] cert22891
  · simp
  · decide
def state22895 := stateFrom [23, 30, 17, 1, 0] 17985765570 1086730272
def cert22895 : SearchTree := .node [(24, .hole 0)]
theorem tree22895 : Closed state22895 := by
  apply closeTree state22895 [state22891] cert22895
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree22891
  · decide
def state22904 := stateFrom [30, 17, 1, 0] 17717329986 1078337568
def cert22904 : SearchTree := .node [(11, .node []), (14, .node []), (18, .node []), (23, .hole 0), (24, .node [])]
theorem tree22904 : Closed state22904 := by
  apply closeTree state22904 [state22895] cert22904
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree22895
  · decide
def state22952 := stateFrom [34, 32, 12, 31, 17, 1, 0] 18255282210 15064266780
def cert22952 : SearchTree := .node [(14, .node []), (29, .node [])]
theorem tree22952 : Closed state22952 := by
  apply closeTree state22952 [] cert22952
  · simp
  · decide
def state22953 := stateFrom [32, 12, 31, 17, 1, 0] 18255282210 6470129688
def cert22953 : SearchTree := .node [(5, .node [(10, .node []), (25, .node [])]), (10, .node []), (19, .node [(3, .node []), (14, .node [])]), (25, .node []), (34, .hole 0)]
theorem tree22953 : Closed state22953 := by
  apply closeTree state22953 [state22952] cert22953
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree22952
  · decide
def state22954 := stateFrom [12, 31, 17, 1, 0] 18254200866 2175162384
def cert22954 : SearchTree := .node [(32, .hole 0)]
theorem tree22954 : Closed state22954 := by
  apply closeTree state22954 [state22953] cert22954
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree22953
  · decide
def state22978 := stateFrom [31, 17, 1, 0] 18254200866 2149990416
def cert22978 : SearchTree := .node [(11, .node []), (12, .hole 0), (15, .node []), (18, .node []), (22, .node []), (32, .node [])]
theorem tree22978 : Closed state22978 := by
  apply closeTree state22978 [state22954] cert22978
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree22954
  · decide
def state23016 := stateFrom [32, 17, 1, 0] 19327942674 4296441864
def cert23016 : SearchTree := .node [(13, .node []), (18, .node []), (21, .node []), (24, .node []), (25, .node []), (28, .node []), (33, .node [])]
theorem tree23016 : Closed state23016 := by
  apply closeTree state23016 [] cert23016
  · simp
  · decide
def state23017 := stateFrom [17, 1, 0] 17180459010 393216
def cert23017 : SearchTree := .node [(20, .hole 0), (21, .node [(5, .node []), (6, .node []), (18, .node []), (22, .node []), (32, .node []), (33, .node [])]), (22, .hole 1), (23, .hole 2), (24, .hole 3), (25, .hole 4), (26, .hole 5), (27, .hole 6), (28, .hole 7), (29, .hole 8), (30, .hole 9), (31, .hole 10), (32, .hole 11)]
theorem tree23017 : Closed state23017 := by
  apply closeTree state23017 [state22393, state22476, state22539, state22596, state22627, state22730, state22777, state22818, state22849, state22904, state22978, state23016] cert23017
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree22393
    · exact tree22476
    · exact tree22539
    · exact tree22596
    · exact tree22627
    · exact tree22730
    · exact tree22777
    · exact tree22818
    · exact tree22849
    · exact tree22904
    · exact tree22978
    · exact tree23016
  · decide
def state23100 := stateFrom [20, 22, 19, 1, 0] 25772310534 4300840968
def cert23100 : SearchTree := .node []
theorem tree23100 : Closed state23100 := by
  apply closeTree state23100 [] cert23100
  · simp
  · decide
def state23105 := stateFrom [23, 22, 19, 1, 0] 19329859602 4308152328
def cert23105 : SearchTree := .node []
theorem tree23105 : Closed state23105 := by
  apply closeTree state23105 [] cert23105
  · simp
  · decide
def state23111 := stateFrom [33, 22, 19, 1, 0] 17199155202 12889694220
def cert23111 : SearchTree := .node []
theorem tree23111 : Closed state23111 := by
  apply closeTree state23111 [] cert23111
  · simp
  · decide
def state23112 := stateFrom [22, 19, 1, 0] 17182375938 4299759624
def cert23112 : SearchTree := .node [(4, .node [(5, .node [(14, .node []), (17, .node [(31, .node []), (32, .node [])])])]), (5, .node []), (8, .node []), (20, .hole 0), (23, .hole 1), (33, .hole 2)]
theorem tree23112 : Closed state23112 := by
  apply closeTree state23112 [state23100, state23105, state23111] cert23112
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree23100
    · exact tree23105
    · exact tree23111
  · decide
def state23187 := stateFrom [26, 32, 6, 23, 19, 1, 0] 17251574274 8365118712
def cert23187 : SearchTree := .node [(4, .node []), (8, .node [])]
theorem tree23187 : Closed state23187 := by
  apply closeTree state23187 [] cert23187
  · simp
  · decide
def state23189 := stateFrom [32, 6, 23, 19, 1, 0] 17251574274 8062046328
def cert23189 : SearchTree := .node [(9, .node [(8, .node [])]), (13, .node [(4, .node []), (30, .node [])]), (17, .node [(4, .node []), (8, .node [])]), (26, .hole 0)]
theorem tree23189 : Closed state23189 := by
  apply closeTree state23189 [state23187] cert23189
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree23187
  · decide
def state23191 := stateFrom [6, 23, 19, 1, 0] 17184464898 3767079024
def cert23191 : SearchTree := .node [(32, .hole 0)]
theorem tree23191 : Closed state23191 := by
  apply closeTree state23191 [state23189] cert23191
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree23189
  · decide
def state23203 := stateFrom [20, 23, 19, 1, 0] 21479432202 2157547536
def cert23203 : SearchTree := .node [(21, .node [])]
theorem tree23203 : Closed state23203 := by
  apply closeTree state23203 [] cert23203
  · simp
  · decide
def state23208 := stateFrom [21, 23, 19, 1, 0] 25774399494 2159661072
def cert23208 : SearchTree := .node []
theorem tree23208 : Closed state23208 := by
  apply closeTree state23208 [] cert23208
  · simp
  · decide
def state23213 := stateFrom [24, 23, 19, 1, 0] 18258206754 2173245456
def cert23213 : SearchTree := .node []
theorem tree23213 : Closed state23213 := by
  apply closeTree state23213 [] cert23213
  · simp
  · decide
def state23217 := stateFrom [28, 23, 19, 1, 0] 18325316130 2559119760
def cert23217 : SearchTree := .node []
theorem tree23217 : Closed state23217 := by
  apply closeTree state23217 [] cert23217
  · simp
  · decide
def state23220 := stateFrom [32, 23, 19, 1, 0] 17251574274 6451433496
def cert23220 : SearchTree := .node []
theorem tree23220 : Closed state23220 := by
  apply closeTree state23220 [] cert23220
  · simp
  · decide
end E34C.Sorted35

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state23222 := stateFrom [23, 19, 1, 0] 17184464898 2156466192
def cert23222 : SearchTree := .node [(5, .node [(6, .node [(13, .node [(31, .node [])]), (21, .node [(3, .node []), (8, .node [])]), (34, .node [])])]), (6, .hole 0), (20, .hole 1), (21, .hole 2), (24, .hole 3), (28, .hole 4), (32, .hole 5)]
theorem tree23222 : Closed state23222 := by
  apply closeTree state23222 [state23191, state23203, state23208, state23213, state23217, state23220] cert23222
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree23191
    · exact tree23203
    · exact tree23208
    · exact tree23213
    · exact tree23217
    · exact tree23220
  · decide
def state23254 := stateFrom [7, 6, 24, 19, 1, 0] 17192857602 1896417504
def cert23254 : SearchTree := .node [(17, .node [(16, .node [])]), (22, .node [(9, .node []), (10, .node []), (21, .node [])]), (34, .node [(33, .node [])])]
theorem tree23254 : Closed state23254 := by
  apply closeTree state23254 [] cert23254
  · simp
  · decide
def state23264 := stateFrom [6, 24, 19, 1, 0] 17192857602 1627981920
def cert23264 : SearchTree := .node [(7, .hole 0)]
theorem tree23264 : Closed state23264 := by
  apply closeTree state23264 [state23254] cert23264
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree23254
  · decide
def state23307 := stateFrom [24, 19, 1, 0] 17188655106 1091110944
def cert23307 : SearchTree := .node [(4, .node []), (6, .hole 0), (7, .node []), (20, .node []), (21, .node []), (25, .node [(31, .node [])]), (31, .node [])]
theorem tree23307 : Closed state23307 := by
  apply closeTree state23307 [state23264] cert23307
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree23264
  · decide
def state23333 := stateFrom [17, 8, 7, 25, 19, 1, 0] 17205434370 9630713796
def cert23333 : SearchTree := .node [(5, .node []), (16, .node [(29, .node [])]), (28, .node []), (29, .node [])]
theorem tree23333 : Closed state23333 := by
  apply closeTree state23333 [] cert23333
  · simp
  · decide
def state23350 := stateFrom [34, 8, 7, 25, 19, 1, 0] 17205434370 9631795140
def cert23350 : SearchTree := .node [(10, .node []), (22, .node []), (33, .node [])]
theorem tree23350 : Closed state23350 := by
  apply closeTree state23350 [] cert23350
  · simp
  · decide
def state23351 := stateFrom [8, 7, 25, 19, 1, 0] 17205434370 973669824
def cert23351 : SearchTree := .node [(11, .node [(10, .node []), (22, .node []), (29, .node [])]), (17, .hole 0), (23, .node [(5, .node []), (22, .node [])]), (34, .hole 1)]
theorem tree23351 : Closed state23351 := by
  apply closeTree state23351 [state23333, state23350] cert23351
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree23333
    · exact tree23350
  · decide
def state23357 := stateFrom [7, 25, 19, 1, 0] 17205434370 839451840
def cert23357 : SearchTree := .node [(8, .hole 0)]
theorem tree23357 : Closed state23357 := by
  apply closeTree state23357 [state23351] cert23357
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree23351
  · decide
def state23395 := stateFrom [25, 19, 1, 0] 17197041666 571016256
def cert23395 : SearchTree := .node [(7, .hole 0), (8, .node [(20, .node [(23, .node [])])]), (14, .node []), (20, .node []), (22, .node []), (26, .node [])]
theorem tree23395 : Closed state23395 := by
  apply closeTree state23395 [state23357] cert23395
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree23357
  · decide
def state23434 := stateFrom [9, 8, 26, 19, 1, 0] 17230597122 470352768
def cert23434 : SearchTree := .node [(17, .node [(6, .node []), (28, .node [])]), (24, .node [(6, .node []), (13, .node []), (14, .node []), (23, .node [])])]
theorem tree23434 : Closed state23434 := by
  apply closeTree state23434 [] cert23434
  · simp
  · decide
def state23442 := stateFrom [8, 26, 19, 1, 0] 17230597122 470352768
def cert23442 : SearchTree := .node [(9, .hole 0)]
theorem tree23442 : Closed state23442 := by
  apply closeTree state23442 [state23434] cert23442
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree23434
  · decide
def state23476 := stateFrom [26, 19, 1, 0] 17213817858 336134784
def cert23476 : SearchTree := .node [(8, .hole 0), (9, .node []), (16, .node []), (20, .node []), (29, .node [])]
theorem tree23476 : Closed state23476 := by
  apply closeTree state23476 [state23442] cert23476
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree23442
  · decide
def state23547 := stateFrom [23, 27, 19, 1, 0] 19394855442 147403008
def cert23547 : SearchTree := .node [(28, .node [])]
theorem tree23547 : Closed state23547 := by
  apply closeTree state23547 [] cert23547
  · simp
  · decide
def state23560 := stateFrom [28, 27, 19, 1, 0] 17247371778 403243392
def cert23560 : SearchTree := .node [(29, .node [])]
theorem tree23560 : Closed state23560 := by
  apply closeTree state23560 [] cert23560
  · simp
  · decide
def state23565 := stateFrom [32, 27, 19, 1, 0] 18325316130 6577258776
def cert23565 : SearchTree := .node []
theorem tree23565 : Closed state23565 := by
  apply closeTree state23565 [] cert23565
  · simp
  · decide
def state23567 := stateFrom [27, 19, 1, 0] 17247371778 134807808
def cert23567 : SearchTree := .node [(4, .node []), (5, .node [(6, .node [])]), (6, .node [(28, .node [])]), (12, .node []), (20, .node []), (23, .hole 0), (28, .hole 1), (29, .node []), (32, .hole 2)]
theorem tree23567 : Closed state23567 := by
  apply closeTree state23567 [state23547, state23560, state23565] cert23567
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree23547
    · exact tree23560
    · exact tree23565
  · decide
def state23611 := stateFrom [28, 19, 1, 0] 17314480386 336134784
def cert23611 : SearchTree := .node [(6, .node []), (11, .node []), (20, .node []), (23, .node []), (29, .node [])]
theorem tree23611 : Closed state23611 := by
  apply closeTree state23611 [] cert23611
  · simp
  · decide
def state23653 := stateFrom [20, 11, 29, 19, 1, 0] 17650025346 588876864
def cert23653 : SearchTree := .node [(17, .node [(16, .node []), (25, .node [])]), (34, .node [(25, .node [])])]
theorem tree23653 : Closed state23653 := by
  apply closeTree state23653 [] cert23653
  · simp
  · decide
def state23658 := stateFrom [11, 29, 19, 1, 0] 17582915970 587795520
def cert23658 : SearchTree := .node [(12, .node [(17, .node [(16, .node []), (25, .node [])]), (34, .node [])]), (20, .hole 0)]
theorem tree23658 : Closed state23658 := by
  apply closeTree state23658 [state23653] cert23658
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree23653
  · decide
def state23699 := stateFrom [26, 29, 19, 1, 0] 21743665290 638125632
def cert23699 : SearchTree := .node []
theorem tree23699 : Closed state23699 := by
  apply closeTree state23699 [] cert23699
  · simp
  · decide
def state23701 := stateFrom [30, 29, 19, 1, 0] 17465477250 1644758112
def cert23701 : SearchTree := .node []
theorem tree23701 : Closed state23701 := by
  apply closeTree state23701 [] cert23701
  · simp
  · decide
def state23704 := stateFrom [29, 19, 1, 0] 17448697986 571016256
def cert23704 : SearchTree := .node [(11, .hole 0), (12, .node [(20, .node [(17, .node [(25, .node [])])])]), (20, .node []), (21, .node []), (22, .node []), (24, .node []), (26, .hole 1), (30, .hole 2)]
theorem tree23704 : Closed state23704 := by
  apply closeTree state23704 [state23658, state23699, state23701] cert23704
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree23658
    · exact tree23699
    · exact tree23701
  · decide
def state23730 := stateFrom [34, 13, 12, 30, 19, 1, 0] 17985568962 11844319284
def cert23730 : SearchTree := .node [(27, .node []), (33, .node [])]
theorem tree23730 : Closed state23730 := by
  apply closeTree state23730 [] cert23730
  · simp
  · decide
def state23731 := stateFrom [13, 12, 30, 19, 1, 0] 17985568962 1103706144
def cert23731 : SearchTree := .node [(17, .node [(10, .node []), (16, .node [])]), (28, .node [(21, .node []), (22, .node []), (27, .node [])]), (34, .hole 0)]
theorem tree23731 : Closed state23731 := by
  apply closeTree state23731 [state23730] cert23731
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree23730
  · decide
def state23738 := stateFrom [12, 30, 19, 1, 0] 17985568962 1099503648
def cert23738 : SearchTree := .node [(13, .hole 0)]
theorem tree23738 : Closed state23738 := by
  apply closeTree state23738 [state23731] cert23738
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree23731
  · decide
def state23760 := stateFrom [30, 19, 1, 0] 17717133378 1091110944
def cert23760 : SearchTree := .node [(12, .hole 0), (13, .node []), (20, .node []), (31, .node [])]
theorem tree23760 : Closed state23760 := by
  apply closeTree state23760 [state23738] cert23760
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree23738
  · decide
end E34C.Sorted35
