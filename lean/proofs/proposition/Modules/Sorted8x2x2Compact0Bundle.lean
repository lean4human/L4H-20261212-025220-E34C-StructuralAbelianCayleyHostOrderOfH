import Sorted8x2x2CompactBase

namespace E34C.Sorted8x2x2
set_option maxRecDepth 10000
def state81 := stateFrom [19, 4, 2, 1, 0] 545423402 1342963796
def cert81 : SearchTree := .node []
theorem tree81 : Closed state81 := by
  apply closeTree state81 [] cert81
  · simp
  · decide
def state85 := stateFrom [20, 4, 2, 1, 0] 541147178 1345335380
def cert85 : SearchTree := .node []
theorem tree85 : Closed state85 := by
  apply closeTree state85 [] cert85
  · simp
  · decide
def state88 := stateFrom [21, 4, 2, 1, 0] 545423402 1345335380
def cert88 : SearchTree := .node []
theorem tree88 : Closed state88 := by
  apply closeTree state88 [] cert88
  · simp
  · decide
def state92 := stateFrom [22, 4, 2, 1, 0] 538185770 1354809428
def cert92 : SearchTree := .node []
theorem tree92 : Closed state92 := by
  apply closeTree state92 [] cert92
  · simp
  · decide
def state95 := stateFrom [23, 4, 2, 1, 0] 539500586 1354809428
def cert95 : SearchTree := .node []
theorem tree95 : Closed state95 := by
  apply closeTree state95 [] cert95
  · simp
  · decide
def state99 := stateFrom [26, 4, 2, 1, 0] 557859114 1543507028
def cert99 : SearchTree := .node []
theorem tree99 : Closed state99 := by
  apply closeTree state99 [] cert99
  · simp
  · decide
def state101 := stateFrom [31, 4, 2, 1, 0] 671090730 3489661140
def cert101 : SearchTree := .node []
theorem tree101 : Closed state101 := by
  apply closeTree state101 [] cert101
  · simp
  · decide
def state102 := stateFrom [4, 2, 1, 0] 536870954 1342177364
def cert102 : SearchTree := .node [(7, .node [(31, .node [(29, .node [])])]), (9, .node []), (11, .node []), (16, .node []), (17, .node []), (18, .node []), (19, .hole 0), (20, .hole 1), (21, .hole 2), (22, .hole 3), (23, .hole 4), (26, .hole 5), (31, .hole 6)]
theorem tree102 : Closed state102 := by
  apply closeTree state102 [state81, state85, state88, state92, state95, state99, state101] cert102
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree81
    · exact tree85
    · exact tree88
    · exact tree92
    · exact tree95
    · exact tree99
    · exact tree101
  · decide
def state137 := stateFrom [8, 2, 1, 0] 33554954 83887364
def cert137 : SearchTree := .node [(11, .node [(27, .node [(16, .node []), (19, .node []), (25, .node [])])]), (17, .node []), (19, .node []), (27, .node [])]
theorem tree137 : Closed state137 := by
  apply closeTree state137 [] cert137
  · simp
  · decide
def state209 := stateFrom [26, 9, 2, 1, 0] 17301770 234884612
def cert209 : SearchTree := .node []
theorem tree209 : Closed state209 := by
  apply closeTree state209 [] cert209
  · simp
  · decide
def state210 := stateFrom [9, 2, 1, 0] 16777482 167774724
def cert210 : SearchTree := .node [(10, .node [(26, .node [(16, .node []), (19, .node []), (24, .node [])])]), (12, .node []), (17, .node []), (19, .node []), (26, .hole 0)]
theorem tree210 : Closed state210 := by
  apply closeTree state210 [state209] cert210
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree209
  · decide
def state302 := stateFrom [19, 10, 2, 1, 0] 167905802 84673796
def cert302 : SearchTree := .node []
theorem tree302 : Closed state302 := by
  apply closeTree state302 [] cert302
  · simp
  · decide
def state303 := stateFrom [25, 10, 2, 1, 0] 134744074 117442308
def cert303 : SearchTree := .node []
theorem tree303 : Closed state303 := by
  apply closeTree state303 [] cert303
  · simp
  · decide
def state304 := stateFrom [10, 2, 1, 0] 134219786 83887364
def cert304 : SearchTree := .node [(4, .node [(5, .node [])]), (9, .node [(25, .node [(16, .node []), (19, .node []), (27, .node [])])]), (17, .node []), (19, .hole 0), (25, .hole 1)]
theorem tree304 : Closed state304 := by
  apply closeTree state304 [state302, state303] cert304
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree302
    · exact tree303
  · decide
def state348 := stateFrom [19, 11, 2, 1, 0] 84018442 168561156
def cert348 : SearchTree := .node []
theorem tree348 : Closed state348 := by
  apply closeTree state348 [] cert348
  · simp
  · decide
def state349 := stateFrom [24, 11, 2, 1, 0] 67634186 184552196
def cert349 : SearchTree := .node []
theorem tree349 : Closed state349 := by
  apply closeTree state349 [] cert349
  · simp
  · decide
def state350 := stateFrom [11, 2, 1, 0] 67109898 167774724
def cert350 : SearchTree := .node [(4, .node [(5, .node [])]), (8, .node [(24, .node [(16, .node []), (19, .node []), (26, .node [])])]), (17, .node []), (19, .hole 0), (24, .hole 1)]
theorem tree350 : Closed state350 := by
  apply closeTree state350 [state348, state349] cert350
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree348
    · exact tree349
  · decide
def state451 := stateFrom [10, 18, 2, 1, 0] 17301770 201657348
def cert451 : SearchTree := .node [(11, .node []), (27, .node [])]
theorem tree451 : Closed state451 := by
  apply closeTree state451 [] cert451
  · simp
  · decide
def state471 := stateFrom [17, 18, 2, 1, 0] 524298 458756
def cert471 : SearchTree := .node []
theorem tree471 : Closed state471 := by
  apply closeTree state471 [] cert471
  · simp
  · decide
def state472 := stateFrom [18, 2, 1, 0] 524298 327684
def cert472 : SearchTree := .node [(4, .node []), (8, .node [(9, .node []), (25, .node [])]), (9, .node [(24, .node [])]), (10, .hole 0), (11, .node [(26, .node [])]), (17, .hole 1)]
theorem tree472 : Closed state472 := by
  apply closeTree state472 [state451, state471] cert472
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree451
    · exact tree471
  · decide
def state553 := stateFrom [10, 19, 2, 1, 0] 50594570 201985028
def cert553 : SearchTree := .node [(11, .node []), (26, .node [])]
theorem tree553 : Closed state553 := by
  apply closeTree state553 [] cert553
  · simp
  · decide
def state573 := stateFrom [16, 19, 2, 1, 0] 262154 720900
def cert573 : SearchTree := .node []
theorem tree573 : Closed state573 := by
  apply closeTree state573 [] cert573
  · simp
  · decide
def state574 := stateFrom [19, 2, 1, 0] 262154 655364
def cert574 : SearchTree := .node [(4, .node []), (8, .node [(9, .node []), (24, .node [])]), (9, .node [(25, .node [])]), (10, .hole 0), (11, .node [(27, .node [])]), (16, .hole 1)]
theorem tree574 : Closed state574 := by
  apply closeTree state574 [state553, state573] cert574
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree553
    · exact tree573
  · decide
def state575 := stateFrom [2, 1, 0] 10 4
def cert575 : SearchTree := .node [(4, .hole 0), (8, .hole 1), (9, .hole 2), (10, .hole 3), (11, .hole 4), (16, .node [(4, .node []), (19, .node [])]), (17, .node [(4, .node []), (18, .node [])]), (18, .hole 5), (19, .hole 6)]
theorem tree575 : Closed state575 := by
  apply closeTree state575 [state102, state137, state210, state304, state350, state472, state574] cert575
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree102
    · exact tree137
    · exact tree210
    · exact tree304
    · exact tree350
    · exact tree472
    · exact tree574
  · decide
def state613 := stateFrom [29, 9, 3, 6, 4, 1, 0] 2751464610 1527782236
def cert613 : SearchTree := .node [(23, .node []), (24, .node [])]
theorem tree613 : Closed state613 := by
  apply closeTree state613 [] cert613
  · simp
  · decide
def state620 := stateFrom [31, 9, 3, 6, 4, 1, 0] 2751464610 1530940252
def cert620 : SearchTree := .node [(21, .node []), (24, .node [])]
theorem tree620 : Closed state620 := by
  apply closeTree state620 [] cert620
  · simp
  · decide
def state621 := stateFrom [9, 3, 6, 4, 1, 0] 2751464610 1392509788
def cert621 : SearchTree := .node [(10, .node [(13, .node [(15, .node [])]), (15, .node []), (16, .node [])]), (26, .node []), (29, .hole 0), (31, .hole 1)]
theorem tree621 : Closed state621 := by
  apply closeTree state621 [state613, state620] cert621
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree613
    · exact tree620
  · decide
def state652 := stateFrom [29, 11, 3, 6, 4, 1, 0] 2701132194 1581272668
def cert652 : SearchTree := .node [(21, .node []), (26, .node [])]
theorem tree652 : Closed state652 := by
  apply closeTree state652 [] cert652
  · simp
  · decide
def state660 := stateFrom [31, 11, 3, 6, 4, 1, 0] 2701132194 1578114652
def cert660 : SearchTree := .node [(23, .node []), (26, .node [])]
theorem tree660 : Closed state660 := by
  apply closeTree state660 [] cert660
  · simp
  · decide
def state661 := stateFrom [11, 3, 6, 4, 1, 0] 2701132194 1543507036
def cert661 : SearchTree := .node [(8, .node [(13, .node [(15, .node [])]), (15, .node []), (16, .node [])]), (24, .node []), (29, .hole 0), (31, .hole 1)]
theorem tree661 : Closed state661 := by
  apply closeTree state661 [state652, state660] cert661
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree652
    · exact tree660
  · decide
def state678 := stateFrom [3, 6, 4, 1, 0] 2684354722 1342177372
def cert678 : SearchTree := .node [(9, .hole 0), (11, .hole 1)]
theorem tree678 : Closed state678 := by
  apply closeTree state678 [state621, state661] cert678
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree621
    · exact tree661
  · decide
def state717 := stateFrom [6, 4, 1, 0] 2684354722 1342177364
def cert717 : SearchTree := .node [(3, .hole 0), (9, .node []), (11, .node []), (20, .node []), (21, .node []), (22, .node []), (23, .node [])]
theorem tree717 : Closed state717 := by
  apply closeTree state717 [state678] cert717
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree678
  · decide
end E34C.Sorted8x2x2

namespace E34C.Sorted8x2x2
set_option maxRecDepth 10000
def state782 := stateFrom [10, 4, 1, 0] 671090722 1409287248
def cert782 : SearchTree := .node [(3, .node []), (7, .node []), (9, .node []), (15, .node []), (17, .node []), (20, .node []), (31, .node [])]
theorem tree782 : Closed state782 := by
  apply closeTree state782 [] cert782
  · simp
  · decide
def state855 := stateFrom [29, 25, 9, 12, 4, 1, 0] 539041826 319951632
def cert855 : SearchTree := .node [(14, .node []), (15, .node []), (30, .node []), (31, .node [])]
theorem tree855 : Closed state855 := by
  apply closeTree state855 [] cert855
  · simp
  · decide
def state858 := stateFrom [25, 9, 12, 4, 1, 0] 539041826 319820560
def cert858 : SearchTree := .node [(16, .node []), (21, .node [(6, .node []), (7, .node []), (22, .node []), (23, .node [])]), (29, .hole 0)]
theorem tree858 : Closed state858 := by
  apply closeTree state858 [state855] cert858
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree855
  · decide
def state859 := stateFrom [9, 12, 4, 1, 0] 538976290 319820560
def cert859 : SearchTree := .node [(25, .hole 0)]
theorem tree859 : Closed state859 := by
  apply closeTree state859 [state858] cert859
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree858
  · decide
def state869 := stateFrom [12, 4, 1, 0] 538976290 286265616
def cert869 : SearchTree := .node [(9, .hole 0), (10, .node []), (17, .node []), (25, .node [])]
theorem tree869 : Closed state869 := by
  apply closeTree state869 [state859] cert869
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree859
  · decide
def state913 := stateFrom [14, 4, 1, 0] 545292322 339756048
def cert913 : SearchTree := .node [(6, .node []), (9, .node []), (11, .node []), (12, .node []), (19, .node []), (25, .node []), (27, .node [])]
theorem tree913 : Closed state913 := by
  apply closeTree state913 [] cert913
  · simp
  · decide
def state944 := stateFrom [16, 4, 1, 0] 537002018 269553680
def cert944 : SearchTree := .node [(2, .node []), (6, .node []), (13, .node [(21, .node [])]), (21, .node [])]
theorem tree944 : Closed state944 := by
  apply closeTree state944 [] cert944
  · simp
  · decide
def state1021 := stateFrom [29, 20, 12, 17, 4, 1, 0] 553713954 305279504
def cert1021 : SearchTree := .node [(14, .node []), (15, .node []), (30, .node []), (31, .node [])]
theorem tree1021 : Closed state1021 := by
  apply closeTree state1021 [] cert1021
  · simp
  · decide
def state1024 := stateFrom [20, 12, 17, 4, 1, 0] 553713954 271724560
def cert1024 : SearchTree := .node [(8, .node [(10, .node []), (11, .node []), (26, .node []), (27, .node [])]), (24, .node []), (29, .hole 0)]
theorem tree1024 : Closed state1024 := by
  apply closeTree state1024 [state1021] cert1024
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1021
  · decide
def state1025 := stateFrom [12, 17, 4, 1, 0] 553713954 271724560
def cert1025 : SearchTree := .node [(20, .hole 0)]
theorem tree1025 : Closed state1025 := by
  apply closeTree state1025 [state1024] cert1025
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1024
  · decide
def state1032 := stateFrom [17, 4, 1, 0] 536936482 270671888
def cert1032 : SearchTree := .node [(2, .node []), (6, .node []), (12, .hole 0), (14, .node []), (20, .node [])]
theorem tree1032 : Closed state1032 := by
  apply closeTree state1032 [state1025] cert1032
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1025
  · decide
def state1055 := stateFrom [20, 4, 1, 0] 538976290 269553680
def cert1055 : SearchTree := .node [(6, .node []), (9, .node []), (14, .node []), (17, .node []), (25, .node [])]
theorem tree1055 : Closed state1055 := by
  apply closeTree state1055 [] cert1055
  · simp
  · decide
def state1078 := stateFrom [21, 4, 1, 0] 537923618 270671888
def cert1078 : SearchTree := .node [(6, .node []), (9, .node []), (14, .node []), (16, .node []), (24, .node [])]
theorem tree1078 : Closed state1078 := by
  apply closeTree state1078 [] cert1078
  · simp
  · decide
def state1084 := stateFrom [24, 4, 1, 0] 570425890 286265616
def cert1084 : SearchTree := .node [(17, .node []), (21, .node [])]
theorem tree1084 : Closed state1084 := by
  apply closeTree state1084 [] cert1084
  · simp
  · decide
def state1094 := stateFrom [25, 4, 1, 0] 553648418 304095760
def cert1094 : SearchTree := .node [(10, .node []), (20, .node [])]
theorem tree1094 : Closed state1094 := by
  apply closeTree state1094 [] cert1094
  · simp
  · decide
def state1202 := stateFrom [21, 25, 9, 28, 4, 1, 0] 539041826 319951632
def cert1202 : SearchTree := .node [(6, .node []), (7, .node []), (22, .node []), (23, .node [])]
theorem tree1202 : Closed state1202 := by
  apply closeTree state1202 [] cert1202
  · simp
  · decide
def state1209 := stateFrom [25, 9, 28, 4, 1, 0] 539041826 318767888
def cert1209 : SearchTree := .node [(13, .node [(14, .node []), (15, .node []), (30, .node []), (31, .node [])]), (16, .node []), (21, .hole 0)]
theorem tree1209 : Closed state1209 := by
  apply closeTree state1209 [state1202] cert1209
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1202
  · decide
def state1210 := stateFrom [9, 28, 4, 1, 0] 538976290 318767888
def cert1210 : SearchTree := .node [(25, .hole 0)]
theorem tree1210 : Closed state1210 := by
  apply closeTree state1210 [state1209] cert1210
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1209
  · decide
def state1243 := stateFrom [17, 28, 4, 1, 0] 538976290 285409552
def cert1243 : SearchTree := .node []
theorem tree1243 : Closed state1243 := by
  apply closeTree state1243 [] cert1243
  · simp
  · decide
def state1244 := stateFrom [21, 28, 4, 1, 0] 570556962 288370960
def cert1244 : SearchTree := .node []
theorem tree1244 : Closed state1244 := by
  apply closeTree state1244 [] cert1244
  · simp
  · decide
def state1245 := stateFrom [25, 28, 4, 1, 0] 538976290 318767888
def cert1245 : SearchTree := .node []
theorem tree1245 : Closed state1245 := by
  apply closeTree state1245 [] cert1245
  · simp
  · decide
def state1246 := stateFrom [28, 4, 1, 0] 536870946 285212944
def cert1246 : SearchTree := .node [(2, .node [(3, .node [])]), (6, .node []), (9, .hole 0), (10, .node []), (13, .node []), (14, .node []), (16, .node [(17, .node [])]), (17, .hole 1), (21, .hole 2), (25, .hole 3)]
theorem tree1246 : Closed state1246 := by
  apply closeTree state1246 [state1210, state1243, state1244, state1245] cert1246
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree1210
    · exact tree1243
    · exact tree1244
    · exact tree1245
  · decide
def state1247 := stateFrom [4, 1, 0] 536870946 268435472
def cert1247 : SearchTree := .node [(6, .hole 0), (8, .node [(2, .node []), (10, .node []), (13, .node []), (17, .node [])]), (10, .hole 1), (12, .hole 2), (13, .node [(16, .node [])]), (14, .hole 3), (16, .hole 4), (17, .hole 5), (20, .hole 6), (21, .hole 7), (24, .hole 8), (25, .hole 9), (28, .hole 10)]
theorem tree1247 : Closed state1247 := by
  apply closeTree state1247 [state717, state782, state869, state913, state944, state1032, state1055, state1078, state1084, state1094, state1246] cert1247
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree717
    · exact tree782
    · exact tree869
    · exact tree913
    · exact tree944
    · exact tree1032
    · exact tree1055
    · exact tree1078
    · exact tree1084
    · exact tree1094
    · exact tree1246
  · decide
def state1305 := stateFrom [3, 10, 8, 1, 0] 167774722 83887372
def cert1305 : SearchTree := .node [(17, .node [(18, .node []), (25, .node []), (27, .node [])]), (19, .node [(16, .node []), (25, .node []), (27, .node [])])]
theorem tree1305 : Closed state1305 := by
  apply closeTree state1305 [] cert1305
  · simp
  · decide
def state1309 := stateFrom [10, 8, 1, 0] 167774722 83887364
def cert1309 : SearchTree := .node [(3, .hole 0), (17, .node []), (19, .node [])]
theorem tree1309 : Closed state1309 := by
  apply closeTree state1309 [state1305] cert1309
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1305
  · decide
def state1380 := stateFrom [10, 24, 8, 1, 0] 33817094 218172672
def cert1380 : SearchTree := .node [(11, .node []), (27, .node [])]
theorem tree1380 : Closed state1380 := by
  apply closeTree state1380 [] cert1380
  · simp
  · decide
end E34C.Sorted8x2x2
