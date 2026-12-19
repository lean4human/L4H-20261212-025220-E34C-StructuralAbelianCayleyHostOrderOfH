import Sorted33Compact18Bundle

namespace E34C.Sorted33
set_option maxRecDepth 10000
def state12196 := stateFrom [7, 22, 16, 1, 0] 4314141186 205719744
def cert12196 : SearchTree := .node [(31, .node [(9, .node [(27, .node [])]), (18, .node [(3, .node []), (27, .node [])]), (24, .node [(3, .node [])])])]
theorem tree12196 : Closed state12196 := by
  apply closeTree state12196 [] cert12196
  · simp
  · decide
def state12207 := stateFrom [22, 16, 1, 0] 4297363458 138610752
def cert12207 : SearchTree := .node [(4, .node []), (7, .hole 0), (31, .node [])]
theorem tree12207 : Closed state12207 := by
  apply closeTree state12207 [state12196] cert12207
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree12196
  · decide
def state12230 := stateFrom [23, 16, 1, 0] 4299458562 75695232
def cert12230 : SearchTree := .node [(5, .node []), (17, .node []), (24, .node []), (27, .node []), (31, .node [])]
theorem tree12230 : Closed state12230 := by
  apply closeTree state12230 [] cert12230
  · simp
  · decide
def state12268 := stateFrom [24, 16, 1, 0] 4303651842 50529024
def cert12268 : SearchTree := .node [(6, .node []), (9, .node []), (17, .node []), (26, .node [])]
theorem tree12268 : Closed state12268 := by
  apply closeTree state12268 [] cert12268
  · simp
  · decide
def state12301 := stateFrom [26, 16, 1, 0] 4328816898 75695232
def cert12301 : SearchTree := .node [(11, .node []), (17, .node []), (24, .node []), (27, .node [])]
theorem tree12301 : Closed state12301 := by
  apply closeTree state12301 [] cert12301
  · simp
  · decide
def state12326 := stateFrom [27, 16, 1, 0] 4362371202 138610752
def cert12326 : SearchTree := .node [(9, .node []), (12, .node []), (23, .node []), (31, .node [])]
theorem tree12326 : Closed state12326 := by
  apply closeTree state12326 [] cert12326
  · simp
  · decide
def state12356 := stateFrom [28, 16, 1, 0] 4429480002 270733344
def cert12356 : SearchTree := .node [(10, .node []), (13, .node []), (17, .node []), (22, .node [])]
theorem tree12356 : Closed state12356 := by
  apply closeTree state12356 [] cert12356
  · simp
  · decide
def state12396 := stateFrom [30, 29, 16, 1, 0] 4564238370 1611866136
def cert12396 : SearchTree := .node []
theorem tree12396 : Closed state12396 := by
  apply closeTree state12396 [] cert12396
  · simp
  · decide
def state12397 := stateFrom [29, 16, 1, 0] 4563697698 538124304
def cert12397 : SearchTree := .node [(11, .node [(30, .node [(5, .node [(23, .node [])]), (32, .node [(13, .node [])])])]), (14, .node []), (24, .node []), (30, .hole 0)]
theorem tree12397 : Closed state12397 := by
  apply closeTree state12397 [state12396] cert12397
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree12396
  · decide
def state12429 := stateFrom [30, 16, 1, 0] 4832133138 1074479112
def cert12429 : SearchTree := .node [(12, .node []), (17, .node []), (20, .node []), (23, .node []), (31, .node [])]
theorem tree12429 : Closed state12429 := by
  apply closeTree state12429 [] cert12429
  · simp
  · decide
def state12430 := stateFrom [16, 1, 0] 4295262210 196608
def cert12430 : SearchTree := .node [(19, .hole 0), (20, .node [(5, .node []), (6, .node []), (17, .node []), (21, .node []), (30, .node []), (31, .node [])]), (21, .hole 1), (22, .hole 2), (23, .hole 3), (24, .hole 4), (26, .hole 5), (27, .hole 6), (28, .hole 7), (29, .hole 8), (30, .hole 9)]
theorem tree12430 : Closed state12430 := by
  apply closeTree state12430 [state12112, state12169, state12207, state12230, state12268, state12301, state12326, state12356, state12397, state12429] cert12430
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree12112
    · exact tree12169
    · exact tree12207
    · exact tree12230
    · exact tree12268
    · exact tree12301
    · exact tree12326
    · exact tree12356
    · exact tree12397
    · exact tree12429
  · decide
def state12502 := stateFrom [31, 21, 18, 1, 0] 4304610306 3223621644
def cert12502 : SearchTree := .node []
theorem tree12502 : Closed state12502 := by
  apply closeTree state12502 [] cert12502
  · simp
  · decide
def state12503 := stateFrom [21, 18, 1, 0] 4296220674 1076137992
def cert12503 : SearchTree := .node [(4, .node [(5, .node [(16, .node [(30, .node [])])])]), (5, .node []), (8, .node []), (19, .node []), (22, .node []), (31, .hole 0)]
theorem tree12503 : Closed state12503 := by
  apply closeTree state12503 [state12502] cert12503
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree12502
  · decide
def state12546 := stateFrom [22, 18, 1, 0] 4297265154 541362192
def cert12546 : SearchTree := .node [(5, .node []), (6, .node []), (10, .node []), (19, .node []), (20, .node []), (23, .node []), (30, .node [])]
theorem tree12546 : Closed state12546 := by
  apply closeTree state12546 [] cert12546
  · simp
  · decide
def state12589 := stateFrom [7, 23, 18, 1, 0] 4299360258 478446816
def cert12589 : SearchTree := .node []
theorem tree12589 : Closed state12589 := by
  apply closeTree state12589 [] cert12589
  · simp
  · decide
def state12598 := stateFrom [19, 23, 18, 1, 0] 4836231186 277660704
def cert12598 : SearchTree := .node []
theorem tree12598 : Closed state12598 := by
  apply closeTree state12598 [] cert12598
  · simp
  · decide
def state12604 := stateFrom [24, 23, 18, 1, 0] 4433578050 293897760
def cert12604 : SearchTree := .node []
theorem tree12604 : Closed state12604 := by
  apply closeTree state12604 [] cert12604
  · simp
  · decide
def state12608 := stateFrom [29, 23, 18, 1, 0] 4433578050 813990960
def cert12608 : SearchTree := .node []
theorem tree12608 : Closed state12608 := by
  apply closeTree state12608 [] cert12608
  · simp
  · decide
def state12611 := stateFrom [23, 18, 1, 0] 4299360258 277120032
def cert12611 : SearchTree := .node [(4, .node []), (6, .node [(7, .node [(16, .node [(15, .node [])]), (21, .node [(10, .node []), (20, .node [])])])]), (7, .hole 0), (19, .hole 1), (24, .hole 2), (29, .hole 3)]
theorem tree12611 : Closed state12611 := by
  apply closeTree state12611 [state12589, state12598, state12604, state12608] cert12611
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree12589
    · exact tree12598
    · exact tree12604
    · exact tree12608
  · decide
def state12651 := stateFrom [28, 24, 18, 1, 0] 4840424466 419725920
def cert12651 : SearchTree := .node []
theorem tree12651 : Closed state12651 := by
  apply closeTree state12651 [] cert12651
  · simp
  · decide
def state12653 := stateFrom [24, 18, 1, 0] 4303553538 151290432
def cert12653 : SearchTree := .node [(7, .node [(8, .node [(22, .node [(21, .node [])])])]), (8, .node []), (13, .node []), (19, .node []), (25, .node []), (28, .hole 0)]
theorem tree12653 : Closed state12653 := by
  apply closeTree state12653 [state12651] cert12653
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree12651
  · decide
def state12710 := stateFrom [16, 11, 10, 27, 18, 1, 0] 4395827586 2579795556
def cert12710 : SearchTree := .node [(15, .node [(24, .node [])]), (23, .node []), (24, .node [])]
theorem tree12710 : Closed state12710 := by
  apply closeTree state12710 [] cert12710
  · simp
  · decide
def state12722 := stateFrom [11, 10, 27, 18, 1, 0] 4395827586 163876416
def cert12722 : SearchTree := .node [(7, .node [(15, .node [(24, .node [])]), (24, .node [])]), (16, .hole 0), (32, .node [(15, .node [(24, .node [])]), (24, .node [])])]
theorem tree12722 : Closed state12722 := by
  apply closeTree state12722 [state12710] cert12722
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree12710
  · decide
def state12728 := stateFrom [10, 27, 18, 1, 0] 4395827586 159680064
def cert12728 : SearchTree := .node [(11, .hole 0)]
theorem tree12728 : Closed state12728 := by
  apply closeTree state12728 [state12722] cert12728
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree12722
  · decide
def state12751 := stateFrom [16, 19, 11, 27, 18, 1, 0] 4395827586 3654078060
def cert12751 : SearchTree := .node [(15, .node [(24, .node [])]), (23, .node []), (24, .node [])]
theorem tree12751 : Closed state12751 := by
  apply closeTree state12751 [] cert12751
  · simp
  · decide
end E34C.Sorted33

namespace E34C.Sorted33
set_option maxRecDepth 10000
def state12763 := stateFrom [19, 11, 27, 18, 1, 0] 4395827586 164417088
def cert12763 : SearchTree := .node [(7, .node [(15, .node [(24, .node [])]), (24, .node [])]), (16, .hole 0), (32, .node [(15, .node [(24, .node [])]), (24, .node [])])]
theorem tree12763 : Closed state12763 := by
  apply closeTree state12763 [state12751] cert12763
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree12751
  · decide
def state12767 := stateFrom [11, 27, 18, 1, 0] 4362272898 163876416
def cert12767 : SearchTree := .node [(19, .hole 0)]
theorem tree12767 : Closed state12767 := by
  apply closeTree state12767 [state12763] cert12767
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree12763
  · decide
def state12789 := stateFrom [27, 18, 1, 0] 4362272898 151290432
def cert12789 : SearchTree := .node [(10, .hole 0), (11, .hole 1), (19, .node []), (20, .node []), (25, .node []), (28, .node [])]
theorem tree12789 : Closed state12789 := by
  apply closeTree state12789 [state12728, state12767] cert12789
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree12728
    · exact tree12767
  · decide
def state12830 := stateFrom [29, 28, 18, 1, 0] 4433578050 813990960
def cert12830 : SearchTree := .node []
theorem tree12830 : Closed state12830 := by
  apply closeTree state12830 [] cert12830
  · simp
  · decide
def state12832 := stateFrom [28, 18, 1, 0] 4429381698 277120032
def cert12832 : SearchTree := .node [(11, .node [(12, .node [(26, .node [(20, .node [])])])]), (12, .node []), (19, .node []), (22, .node []), (24, .node []), (29, .hole 0)]
theorem tree12832 : Closed state12832 := by
  apply closeTree state12832 [state12830] cert12832
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree12830
  · decide
def state12867 := stateFrom [32, 13, 12, 29, 18, 1, 0] 4697817186 3766286364
def cert12867 : SearchTree := .node [(31, .node [])]
theorem tree12867 : Closed state12867 := by
  apply closeTree state12867 [] cert12867
  · simp
  · decide
def state12868 := stateFrom [13, 12, 29, 18, 1, 0] 4697817186 544520208
def cert12868 : SearchTree := .node [(5, .node [(22, .node [])]), (16, .node [(15, .node []), (22, .node [])]), (27, .node [(22, .node [])]), (32, .hole 0)]
theorem tree12868 : Closed state12868 := by
  apply closeTree state12868 [state12867] cert12868
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree12867
  · decide
def state12872 := stateFrom [12, 29, 18, 1, 0] 4697817186 543463440
def cert12872 : SearchTree := .node [(13, .hole 0)]
theorem tree12872 : Closed state12872 := by
  apply closeTree state12872 [state12868] cert12872
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree12868
  · decide
def state12917 := stateFrom [32, 24, 23, 29, 18, 1, 0] 4697817186 3821850396
def cert12917 : SearchTree := .node [(31, .node [])]
theorem tree12917 : Closed state12917 := by
  apply closeTree state12917 [] cert12917
  · simp
  · decide
def state12918 := stateFrom [24, 23, 29, 18, 1, 0] 4697817186 566529552
def cert12918 : SearchTree := .node [(5, .node [(11, .node [])]), (16, .node [(11, .node [])]), (27, .node [(11, .node []), (26, .node [])]), (32, .hole 0)]
theorem tree12918 : Closed state12918 := by
  apply closeTree state12918 [state12917] cert12918
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree12917
  · decide
def state12920 := stateFrom [23, 29, 18, 1, 0] 4697817186 549751824
def cert12920 : SearchTree := .node [(24, .hole 0)]
theorem tree12920 : Closed state12920 := by
  apply closeTree state12920 [state12918] cert12920
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree12918
  · decide
def state12925 := stateFrom [29, 18, 1, 0] 4563599394 541362192
def cert12925 : SearchTree := .node [(12, .hole 0), (13, .node []), (19, .node []), (23, .hole 1), (24, .node []), (30, .node [])]
theorem tree12925 : Closed state12925 := by
  apply closeTree state12925 [state12872, state12920] cert12925
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree12872
    · exact tree12920
  · decide
def state12967 := stateFrom [30, 18, 1, 0] 4832034834 1076137992
def cert12967 : SearchTree := .node [(13, .node []), (14, .node [(22, .node [(25, .node [(24, .node [])])])]), (19, .node []), (22, .node []), (31, .node [])]
theorem tree12967 : Closed state12967 := by
  apply closeTree state12967 [] cert12967
  · simp
  · decide
def state13004 := stateFrom [14, 31, 18, 1, 0] 5905776666 2149376004
def cert13004 : SearchTree := .node [(15, .node [(3, .node [(6, .node []), (20, .node [])]), (29, .node [(25, .node []), (26, .node [])])])]
theorem tree13004 : Closed state13004 := by
  apply closeTree state13004 [] cert13004
  · simp
  · decide
def state13028 := stateFrom [31, 18, 1, 0] 5368905738 2148835332
def cert13028 : SearchTree := .node [(8, .node []), (14, .hole 0), (15, .node []), (19, .node []), (21, .node [])]
theorem tree13028 : Closed state13028 := by
  apply closeTree state13028 [state13004] cert13028
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree13004
  · decide
def state13029 := stateFrom [18, 1, 0] 4295163906 294912
def cert13029 : SearchTree := .node [(20, .node [(4, .node []), (6, .node []), (21, .node [])]), (21, .hole 0), (22, .hole 1), (23, .hole 2), (24, .hole 3), (25, .node [(8, .node []), (19, .node []), (27, .node [])]), (27, .hole 4), (28, .hole 5), (29, .hole 6), (30, .hole 7), (31, .hole 8)]
theorem tree13029 : Closed state13029 := by
  apply closeTree state13029 [state12503, state12546, state12611, state12653, state12789, state12832, state12925, state12967, state13028] cert13029
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree12503
    · exact tree12546
    · exact tree12611
    · exact tree12653
    · exact tree12789
    · exact tree12832
    · exact tree12925
    · exact tree12967
    · exact tree13028
  · decide
def state13058 := stateFrom [3, 21, 19, 1, 0] 4296515586 3223867404
def cert13058 : SearchTree := .node [(4, .node [(13, .node [(29, .node []), (30, .node []), (31, .node [])]), (15, .node [(30, .node []), (31, .node [])])])]
theorem tree13058 : Closed state13058 := by
  apply closeTree state13058 [] cert13058
  · simp
  · decide
def state13079 := stateFrom [21, 19, 1, 0] 4296318978 2150125572
def cert13079 : SearchTree := .node [(3, .hole 0), (4, .node []), (6, .node []), (22, .node [])]
theorem tree13079 : Closed state13079 := by
  apply closeTree state13079 [state13058] cert13079
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree13058
  · decide
def state13117 := stateFrom [20, 22, 19, 1, 0] 6444847110 1079535624
def cert13117 : SearchTree := .node []
theorem tree13117 : Closed state13117 := by
  apply closeTree state13117 [] cert13117
  · simp
  · decide
def state13122 := stateFrom [31, 22, 19, 1, 0] 4314141186 3225962508
def cert13122 : SearchTree := .node []
theorem tree13122 : Closed state13122 := by
  apply closeTree state13122 [] cert13122
  · simp
  · decide
def state13123 := stateFrom [22, 19, 1, 0] 4297363458 1078478856
def cert13123 : SearchTree := .node [(4, .node [(20, .node [])]), (7, .node [(31, .node [(9, .node [(27, .node [])]), (24, .node [(3, .node [])])])]), (20, .hole 0), (31, .hole 1)]
theorem tree13123 : Closed state13123 := by
  apply closeTree state13123 [state13117, state13122] cert13123
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree13117
    · exact tree13122
  · decide
def state13181 := stateFrom [24, 19, 1, 0] 4303651842 285753888
def cert13181 : SearchTree := .node [(6, .node []), (9, .node []), (20, .node [])]
theorem tree13181 : Closed state13181 := by
  apply closeTree state13181 [] cert13181
  · simp
  · decide
def state13206 := stateFrom [25, 19, 1, 0] 4312039938 168313152
def cert13206 : SearchTree := .node [(4, .node []), (7, .node []), (20, .node []), (22, .node []), (28, .node [])]
theorem tree13206 : Closed state13206 := by
  apply closeTree state13206 [] cert13206
  · simp
  · decide
def state13253 := stateFrom [11, 26, 19, 1, 0] 4328816898 80235648
def cert13253 : SearchTree := .node [(27, .node [(24, .node [(7, .node [])]), (32, .node [(24, .node [])])])]
theorem tree13253 : Closed state13253 := by
  apply closeTree state13253 [] cert13253
  · simp
  · decide
end E34C.Sorted33
