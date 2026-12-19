import Sorted34Compact60Bundle

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state37396 := stateFrom [23, 31, 22, 20, 13, 2, 0] 4337240580 11499763114
def cert37396 : SearchTree := .node [(5, .node []), (7, .node [(14, .node [])]), (14, .node []), (21, .node [])]
theorem tree37396 : Closed state37396 := by
  apply closeTree state37396 [] cert37396
  · simp
  · decide
def state37407 := stateFrom [32, 31, 22, 20, 13, 2, 0] 4337240580 12506952890
def cert37407 : SearchTree := .node [(7, .node [(14, .node [(5, .node [])])]), (14, .node []), (30, .node [])]
theorem tree37407 : Closed state37407 := by
  apply closeTree state37407 [] cert37407
  · simp
  · decide
def state37408 := stateFrom [31, 22, 20, 13, 2, 0] 4337240580 2825941160
def cert37408 : SearchTree := .node [(16, .node [(5, .node []), (7, .node [(14, .node [])]), (14, .node [])]), (23, .hole 0), (32, .hole 1)]
theorem tree37408 : Closed state37408 := by
  apply closeTree state37408 [state37396, state37407] cert37408
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree37396
    · exact tree37407
  · decide
def state37409 := stateFrom [22, 20, 13, 2, 0] 4337240580 141586560
def cert37409 : SearchTree := .node [(24, .node []), (31, .hole 0)]
theorem tree37409 : Closed state37409 := by
  apply closeTree state37409 [state37408] cert37409
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree37408
  · decide
def state37443 := stateFrom [23, 31, 29, 20, 13, 2, 0] 4337240580 3174065640
def cert37443 : SearchTree := .node [(5, .node []), (7, .node [(14, .node [])]), (14, .node []), (21, .node [])]
theorem tree37443 : Closed state37443 := by
  apply closeTree state37443 [] cert37443
  · simp
  · decide
def state37455 := stateFrom [32, 31, 29, 20, 13, 2, 0] 4337240580 12490174650
def cert37455 : SearchTree := .node [(7, .node [(14, .node [(5, .node [])])]), (14, .node []), (30, .node [])]
theorem tree37455 : Closed state37455 := by
  apply closeTree state37455 [] cert37455
  · simp
  · decide
def state37456 := stateFrom [31, 29, 20, 13, 2, 0] 4337240580 2821742760
def cert37456 : SearchTree := .node [(16, .node [(5, .node []), (7, .node [(14, .node [])]), (14, .node [])]), (23, .hole 0), (32, .hole 1)]
theorem tree37456 : Closed state37456 := by
  apply closeTree state37456 [state37443, state37455] cert37456
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree37443
    · exact tree37455
  · decide
def state37457 := stateFrom [29, 20, 13, 2, 0] 4337240580 674259104
def cert37457 : SearchTree := .node [(31, .hole 0)]
theorem tree37457 : Closed state37457 := by
  apply closeTree state37457 [state37456] cert37457
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree37456
  · decide
def state37460 := stateFrom [20, 13, 2, 0] 4303685636 137388160
def cert37460 : SearchTree := .node [(9, .node []), (15, .node []), (22, .hole 0), (24, .node []), (29, .hole 1), (31, .node [])]
theorem tree37460 : Closed state37460 := by
  apply closeTree state37460 [state37409, state37457] cert37460
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree37409
    · exact tree37457
  · decide
def state37497 := stateFrom [21, 13, 2, 0] 4303915012 69214464
def cert37497 : SearchTree := .node [(6, .node []), (10, .node []), (28, .node []), (30, .node [])]
theorem tree37497 : Closed state37497 := by
  apply closeTree state37497 [] cert37497
  · simp
  · decide
def state37524 := stateFrom [22, 13, 2, 0] 4304422916 39858688
def cert37524 : SearchTree := .node [(6, .node []), (15, .node []), (24, .node []), (27, .node []), (30, .node []), (33, .node [])]
theorem tree37524 : Closed state37524 := by
  apply closeTree state37524 [] cert37524
  · simp
  · decide
def state37589 := stateFrom [32, 15, 14, 25, 13, 2, 0] 12910070790 1249899152
def cert37589 : SearchTree := .node [(21, .node []), (22, .node [(31, .node [])]), (31, .node [])]
theorem tree37589 : Closed state37589 := by
  apply closeTree state37589 [] cert37589
  · simp
  · decide
def state37599 := stateFrom [33, 15, 14, 25, 13, 2, 0] 12910070790 2256401160
def cert37599 : SearchTree := .node [(9, .node [(22, .node [])]), (22, .node [])]
theorem tree37599 : Closed state37599 := by
  apply closeTree state37599 [] cert37599
  · simp
  · decide
def state37600 := stateFrom [15, 14, 25, 13, 2, 0] 12910070790 41480704
def cert37600 : SearchTree := .node [(10, .node [(9, .node [(21, .node [])]), (20, .node []), (21, .node [])]), (32, .hole 0), (33, .hole 1)]
theorem tree37600 : Closed state37600 := by
  apply closeTree state37600 [state37589, state37599] cert37600
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree37589
    · exact tree37599
  · decide
def state37609 := stateFrom [14, 25, 13, 2, 0] 12893292550 40923648
def cert37609 : SearchTree := .node [(15, .hole 0)]
theorem tree37609 : Closed state37609 := by
  apply closeTree state37609 [state37600] cert37609
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree37600
  · decide
def state37655 := stateFrom [30, 21, 17, 25, 13, 2, 0] 5444208916 845853280
def cert37655 : SearchTree := .node [(7, .node [(22, .node [])]), (22, .node [])]
theorem tree37655 : Closed state37655 := by
  apply closeTree state37655 [] cert37655
  · simp
  · decide
def state37657 := stateFrom [21, 17, 25, 13, 2, 0] 5444208916 40546816
def cert37657 : SearchTree := .node [(8, .node [(12, .node [(31, .node [])]), (16, .node []), (31, .node [])]), (26, .node [(3, .node []), (22, .node [])]), (30, .hole 0)]
theorem tree37657 : Closed state37657 := by
  apply closeTree state37657 [state37655] cert37657
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree37655
  · decide
def state37662 := stateFrom [17, 25, 13, 2, 0] 5444208916 40546816
def cert37662 : SearchTree := .node [(21, .hole 0)]
theorem tree37662 : Closed state37662 := by
  apply closeTree state37662 [state37657] cert37662
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree37657
  · decide
def state37686 := stateFrom [20, 25, 13, 2, 0] 4974446756 41251328
def cert37686 : SearchTree := .node []
theorem tree37686 : Closed state37686 := by
  apply closeTree state37686 [] cert37686
  · simp
  · decide
def state37691 := stateFrom [21, 25, 13, 2, 0] 5444208916 40415744
def cert37691 : SearchTree := .node []
theorem tree37691 : Closed state37691 := by
  apply closeTree state37691 [] cert37691
  · simp
  · decide
def state37695 := stateFrom [24, 25, 13, 2, 0] 12893292550 56636928
def cert37695 : SearchTree := .node []
theorem tree37695 : Closed state37695 := by
  apply closeTree state37695 [] cert37695
  · simp
  · decide
def state37701 := stateFrom [27, 25, 13, 2, 0] 4304422916 174076544
def cert37701 : SearchTree := .node []
theorem tree37701 : Closed state37701 := by
  apply closeTree state37701 [] cert37701
  · simp
  · decide
def state37705 := stateFrom [29, 25, 13, 2, 0] 5377427476 710947488
def cert37705 : SearchTree := .node []
theorem tree37705 : Closed state37705 := by
  apply closeTree state37705 [] cert37705
  · simp
  · decide
def state37706 := stateFrom [30, 25, 13, 2, 0] 4840359972 1382036048
def cert37706 : SearchTree := .node []
theorem tree37706 : Closed state37706 := by
  apply closeTree state37706 [] cert37706
  · simp
  · decide
def state37708 := stateFrom [31, 25, 13, 2, 0] 4572121156 2724213288
def cert37708 : SearchTree := .node []
theorem tree37708 : Closed state37708 := by
  apply closeTree state37708 [] cert37708
  · simp
  · decide
def state37710 := stateFrom [25, 13, 2, 0] 4303357956 39858688
def cert37710 : SearchTree := .node [(6, .node []), (7, .node []), (8, .node []), (9, .node []), (14, .hole 0), (15, .node []), (17, .hole 1), (18, .node [(20, .node [])]), (19, .node []), (20, .hole 2), (21, .hole 3), (24, .hole 4), (27, .hole 5), (29, .hole 6), (30, .hole 7), (31, .hole 8)]
theorem tree37710 : Closed state37710 := by
  apply closeTree state37710 [state37609, state37662, state37686, state37691, state37695, state37701, state37705, state37706, state37708] cert37710
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree37609
    · exact tree37662
    · exact tree37686
    · exact tree37691
    · exact tree37695
    · exact tree37701
    · exact tree37705
    · exact tree37706
    · exact tree37708
  · decide
def state37761 := stateFrom [15, 3, 26, 13, 2, 0] 4324334596 10807189770
def cert37761 : SearchTree := .node [(10, .node [(21, .node []), (33, .node [])]), (22, .node [(20, .node []), (33, .node [])]), (32, .node [(20, .node [])])]
theorem tree37761 : Closed state37761 := by
  apply closeTree state37761 [] cert37761
  · simp
  · decide
def state37768 := stateFrom [3, 26, 13, 2, 0] 4320136196 10806632714
def cert37768 : SearchTree := .node [(15, .hole 0)]
theorem tree37768 : Closed state37768 := by
  apply closeTree state37768 [state37761] cert37768
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree37761
  · decide
def state37800 := stateFrom [26, 13, 2, 0] 4320136196 69214464
def cert37800 : SearchTree := .node [(1, .node [(3, .node [])]), (3, .hole 0), (15, .node []), (16, .node []), (27, .node []), (28, .node [])]
theorem tree37800 : Closed state37800 := by
  apply closeTree state37800 [state37768] cert37800
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree37768
  · decide
def state37860 := stateFrom [29, 27, 13, 2, 0] 4337240580 674259104
def cert37860 : SearchTree := .node [(31, .node [])]
theorem tree37860 : Closed state37860 := by
  apply closeTree state37860 [] cert37860
  · simp
  · decide
end E34C.Sorted34

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state37863 := stateFrom [27, 13, 2, 0] 4336912900 137388160
def cert37863 : SearchTree := .node [(3, .node [(15, .node [])]), (15, .node []), (16, .node []), (18, .node []), (22, .node []), (24, .node []), (29, .hole 0), (31, .node [])]
theorem tree37863 : Closed state37863 := by
  apply closeTree state37863 [state37860] cert37863
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree37860
  · decide
def state37895 := stateFrom [28, 13, 2, 0] 4370467076 271097920
def cert37895 : SearchTree := .node [(5, .node []), (17, .node []), (24, .node []), (30, .node [])]
theorem tree37895 : Closed state37895 := by
  apply closeTree state37895 [] cert37895
  · simp
  · decide
def state37953 := stateFrom [21, 23, 22, 20, 29, 13, 2, 0] 4471130756 11634865514
def cert37953 : SearchTree := .node []
theorem tree37953 : Closed state37953 := by
  apply closeTree state37953 [] cert37953
  · simp
  · decide
def state37954 := stateFrom [30, 23, 22, 20, 29, 13, 2, 0] 4471130756 12708181370
def cert37954 : SearchTree := .node []
theorem tree37954 : Closed state37954 := by
  apply closeTree state37954 [] cert37954
  · simp
  · decide
def state37955 := stateFrom [23, 22, 20, 29, 13, 2, 0] 4471130756 11567199338
def cert37955 : SearchTree := .node [(12, .node []), (14, .node [(30, .node [(5, .node [])])]), (16, .node [(21, .node []), (30, .node [(5, .node [])])]), (21, .hole 0), (30, .hole 1)]
theorem tree37955 : Closed state37955 := by
  apply closeTree state37955 [state37953, state37954] cert37955
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree37953
    · exact tree37954
  · decide
def state37962 := stateFrom [32, 22, 20, 29, 13, 2, 0] 4471130756 3783128120
def cert37962 : SearchTree := .node [(5, .node []), (21, .node []), (30, .node [])]
theorem tree37962 : Closed state37962 := by
  apply closeTree state37962 [] cert37962
  · simp
  · decide
def state37963 := stateFrom [22, 20, 29, 13, 2, 0] 4471130756 544567328
def cert37963 : SearchTree := .node [(7, .node [(5, .node []), (14, .node [(30, .node [])]), (16, .node [(30, .node [])]), (30, .node [])]), (23, .hole 0), (32, .hole 1)]
theorem tree37963 : Closed state37963 := by
  apply closeTree state37963 [state37955, state37962] cert37963
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree37955
    · exact tree37962
  · decide
def state37965 := stateFrom [20, 29, 13, 2, 0] 4471130756 540368928
def cert37965 : SearchTree := .node [(22, .hole 0)]
theorem tree37965 : Closed state37965 := by
  apply closeTree state37965 [state37963] cert37965
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree37963
  · decide
def state37972 := stateFrom [29, 13, 2, 0] 4437575812 539303968
def cert37972 : SearchTree := .node [(6, .node [(15, .node [])]), (15, .node []), (20, .hole 0), (22, .node [])]
theorem tree37972 : Closed state37972 := by
  apply closeTree state37972 [state37965] cert37972
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree37965
  · decide
def state38035 := stateFrom [19, 30, 13, 2, 0] 4571793476 1076535312
def cert38035 : SearchTree := .node [(21, .node [(6, .node [])]), (24, .node [(6, .node [(12, .node [])]), (23, .node [(12, .node [])])])]
theorem tree38035 : Closed state38035 := by
  apply closeTree state38035 [] cert38035
  · simp
  · decide
def state38049 := stateFrom [30, 13, 2, 0] 4571793476 1075978256
def cert38049 : SearchTree := .node [(1, .node []), (7, .node []), (14, .node []), (18, .node []), (19, .hole 0), (21, .node []), (24, .node []), (31, .node [])]
theorem tree38049 : Closed state38049 := by
  apply closeTree state38049 [state38035] cert38049
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree38035
  · decide
def state38096 := stateFrom [31, 13, 2, 0] 4840228900 2149916680
def cert38096 : SearchTree := .node [(6, .node []), (8, .node []), (20, .node [(22, .node [(32, .node [])])]), (22, .node [(24, .node [])]), (24, .node [])]
theorem tree38096 : Closed state38096 := by
  apply closeTree state38096 [] cert38096
  · simp
  · decide
def state38155 := stateFrom [24, 22, 33, 13, 2, 0] 6484396556 8614081538
def cert38155 : SearchTree := .node [(23, .node [(12, .node []), (14, .node [])]), (32, .node [(7, .node [(29, .node [(18, .node [])])]), (29, .node [])])]
theorem tree38155 : Closed state38155 := by
  apply closeTree state38155 [] cert38155
  · simp
  · decide
def state38157 := stateFrom [22, 33, 13, 2, 0] 6484396556 8597303298
def cert38157 : SearchTree := .node [(24, .hole 0)]
theorem tree38157 : Closed state38157 := by
  apply closeTree state38157 [state38155] cert38157
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree38155
  · decide
def state38163 := stateFrom [33, 13, 2, 0] 6450841612 8593104898
def cert38163 : SearchTree := .node [(1, .node []), (10, .node []), (15, .node []), (16, .node []), (22, .hole 0), (24, .node []), (30, .node [])]
theorem tree38163 : Closed state38163 := by
  apply closeTree state38163 [state38157] cert38163
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree38157
  · decide
def state38164 := stateFrom [13, 2, 0] 4303357956 2105344
def cert38164 : SearchTree := .node [(14, .node [(3, .node []), (16, .node [])]), (16, .hole 0), (17, .node [(6, .node []), (24, .node []), (28, .node [])]), (19, .hole 1), (20, .hole 2), (21, .hole 3), (22, .hole 4), (25, .hole 5), (26, .hole 6), (27, .hole 7), (28, .hole 8), (29, .hole 9), (30, .hole 10), (31, .hole 11), (33, .hole 12)]
theorem tree38164 : Closed state38164 := by
  apply closeTree state38164 [state37241, state37336, state37460, state37497, state37524, state37710, state37800, state37863, state37895, state37972, state38049, state38096, state38163] cert38164
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree37241
    · exact tree37336
    · exact tree37460
    · exact tree37497
    · exact tree37524
    · exact tree37710
    · exact tree37800
    · exact tree37863
    · exact tree37895
    · exact tree37972
    · exact tree38049
    · exact tree38096
    · exact tree38163
  · decide
def state38201 := stateFrom [22, 26, 3, 15, 14, 2, 0] 4309661700 12030887322
def cert38201 : SearchTree := .node [(9, .node [(33, .node [])]), (10, .node []), (20, .node []), (33, .node [])]
theorem tree38201 : Closed state38201 := by
  apply closeTree state38201 [] cert38201
  · simp
  · decide
def state38211 := stateFrom [32, 26, 3, 15, 14, 2, 0] 4309661700 12702434682
def cert38211 : SearchTree := .node [(9, .node []), (30, .node [])]
theorem tree38211 : Closed state38211 := by
  apply closeTree state38211 [] cert38211
  · simp
  · decide
def state38212 := stateFrom [26, 3, 15, 14, 2, 0] 4309661700 10822927626
def cert38212 : SearchTree := .node [(11, .node [(9, .node [(33, .node [])]), (33, .node [])]), (21, .node [(10, .node []), (33, .node [])]), (22, .hole 0), (32, .hole 1)]
theorem tree38212 : Closed state38212 := by
  apply closeTree state38212 [state38201, state38211] cert38212
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree38201
    · exact tree38211
  · decide
def state38227 := stateFrom [3, 15, 14, 2, 0] 4309661700 10739040266
def cert38227 : SearchTree := .node [(26, .hole 0), (27, .node [(11, .node [(33, .node [])]), (22, .node [(33, .node [])])])]
theorem tree38227 : Closed state38227 := by
  apply closeTree state38227 [state38212] cert38227
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree38212
  · decide
def state38241 := stateFrom [15, 14, 2, 0] 4301271044 8591556610
def cert38241 : SearchTree := .node [(3, .hole 0), (26, .node []), (27, .node [])]
theorem tree38241 : Closed state38241 := by
  apply closeTree state38241 [state38227] cert38241
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree38227
  · decide
def state38304 := stateFrom [21, 19, 14, 2, 0] 4433514628 540598304
def cert38304 : SearchTree := .node [(31, .node [(10, .node [(20, .node [])]), (22, .node [(5, .node [])]), (27, .node [(5, .node [])])])]
theorem tree38304 : Closed state38304 := by
  apply closeTree state38304 [] cert38304
  · simp
  · decide
end E34C.Sorted34
