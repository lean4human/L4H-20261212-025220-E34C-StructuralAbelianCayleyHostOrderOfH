import Sorted16x2Compact4Bundle

namespace E34C.Sorted16x2
set_option maxRecDepth 10000
def state3997 := stateFrom [18, 3, 2, 0] 1073807366 2147893256
def cert3997 : SearchTree := .node [(5, .node []), (6, .node []), (7, .node []), (14, .node []), (15, .node []), (19, .node []), (20, .node []), (22, .node []), (23, .hole 0), (31, .hole 1)]
theorem tree3997 : Closed state3997 := by
  apply closeTree state3997 [state3991, state3996] cert3997
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree3991
    · exact tree3996
  · decide
def state4085 := stateFrom [21, 19, 3, 2, 0] 1074151430 2150211592
def cert4085 : SearchTree := .node []
theorem tree4085 : Closed state4085 := by
  apply closeTree state4085 [] cert4085
  · simp
  · decide
def state4089 := stateFrom [22, 19, 3, 2, 0] 1612849190 2153354248
def cert4089 : SearchTree := .node []
theorem tree4089 : Closed state4089 := by
  apply closeTree state4089 [] cert4089
  · simp
  · decide
def state4095 := stateFrom [23, 19, 3, 2, 0] 1343361046 2158602248
def cert4095 : SearchTree := .node []
theorem tree4095 : Closed state4095 := by
  apply closeTree state4095 [] cert4095
  · simp
  · decide
def state4099 := stateFrom [26, 19, 3, 2, 0] 1107427846 2231992648
def cert4099 : SearchTree := .node []
theorem tree4099 : Closed state4099 := by
  apply closeTree state4099 [] cert4099
  · simp
  · decide
def state4102 := stateFrom [27, 19, 3, 2, 0] 1090650374 2315879048
def cert4102 : SearchTree := .node []
theorem tree4102 : Closed state4102 := by
  apply closeTree state4102 [] cert4102
  · simp
  · decide
def state4103 := stateFrom [28, 19, 3, 2, 0] 1216481414 2483650648
def cert4103 : SearchTree := .node []
theorem tree4103 : Closed state4103 := by
  apply closeTree state4103 [] cert4103
  · simp
  · decide
def state4105 := stateFrom [31, 19, 3, 2, 0] 1343361046 2684977192
def cert4105 : SearchTree := .node []
theorem tree4105 : Closed state4105 := by
  apply closeTree state4105 [] cert4105
  · simp
  · decide
def state4106 := stateFrom [19, 3, 2, 0] 1073872902 2148106248
def cert4106 : SearchTree := .node [(5, .node []), (6, .node []), (7, .node []), (10, .node []), (11, .node []), (14, .node []), (15, .node []), (18, .node []), (21, .hole 0), (22, .hole 1), (23, .hole 2), (26, .hole 3), (27, .hole 4), (28, .hole 5), (31, .hole 6)]
theorem tree4106 : Closed state4106 := by
  apply closeTree state4106 [state4085, state4089, state4095, state4099, state4102, state4103, state4105] cert4106
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree4085
    · exact tree4089
    · exact tree4095
    · exact tree4099
    · exact tree4102
    · exact tree4103
    · exact tree4105
  · decide
def state4129 := stateFrom [14, 21, 5, 20, 3, 2, 0] 1074216966 2897787112
def cert4129 : SearchTree := .node [(12, .node [(15, .node []), (31, .node [])]), (15, .node [(28, .node [])]), (28, .node [(31, .node [])]), (31, .node [])]
theorem tree4129 : Closed state4129 := by
  apply closeTree state4129 [] cert4129
  · simp
  · decide
def state4151 := stateFrom [30, 21, 5, 20, 3, 2, 0] 1074216966 3103308984
def cert4151 : SearchTree := .node [(12, .node [(15, .node []), (31, .node [])]), (15, .node [(28, .node [])]), (28, .node [(31, .node [])]), (31, .node [])]
theorem tree4151 : Closed state4151 := by
  apply closeTree state4151 [] cert4151
  · simp
  · decide
def state4152 := stateFrom [21, 5, 20, 3, 2, 0] 1074216966 2688069672
def cert4152 : SearchTree := .node [(14, .hole 0), (30, .hole 1)]
theorem tree4152 : Closed state4152 := by
  apply closeTree state4152 [state4129, state4151] cert4152
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree4129
    · exact tree4151
  · decide
def state4157 := stateFrom [5, 20, 3, 2, 0] 1074151430 2685964328
def cert4157 : SearchTree := .node [(21, .hole 0)]
theorem tree4157 : Closed state4157 := by
  apply closeTree state4157 [state4152] cert4157
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4152
  · decide
def state4186 := stateFrom [20, 3, 2, 0] 1074020358 2149093384
def cert4186 : SearchTree := .node [(5, .hole 0), (6, .node []), (17, .node []), (21, .node []), (22, .node [])]
theorem tree4186 : Closed state4186 := by
  apply closeTree state4186 [state4157] cert4186
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4157
  · decide
def state4211 := stateFrom [15, 20, 5, 21, 3, 2, 0] 1074495494 2893313256
def cert4211 : SearchTree := .node [(13, .node [(14, .node []), (31, .node [])]), (14, .node [(28, .node [])]), (28, .node [(31, .node [])]), (31, .node [])]
theorem tree4211 : Closed state4211 := by
  apply closeTree state4211 [] cert4211
  · simp
  · decide
def state4233 := stateFrom [30, 20, 5, 21, 3, 2, 0] 1074495494 3103030456
def cert4233 : SearchTree := .node [(13, .node [(14, .node []), (31, .node [])]), (14, .node [(28, .node [])]), (28, .node [(31, .node [])]), (31, .node [])]
theorem tree4233 : Closed state4233 := by
  apply closeTree state4233 [] cert4233
  · simp
  · decide
def state4234 := stateFrom [20, 5, 21, 3, 2, 0] 1074495494 2687791144
def cert4234 : SearchTree := .node [(15, .hole 0), (30, .hole 1)]
theorem tree4234 : Closed state4234 := by
  apply closeTree state4234 [state4211, state4233] cert4234
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree4211
    · exact tree4233
  · decide
def state4241 := stateFrom [5, 21, 3, 2, 0] 1074364422 2686738472
def cert4241 : SearchTree := .node [(20, .hole 0)]
theorem tree4241 : Closed state4241 := by
  apply closeTree state4241 [state4234] cert4241
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4234
  · decide
def state4280 := stateFrom [21, 3, 2, 0] 1074298886 2149867528
def cert4280 : SearchTree := .node [(5, .hole 0), (6, .node []), (16, .node []), (20, .node []), (23, .node [])]
theorem tree4280 : Closed state4280 := by
  apply closeTree state4280 [state4241] cert4280
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4241
  · decide
def state4328 := stateFrom [22, 3, 2, 0] 1074794502 2153784328
def cert4328 : SearchTree := .node [(5, .node []), (10, .node []), (15, .node [(24, .node [])]), (18, .node []), (23, .node []), (24, .node [])]
theorem tree4328 : Closed state4328 := by
  apply closeTree state4328 [] cert4328
  · simp
  · decide
def state4381 := stateFrom [23, 3, 2, 0] 1075847174 2156926984
def cert4381 : SearchTree := .node [(5, .node []), (10, .node []), (14, .node []), (19, .node []), (22, .node []), (25, .node []), (28, .node [])]
theorem tree4381 : Closed state4381 := by
  apply closeTree state4381 [] cert4381
  · simp
  · decide
def state4419 := stateFrom [24, 3, 2, 0] 1077937158 2172651784
def cert4419 : SearchTree := .node [(5, .node [(25, .node [(10, .node [(11, .node [])])])]), (14, .node []), (25, .node []), (26, .node [])]
theorem tree4419 : Closed state4419 := by
  apply closeTree state4419 [] cert4419
  · simp
  · decide
def state4471 := stateFrom [14, 12, 25, 3, 2, 0] 1084237830 2186565128
def cert4471 : SearchTree := .node [(11, .node [(9, .node []), (20, .node [])]), (21, .node [(8, .node []), (19, .node []), (20, .node [])]), (30, .node [])]
theorem tree4471 : Closed state4471 := by
  apply closeTree state4471 [] cert4471
  · simp
  · decide
def state4480 := stateFrom [12, 25, 3, 2, 0] 1084237830 2186286600
def cert4480 : SearchTree := .node [(14, .hole 0)]
theorem tree4480 : Closed state4480 := by
  apply closeTree state4480 [state4471] cert4480
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4471
  · decide
def state4501 := stateFrom [25, 3, 2, 0] 1082132486 2185233928
def cert4501 : SearchTree := .node [(5, .node [(24, .node [(11, .node [(10, .node [])])])]), (12, .hole 0), (14, .node []), (24, .node []), (27, .node [])]
theorem tree4501 : Closed state4501 := by
  apply closeTree state4501 [state4480] cert4501
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4480
  · decide
def state4548 := stateFrom [18, 26, 3, 2, 0] 1090650374 2248491592
def cert4548 : SearchTree := .node []
theorem tree4548 : Closed state4548 := by
  apply closeTree state4548 [] cert4548
  · simp
  · decide
def state4552 := stateFrom [27, 26, 3, 2, 0] 1090519302 2382365384
def cert4552 : SearchTree := .node []
theorem tree4552 : Closed state4552 := by
  apply closeTree state4552 [] cert4552
  · simp
  · decide
def state4553 := stateFrom [28, 26, 3, 2, 0] 1224737158 2516583000
def cert4553 : SearchTree := .node []
theorem tree4553 : Closed state4553 := by
  apply closeTree state4553 [] cert4553
  · simp
  · decide
end E34C.Sorted16x2

namespace E34C.Sorted16x2
set_option maxRecDepth 10000
def state4554 := stateFrom [26, 3, 2, 0] 1090519302 2248147528
def cert4554 : SearchTree := .node [(5, .node []), (11, .node [(27, .node [(8, .node [(6, .node [])]), (16, .node []), (17, .node [(15, .node [])])])]), (18, .hole 0), (27, .hole 1), (28, .hole 2)]
theorem tree4554 : Closed state4554 := by
  apply closeTree state4554 [state4548, state4552, state4553] cert4554
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree4548
    · exact tree4552
    · exact tree4553
  · decide
def state4600 := stateFrom [10, 27, 3, 2, 0] 1107427846 2302674312
def cert4600 : SearchTree := .node [(26, .node [(9, .node [(7, .node [])]), (16, .node [(14, .node [])]), (17, .node [(15, .node [])])])]
theorem tree4600 : Closed state4600 := by
  apply closeTree state4600 [] cert4600
  · simp
  · decide
def state4619 := stateFrom [27, 3, 2, 0] 1107296774 2298478984
def cert4619 : SearchTree := .node [(5, .node []), (10, .hole 0), (18, .node []), (26, .node []), (29, .node []), (31, .node [])]
theorem tree4619 : Closed state4619 := by
  apply closeTree state4619 [state4600] cert4619
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4600
  · decide
def state4656 := stateFrom [28, 3, 2, 0] 1140850758 2550136984
def cert4656 : SearchTree := .node [(5, .node []), (9, .node []), (18, .node []), (22, .node []), (29, .node [])]
theorem tree4656 : Closed state4656 := by
  apply closeTree state4656 [] cert4656
  · simp
  · decide
def state4697 := stateFrom [29, 3, 2, 0] 1207959686 2751463528
def cert4697 : SearchTree := .node [(5, .node []), (8, .node []), (28, .node []), (31, .node [])]
theorem tree4697 : Closed state4697 := by
  apply closeTree state4697 [] cert4697
  · simp
  · decide
def state4747 := stateFrom [31, 3, 2, 0] 1610612774 2415919128
def cert4747 : SearchTree := .node [(6, .node []), (16, .node []), (17, .node []), (18, .node []), (19, .node []), (26, .node [])]
theorem tree4747 : Closed state4747 := by
  apply closeTree state4747 [] cert4747
  · simp
  · decide
def state4748 := stateFrom [3, 2, 0] 1073741830 2147483656
def cert4748 : SearchTree := .node [(4, .hole 0), (6, .hole 1), (7, .node [(6, .node []), (9, .node []), (10, .node []), (20, .node []), (21, .node [])]), (8, .hole 2), (9, .hole 3), (10, .hole 4), (11, .hole 5), (12, .hole 6), (13, .hole 7), (14, .hole 8), (15, .hole 9), (16, .hole 10), (17, .hole 11), (18, .hole 12), (19, .hole 13), (20, .hole 14), (21, .hole 15), (22, .hole 16), (23, .hole 17), (24, .hole 18), (25, .hole 19), (26, .hole 20), (27, .hole 21), (28, .hole 22), (29, .hole 23), (31, .hole 24)]
theorem tree4748 : Closed state4748 := by
  apply closeTree state4748 [state3262, state3332, state3418, state3470, state3532, state3624, state3673, state3721, state3770, state3850, state3886, state3929, state3997, state4106, state4186, state4280, state4328, state4381, state4419, state4501, state4554, state4619, state4656, state4697, state4747] cert4748
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3262
    · exact tree3332
    · exact tree3418
    · exact tree3470
    · exact tree3532
    · exact tree3624
    · exact tree3673
    · exact tree3721
    · exact tree3770
    · exact tree3850
    · exact tree3886
    · exact tree3929
    · exact tree3997
    · exact tree4106
    · exact tree4186
    · exact tree4280
    · exact tree4328
    · exact tree4381
    · exact tree4419
    · exact tree4501
    · exact tree4554
    · exact tree4619
    · exact tree4656
    · exact tree4697
    · exact tree4747
  · decide
def state4832 := stateFrom [21, 7, 5, 4, 2, 0] 3221700620 942186674
def cert4832 : SearchTree := .node [(14, .node []), (17, .node [(15, .node [])]), (30, .node [(15, .node [])]), (31, .node [(15, .node [])])]
theorem tree4832 : Closed state4832 := by
  apply closeTree state4832 [] cert4832
  · simp
  · decide
def state4840 := stateFrom [22, 7, 5, 4, 2, 0] 3222192140 944772274
def cert4840 : SearchTree := .node []
theorem tree4840 : Closed state4840 := by
  apply closeTree state4840 [] cert4840
  · simp
  · decide
def state4848 := stateFrom [23, 7, 5, 4, 2, 0] 3222126604 950020274
def cert4848 : SearchTree := .node []
theorem tree4848 : Closed state4848 := by
  apply closeTree state4848 [] cert4848
  · simp
  · decide
def state4855 := stateFrom [7, 5, 4, 2, 0] 3221225484 939524274
def cert4855 : SearchTree := .node [(20, .node [(15, .node []), (16, .node [(14, .node [])]), (30, .node [(14, .node [])]), (31, .node [(14, .node [])])]), (21, .hole 0), (22, .hole 1), (23, .hole 2)]
theorem tree4855 : Closed state4855 := by
  apply closeTree state4855 [state4832, state4840, state4848] cert4855
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree4832
    · exact tree4840
    · exact tree4848
  · decide
def state4891 := stateFrom [21, 5, 4, 2, 0] 3221422092 807968818
def cert4891 : SearchTree := .node []
theorem tree4891 : Closed state4891 := by
  apply closeTree state4891 [] cert4891
  · simp
  · decide
def state4892 := stateFrom [22, 5, 4, 2, 0] 3222061068 810554418
def cert4892 : SearchTree := .node []
theorem tree4892 : Closed state4892 := by
  apply closeTree state4892 [] cert4892
  · simp
  · decide
def state4895 := stateFrom [23, 5, 4, 2, 0] 3222061068 815802418
def cert4895 : SearchTree := .node []
theorem tree4895 : Closed state4895 := by
  apply closeTree state4895 [] cert4895
  · simp
  · decide
def state4896 := stateFrom [24, 5, 4, 2, 0] 3224383500 826279218
def cert4896 : SearchTree := .node []
theorem tree4896 : Closed state4896 := by
  apply closeTree state4896 [] cert4896
  · simp
  · decide
def state4897 := stateFrom [25, 5, 4, 2, 0] 3224383500 847252018
def cert4897 : SearchTree := .node []
theorem tree4897 : Closed state4897 := by
  apply closeTree state4897 [] cert4897
  · simp
  · decide
def state4900 := stateFrom [28, 5, 4, 2, 0] 3271557900 872415346
def cert4900 : SearchTree := .node []
theorem tree4900 : Closed state4900 := by
  apply closeTree state4900 [] cert4900
  · simp
  · decide
def state4901 := stateFrom [29, 5, 4, 2, 0] 3271557900 939524274
def cert4901 : SearchTree := .node []
theorem tree4901 : Closed state4901 := by
  apply closeTree state4901 [] cert4901
  · simp
  · decide
def state4902 := stateFrom [5, 4, 2, 0] 3221225484 805306418
def cert4902 : SearchTree := .node [(6, .node [(22, .node []), (23, .node [])]), (7, .hole 0), (10, .node []), (11, .node []), (14, .node []), (15, .node []), (20, .node []), (21, .hole 1), (22, .hole 2), (23, .hole 3), (24, .hole 4), (25, .hole 5), (28, .hole 6), (29, .hole 7)]
theorem tree4902 : Closed state4902 := by
  apply closeTree state4902 [state4855, state4891, state4892, state4895, state4896, state4897, state4900, state4901] cert4902
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree4855
    · exact tree4891
    · exact tree4892
    · exact tree4895
    · exact tree4896
    · exact tree4897
    · exact tree4900
    · exact tree4901
  · decide
def state4970 := stateFrom [22, 7, 4, 2, 0] 1611022372 2555384984
def cert4970 : SearchTree := .node []
theorem tree4970 : Closed state4970 := by
  apply closeTree state4970 [] cert4970
  · simp
  · decide
def state4971 := stateFrom [23, 7, 4, 2, 0] 1611235364 2560632984
def cert4971 : SearchTree := .node []
theorem tree4971 : Closed state4971 := by
  apply closeTree state4971 [] cert4971
  · simp
  · decide
def state4977 := stateFrom [7, 4, 2, 0] 1610612772 2550136984
def cert4977 : SearchTree := .node [(1, .node [(9, .node [])]), (6, .node []), (9, .node []), (10, .node []), (13, .node []), (20, .node []), (21, .node []), (22, .hole 0), (23, .hole 1)]
theorem tree4977 : Closed state4977 := by
  apply closeTree state4977 [state4970, state4971] cert4977
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree4970
    · exact tree4971
  · decide
def state5032 := stateFrom [11, 8, 4, 2, 0] 3422552268 327158544
def cert5032 : SearchTree := .node []
theorem tree5032 : Closed state5032 := by
  apply closeTree state5032 [] cert5032
  · simp
  · decide
def state5035 := stateFrom [14, 8, 4, 2, 0] 1145046084 286544144
def cert5035 : SearchTree := .node []
theorem tree5035 : Closed state5035 := by
  apply closeTree state5035 [] cert5035
  · simp
  · decide
def state5037 := stateFrom [22, 8, 4, 2, 0] 1141129284 290460944
def cert5037 : SearchTree := .node []
theorem tree5037 : Closed state5037 := by
  apply closeTree state5037 [] cert5037
  · simp
  · decide
def state5038 := stateFrom [24, 8, 4, 2, 0] 1141968964 289408272
def cert5038 : SearchTree := .node []
theorem tree5038 : Closed state5038 := by
  apply closeTree state5038 [] cert5038
  · simp
  · decide
def state5039 := stateFrom [8, 4, 2, 0] 1140850756 285212944
def cert5039 : SearchTree := .node [(1, .node []), (7, .node []), (9, .node [(10, .node [(29, .node [])])]), (10, .node [(11, .node []), (24, .node [])]), (11, .hole 0), (14, .hole 1), (22, .hole 2), (24, .hole 3)]
theorem tree5039 : Closed state5039 := by
  apply closeTree state5039 [state5032, state5035, state5037, state5038] cert5039
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree5032
    · exact tree5035
    · exact tree5037
    · exact tree5038
  · decide
def state5105 := stateFrom [27, 31, 14, 9, 4, 2, 0] 1212286084 2998172216
def cert5105 : SearchTree := .node [(5, .node []), (20, .node [])]
theorem tree5105 : Closed state5105 := by
  apply closeTree state5105 [] cert5105
  · simp
  · decide
def state5107 := stateFrom [31, 14, 9, 4, 2, 0] 1212286084 2987676216
def cert5107 : SearchTree := .node [(10, .node [(5, .node []), (20, .node [])]), (17, .node []), (22, .node [(20, .node [])]), (27, .hole 0)]
theorem tree5107 : Closed state5107 := by
  apply closeTree state5107 [state5105] cert5107
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5105
  · decide
def state5108 := stateFrom [14, 9, 4, 2, 0] 1212155012 840192560
def cert5108 : SearchTree := .node [(31, .hole 0)]
theorem tree5108 : Closed state5108 := by
  apply closeTree state5108 [state5107] cert5108
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5107
  · decide
def state5123 := stateFrom [21, 9, 4, 2, 0] 1209143428 841523760
def cert5123 : SearchTree := .node [(31, .node [(17, .node [])])]
theorem tree5123 : Closed state5123 := by
  apply closeTree state5123 [] cert5123
  · simp
  · decide
def state5133 := stateFrom [31, 9, 4, 2, 0] 1212155012 2986345016
def cert5133 : SearchTree := .node []
theorem tree5133 : Closed state5133 := by
  apply closeTree state5133 [] cert5133
  · simp
  · decide
end E34C.Sorted16x2
