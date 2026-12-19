import Sorted12x2CompactBase

namespace E34C.Sorted12x2
set_option maxRecDepth 10000
def state12 := stateFrom [10, 2, 1, 0] 8423434 4277508
def cert12 : SearchTree := .node [(13, .node [])]
theorem tree12 : Closed state12 := by
  apply closeTree state12 [] cert12
  · simp
  · decide
def state14 := stateFrom [11, 2, 1, 0] 8406026 4360708
def cert14 : SearchTree := .node [(12, .node [])]
theorem tree14 : Closed state14 := by
  apply closeTree state14 [] cert14
  · simp
  · decide
def state18 := stateFrom [12, 2, 1, 0] 8396810 4215812
def cert18 : SearchTree := .node [(15, .node [])]
theorem tree18 : Closed state18 := by
  apply closeTree state18 [] cert18
  · simp
  · decide
def state22 := stateFrom [13, 2, 1, 0] 8392714 4237316
def cert22 : SearchTree := .node [(14, .node [])]
theorem tree22 : Closed state22 := by
  apply closeTree state22 [] cert22
  · simp
  · decide
def state26 := stateFrom [14, 2, 1, 0] 8423434 4215812
def cert26 : SearchTree := .node [(5, .node []), (13, .node []), (17, .node [])]
theorem tree26 : Closed state26 := by
  apply closeTree state26 [] cert26
  · simp
  · decide
def state30 := stateFrom [15, 2, 1, 0] 8406026 4237316
def cert30 : SearchTree := .node [(5, .node []), (12, .node []), (16, .node [])]
theorem tree30 : Closed state30 := by
  apply closeTree state30 [] cert30
  · simp
  · decide
def state34 := stateFrom [16, 2, 1, 0] 8520202 4277508
def cert34 : SearchTree := .node []
theorem tree34 : Closed state34 := by
  apply closeTree state34 [] cert34
  · simp
  · decide
def state38 := stateFrom [17, 2, 1, 0] 8454410 4360708
def cert38 : SearchTree := .node [(18, .node [])]
theorem tree38 : Closed state38 := by
  apply closeTree state38 [] cert38
  · simp
  · decide
def state40 := stateFrom [18, 2, 1, 0] 8913034 4522308
def cert40 : SearchTree := .node []
theorem tree40 : Closed state40 := by
  apply closeTree state40 [] cert40
  · simp
  · decide
def state42 := stateFrom [19, 2, 1, 0] 8650826 4850308
def cert42 : SearchTree := .node []
theorem tree42 : Closed state42 := by
  apply closeTree state42 [] cert42
  · simp
  · decide
def state43 := stateFrom [20, 2, 1, 0] 10485802 5505108
def cert43 : SearchTree := .node []
theorem tree43 : Closed state43 := by
  apply closeTree state43 [] cert43
  · simp
  · decide
def state44 := stateFrom [21, 2, 1, 0] 9437210 6815908
def cert44 : SearchTree := .node []
theorem tree44 : Closed state44 := by
  apply closeTree state44 [] cert44
  · simp
  · decide
def state53 := stateFrom [22, 2, 1, 0] 8388618 5242900
def cert53 : SearchTree := .node [(5, .node []), (12, .node []), (13, .node []), (21, .node [])]
theorem tree53 : Closed state53 := by
  apply closeTree state53 [] cert53
  · simp
  · decide
def state54 := stateFrom [2, 1, 0] 8388618 4194308
def cert54 : SearchTree := .node [(4, .node [(7, .node [])]), (6, .node [(5, .node [])]), (7, .node []), (8, .node []), (9, .node [(10, .node [])]), (10, .hole 0), (11, .hole 1), (12, .hole 2), (13, .hole 3), (14, .hole 4), (15, .hole 5), (16, .hole 6), (17, .hole 7), (18, .hole 8), (19, .hole 9), (20, .hole 10), (21, .hole 11), (22, .hole 12)]
theorem tree54 : Closed state54 := by
  apply closeTree state54 [state12, state14, state18, state22, state26, state30, state34, state38, state40, state42, state43, state44, state53] cert54
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree12
    · exact tree14
    · exact tree18
    · exact tree22
    · exact tree26
    · exact tree30
    · exact tree34
    · exact tree38
    · exact tree40
    · exact tree42
    · exact tree43
    · exact tree44
    · exact tree53
  · decide
def state64 := stateFrom [13, 4, 1, 0] 2101282 1188368
def cert64 : SearchTree := .node [(16, .node [])]
theorem tree64 : Closed state64 := by
  apply closeTree state64 [] cert64
  · simp
  · decide
def state66 := stateFrom [16, 4, 1, 0] 2228770 1118480
def cert66 : SearchTree := .node [(13, .node [])]
theorem tree66 : Closed state66 := by
  apply closeTree state66 [] cert66
  · simp
  · decide
def state68 := stateFrom [17, 4, 1, 0] 2162978 1188368
def cert68 : SearchTree := .node [(12, .node [])]
theorem tree68 : Closed state68 := by
  apply closeTree state68 [] cert68
  · simp
  · decide
def state72 := stateFrom [20, 4, 1, 0] 2097186 1114384
def cert72 : SearchTree := .node [(9, .node []), (13, .node []), (17, .node [])]
theorem tree72 : Closed state72 := by
  apply closeTree state72 [] cert72
  · simp
  · decide
def state73 := stateFrom [4, 1, 0] 2097186 1048592
def cert73 : SearchTree := .node [(6, .node []), (8, .node [(13, .node [])]), (10, .node []), (12, .node [(9, .node []), (17, .node [])]), (13, .hole 0), (16, .hole 1), (17, .hole 2), (20, .hole 3)]
theorem tree73 : Closed state73 := by
  apply closeTree state73 [state64, state66, state68, state72] cert73
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree64
    · exact tree66
    · exact tree68
    · exact tree72
  · decide
def state83 := stateFrom [13, 5, 1, 0] 1052690 2171168
def cert83 : SearchTree := .node [(9, .node []), (17, .node [])]
theorem tree83 : Closed state83 := by
  apply closeTree state83 [] cert83
  · simp
  · decide
def state87 := stateFrom [17, 5, 1, 0] 1114386 2232864
def cert87 : SearchTree := .node [(13, .node [])]
theorem tree87 : Closed state87 := by
  apply closeTree state87 [] cert87
  · simp
  · decide
def state91 := stateFrom [21, 5, 1, 0] 1048594 2162976
def cert91 : SearchTree := .node [(9, .node []), (12, .node []), (17, .node [])]
theorem tree91 : Closed state91 := by
  apply closeTree state91 [] cert91
  · simp
  · decide
def state92 := stateFrom [5, 1, 0] 1048594 2097184
def cert92 : SearchTree := .node [(6, .node []), (8, .node [(12, .node [])]), (10, .node []), (12, .node [(16, .node [])]), (13, .hole 0), (16, .node [(12, .node [])]), (17, .hole 1), (21, .hole 2)]
theorem tree92 : Closed state92 := by
  apply closeTree state92 [state83, state87, state91] cert92
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree83
    · exact tree87
    · exact tree91
  · decide
def state104 := stateFrom [6, 1, 0] 524418 262208
def cert104 : SearchTree := .node [(8, .node []), (9, .node [(14, .node [])]), (12, .node []), (14, .node []), (15, .node []), (18, .node [(13, .node [])])]
theorem tree104 : Closed state104 := by
  apply closeTree state104 [] cert104
  · simp
  · decide
def state118 := stateFrom [20, 8, 1, 0] 2228770 1118480
def cert118 : SearchTree := .node [(13, .node [])]
theorem tree118 : Closed state118 := by
  apply closeTree state118 [] cert118
  · simp
  · decide
def state120 := stateFrom [21, 8, 1, 0] 1180178 2171168
def cert120 : SearchTree := .node [(12, .node [])]
theorem tree120 : Closed state120 := by
  apply closeTree state120 [] cert120
  · simp
  · decide
def state121 := stateFrom [8, 1, 0] 131586 65792
def cert121 : SearchTree := .node [(10, .node []), (12, .node [(21, .node [])]), (13, .node [(20, .node [])]), (16, .node [(12, .node []), (13, .node [])]), (20, .hole 0), (21, .hole 1)]
theorem tree121 : Closed state121 := by
  apply closeTree state121 [state118, state120] cert121
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree118
    · exact tree120
  · decide
def state134 := stateFrom [21, 9, 1, 0] 1114386 2232864
def cert134 : SearchTree := .node [(13, .node [])]
theorem tree134 : Closed state134 := by
  apply closeTree state134 [] cert134
  · simp
  · decide
def state135 := stateFrom [9, 1, 0] 65794 131584
def cert135 : SearchTree := .node [(10, .node [(18, .node [])]), (12, .node [(20, .node [])]), (13, .node [(21, .node [])]), (20, .node [(12, .node [])]), (21, .hole 0)]
theorem tree135 : Closed state135 := by
  apply closeTree state135 [state134] cert135
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree134
  · decide
def state138 := stateFrom [1, 0] 2 0
def cert138 : SearchTree := .node [(2, .hole 0), (4, .hole 1), (5, .hole 2), (6, .hole 3), (8, .hole 4), (9, .hole 5), (12, .node []), (13, .node [])]
theorem tree138 : Closed state138 := by
  apply closeTree state138 [state54, state73, state92, state104, state121, state135] cert138
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree54
    · exact tree73
    · exact tree92
    · exact tree104
    · exact tree121
    · exact tree135
  · decide
def state168 := stateFrom [20, 1, 2, 0] 12845132 3145778
def cert168 : SearchTree := .node []
theorem tree168 : Closed state168 := by
  apply closeTree state168 [] cert168
  · simp
  · decide
def state170 := stateFrom [21, 1, 2, 0] 13107340 3145778
def cert170 : SearchTree := .node []
theorem tree170 : Closed state170 := by
  apply closeTree state170 [] cert170
  · simp
  · decide
def state171 := stateFrom [1, 2, 0] 12582924 2
def cert171 : SearchTree := .node [(4, .node []), (5, .node []), (6, .node []), (7, .node []), (12, .node []), (13, .node []), (14, .node []), (15, .node []), (20, .hole 0), (21, .hole 1)]
theorem tree171 : Closed state171 := by
  apply closeTree state171 [state168, state170] cert171
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree168
    · exact tree170
  · decide
def state188 := stateFrom [9, 3, 2, 0] 4718726 8782408
def cert188 : SearchTree := .node []
theorem tree188 : Closed state188 := by
  apply closeTree state188 [] cert188
  · simp
  · decide
def state190 := stateFrom [10, 3, 2, 0] 4260102 8537608
def cert190 : SearchTree := .node [(11, .node [])]
theorem tree190 : Closed state190 := by
  apply closeTree state190 [] cert190
  · simp
  · decide
def state193 := stateFrom [11, 3, 2, 0] 4325894 8489224
def cert193 : SearchTree := .node [(10, .node []), (18, .node [])]
theorem tree193 : Closed state193 := by
  apply closeTree state193 [] cert193
  · simp
  · decide
def state195 := stateFrom [12, 3, 2, 0] 4211718 8427528
def cert195 : SearchTree := .node []
theorem tree195 : Closed state195 := by
  apply closeTree state195 [] cert195
  · simp
  · decide
def state197 := stateFrom [13, 3, 2, 0] 4229126 8414216
def cert197 : SearchTree := .node []
theorem tree197 : Closed state197 := by
  apply closeTree state197 [] cert197
  · simp
  · decide
end E34C.Sorted12x2

namespace E34C.Sorted12x2
set_option maxRecDepth 10000
def state201 := stateFrom [14, 3, 2, 0] 4198406 8414216
def cert201 : SearchTree := .node [(5, .node []), (15, .node []), (16, .node [])]
theorem tree201 : Closed state201 := by
  apply closeTree state201 [] cert201
  · simp
  · decide
def state209 := stateFrom [15, 3, 2, 0] 4202502 8427528
def cert209 : SearchTree := .node [(5, .node []), (14, .node []), (17, .node [])]
theorem tree209 : Closed state209 := by
  apply closeTree state209 [] cert209
  · simp
  · decide
def state212 := stateFrom [16, 3, 2, 0] 4211718 8489224
def cert212 : SearchTree := .node []
theorem tree212 : Closed state212 := by
  apply closeTree state212 [] cert212
  · simp
  · decide
def state215 := stateFrom [17, 3, 2, 0] 4229126 8537608
def cert215 : SearchTree := .node []
theorem tree215 : Closed state215 := by
  apply closeTree state215 [] cert215
  · simp
  · decide
def state217 := stateFrom [18, 3, 2, 0] 4260102 8782408
def cert217 : SearchTree := .node [(19, .node [])]
theorem tree217 : Closed state217 := by
  apply closeTree state217 [] cert217
  · simp
  · decide
def state220 := stateFrom [19, 3, 2, 0] 4325894 8978824
def cert220 : SearchTree := .node [(10, .node []), (18, .node [])]
theorem tree220 : Closed state220 := by
  apply closeTree state220 [] cert220
  · simp
  · decide
def state224 := stateFrom [20, 3, 2, 0] 4456518 9961624
def cert224 : SearchTree := .node []
theorem tree224 : Closed state224 := by
  apply closeTree state224 [] cert224
  · simp
  · decide
def state228 := stateFrom [21, 3, 2, 0] 4718726 10748008
def cert228 : SearchTree := .node []
theorem tree228 : Closed state228 := by
  apply closeTree state228 [] cert228
  · simp
  · decide
def state229 := stateFrom [23, 3, 2, 0] 6291494 9437208
def cert229 : SearchTree := .node []
theorem tree229 : Closed state229 := by
  apply closeTree state229 [] cert229
  · simp
  · decide
def state230 := stateFrom [3, 2, 0] 4194310 8388616
def cert230 : SearchTree := .node [(4, .node [(5, .node []), (6, .node [])]), (6, .node [(7, .node [])]), (7, .node [(6, .node [])]), (8, .node []), (9, .hole 0), (10, .hole 1), (11, .hole 2), (12, .hole 3), (13, .hole 4), (14, .hole 5), (15, .hole 6), (16, .hole 7), (17, .hole 8), (18, .hole 9), (19, .hole 10), (20, .hole 11), (21, .hole 12), (23, .hole 13)]
theorem tree230 : Closed state230 := by
  apply closeTree state230 [state188, state190, state193, state195, state197, state201, state209, state212, state215, state217, state220, state224, state228, state229] cert230
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree188
    · exact tree190
    · exact tree193
    · exact tree195
    · exact tree197
    · exact tree201
    · exact tree209
    · exact tree212
    · exact tree215
    · exact tree217
    · exact tree220
    · exact tree224
    · exact tree228
    · exact tree229
  · decide
def state247 := stateFrom [9, 4, 2, 0] 4718724 3277360
def cert247 : SearchTree := .node [(11, .node [])]
theorem tree247 : Closed state247 := by
  apply closeTree state247 [] cert247
  · simp
  · decide
def state249 := stateFrom [10, 4, 2, 0] 4260100 1328208
def cert249 : SearchTree := .node [(12, .node [])]
theorem tree249 : Closed state249 := by
  apply closeTree state249 [] cert249
  · simp
  · decide
def state254 := stateFrom [11, 4, 2, 0] 4325892 1607824
def cert254 : SearchTree := .node [(13, .node [])]
theorem tree254 : Closed state254 := by
  apply closeTree state254 [] cert254
  · simp
  · decide
def state256 := stateFrom [12, 4, 2, 0] 4211716 1118480
def cert256 : SearchTree := .node []
theorem tree256 : Closed state256 := by
  apply closeTree state256 [] cert256
  · simp
  · decide
def state260 := stateFrom [14, 4, 2, 0] 4198404 1066000
def cert260 : SearchTree := .node [(6, .node []), (16, .node [])]
theorem tree260 : Closed state260 := by
  apply closeTree state260 [] cert260
  · simp
  · decide
def state265 := stateFrom [16, 4, 2, 0] 4211716 1118480
def cert265 : SearchTree := .node [(6, .node []), (18, .node [])]
theorem tree265 : Closed state265 := by
  apply closeTree state265 [] cert265
  · simp
  · decide
def state268 := stateFrom [18, 4, 2, 0] 4260100 1328208
def cert268 : SearchTree := .node [(6, .node []), (20, .node [])]
theorem tree268 : Closed state268 := by
  apply closeTree state268 [] cert268
  · simp
  · decide
def state270 := stateFrom [20, 4, 2, 0] 4456516 1114384
def cert270 : SearchTree := .node []
theorem tree270 : Closed state270 := by
  apply closeTree state270 [] cert270
  · simp
  · decide
def state271 := stateFrom [4, 2, 0] 4194308 1048592
def cert271 : SearchTree := .node [(5, .node [(6, .node []), (7, .node [])]), (7, .node [(6, .node []), (9, .node [])]), (8, .node [(10, .node [])]), (9, .hole 0), (10, .hole 1), (11, .hole 2), (12, .hole 3), (14, .hole 4), (16, .hole 5), (18, .hole 6), (20, .hole 7)]
theorem tree271 : Closed state271 := by
  apply closeTree state271 [state247, state249, state254, state256, state260, state265, state268, state270] cert271
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree247
    · exact tree249
    · exact tree254
    · exact tree256
    · exact tree260
    · exact tree265
    · exact tree268
    · exact tree270
  · decide
def state307 := stateFrom [18, 6, 2, 0] 5308692 266304
def cert307 : SearchTree := .node [(14, .node [])]
theorem tree307 : Closed state307 := by
  apply closeTree state307 [] cert307
  · simp
  · decide
def state308 := stateFrom [6, 2, 0] 5242900 262208
def cert308 : SearchTree := .node [(7, .node [(3, .node [])]), (12, .node [(8, .node [])]), (14, .node [(10, .node []), (18, .node [])]), (18, .hole 0)]
theorem tree308 : Closed state308 := by
  apply closeTree state308 [state307] cert308
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree307
  · decide
def state334 := stateFrom [23, 7, 2, 0] 6291492 8978824
def cert334 : SearchTree := .node [(10, .node []), (18, .node [])]
theorem tree334 : Closed state334 := by
  apply closeTree state334 [] cert334
  · simp
  · decide
def state335 := stateFrom [7, 2, 0] 6291492 524416
def cert335 : SearchTree := .node [(12, .node []), (14, .node []), (15, .node [(10, .node []), (18, .node [])]), (18, .node []), (19, .node []), (23, .hole 0)]
theorem tree335 : Closed state335 := by
  apply closeTree state335 [state334] cert335
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree334
  · decide
def state344 := stateFrom [8, 2, 0] 4456516 65792
def cert344 : SearchTree := .node [(12, .node []), (16, .node []), (20, .node [(14, .node [])])]
theorem tree344 : Closed state344 := by
  apply closeTree state344 [] cert344
  · simp
  · decide
def state369 := stateFrom [21, 9, 2, 0] 4718724 2232864
def cert369 : SearchTree := .node [(11, .node []), (14, .node []), (23, .node [])]
theorem tree369 : Closed state369 := by
  apply closeTree state369 [] cert369
  · simp
  · decide
def state371 := stateFrom [9, 2, 0] 4718724 131584
def cert371 : SearchTree := .node [(12, .node []), (13, .node []), (15, .node []), (16, .node []), (20, .node []), (21, .hole 0), (23, .node [])]
theorem tree371 : Closed state371 := by
  apply closeTree state371 [state369] cert371
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree369
  · decide
def state377 := stateFrom [10, 2, 0] 4260100 17408
def cert377 : SearchTree := .node [(11, .node []), (14, .node []), (20, .node [(12, .node [])])]
theorem tree377 : Closed state377 := by
  apply closeTree state377 [] cert377
  · simp
  · decide
def state395 := stateFrom [11, 2, 0] 4325892 34816
def cert395 : SearchTree := .node [(14, .node []), (15, .node []), (19, .node [(10, .node []), (18, .node [])]), (20, .node []), (21, .node [])]
theorem tree395 : Closed state395 := by
  apply closeTree state395 [] cert395
  · simp
  · decide
def state401 := stateFrom [12, 2, 0] 4211716 4096
def cert401 : SearchTree := .node [(16, .node []), (18, .node [(20, .node [])]), (20, .node [])]
theorem tree401 : Closed state401 := by
  apply closeTree state401 [] cert401
  · simp
  · decide
def state406 := stateFrom [16, 2, 0] 4211716 65792
def cert406 : SearchTree := .node [(20, .node [])]
theorem tree406 : Closed state406 := by
  apply closeTree state406 [] cert406
  · simp
  · decide
def state407 := stateFrom [18, 2, 0] 4260100 262208
def cert407 : SearchTree := .node []
theorem tree407 : Closed state407 := by
  apply closeTree state407 [] cert407
  · simp
  · decide
def state408 := stateFrom [20, 2, 0] 4456516 1048592
def cert408 : SearchTree := .node []
theorem tree408 : Closed state408 := by
  apply closeTree state408 [] cert408
  · simp
  · decide
def state409 := stateFrom [2, 0] 4194308 0
def cert409 : SearchTree := .node [(1, .hole 0), (3, .hole 1), (4, .hole 2), (5, .node [(8, .node []), (9, .node []), (14, .node []), (15, .node [])]), (6, .hole 3), (7, .hole 4), (8, .hole 5), (9, .hole 6), (10, .hole 7), (11, .hole 8), (12, .hole 9), (14, .node [(18, .node [(6, .node [])])]), (16, .hole 10), (18, .hole 11), (20, .hole 12)]
theorem tree409 : Closed state409 := by
  apply closeTree state409 [state171, state230, state271, state308, state335, state344, state371, state377, state395, state401, state406, state407, state408] cert409
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree171
    · exact tree230
    · exact tree271
    · exact tree308
    · exact tree335
    · exact tree344
    · exact tree371
    · exact tree377
    · exact tree395
    · exact tree401
    · exact tree406
    · exact tree407
    · exact tree408
  · decide
def state420 := stateFrom [12, 1, 4, 0] 3211568 12290
def cert420 : SearchTree := .node [(17, .node [])]
theorem tree420 : Closed state420 := by
  apply closeTree state420 [] cert420
  · simp
  · decide
def state422 := stateFrom [13, 1, 4, 0] 3277360 12290
def cert422 : SearchTree := .node [(16, .node [])]
theorem tree422 : Closed state422 := by
  apply closeTree state422 [] cert422
  · simp
  · decide
def state424 := stateFrom [16, 1, 4, 0] 3149872 197378
def cert424 : SearchTree := .node [(13, .node [])]
theorem tree424 : Closed state424 := by
  apply closeTree state424 [] cert424
  · simp
  · decide
end E34C.Sorted12x2
