import Sorted34Compact44Bundle

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state27147 := stateFrom [24, 22, 4, 2, 0] 4296032260 1095046160
def cert27147 : SearchTree := .node [(31, .node [(7, .node []), (25, .node [(23, .node [])])])]
theorem tree27147 : Closed state27147 := by
  apply closeTree state27147 [] cert27147
  · simp
  · decide
def state27154 := stateFrom [31, 22, 4, 2, 0] 4463805060 3762622520
def cert27154 : SearchTree := .node []
theorem tree27154 : Closed state27154 := by
  apply closeTree state27154 [] cert27154
  · simp
  · decide
def state27156 := stateFrom [22, 4, 2, 0] 4296032260 1078267920
def cert27156 : SearchTree := .node [(1, .node []), (5, .node [(24, .node [(33, .node [])])]), (13, .node []), (15, .node []), (21, .hole 0), (23, .hole 1), (24, .hole 2), (27, .node []), (30, .node []), (31, .hole 3)]
theorem tree27156 : Closed state27156 := by
  apply closeTree state27156 [state27116, state27129, state27147, state27154] cert27156
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree27116
    · exact tree27129
    · exact tree27147
    · exact tree27154
  · decide
def state27226 := stateFrom [6, 23, 4, 2, 0] 4297203716 1351125072
def cert27226 : SearchTree := .node [(22, .node [(16, .node []), (33, .node [])])]
theorem tree27226 : Closed state27226 := by
  apply closeTree state27226 [] cert27226
  · simp
  · decide
def state27232 := stateFrom [7, 23, 4, 2, 0] 6444883980 1753778352
def cert27232 : SearchTree := .node []
theorem tree27232 : Closed state27232 := by
  apply closeTree state27232 [] cert27232
  · simp
  · decide
def state27250 := stateFrom [10, 23, 4, 2, 0] 4565508164 1166576912
def cert27250 : SearchTree := .node [(17, .node [(13, .node [(26, .node [])])])]
theorem tree27250 : Closed state27250 := by
  apply closeTree state27250 [] cert27250
  · simp
  · decide
def state27256 := stateFrom [14, 23, 4, 2, 0] 4347405828 1087952912
def cert27256 : SearchTree := .node []
theorem tree27256 : Closed state27256 := by
  apply closeTree state27256 [] cert27256
  · simp
  · decide
def state27283 := stateFrom [17, 23, 4, 2, 0] 4565508164 1082820624
def cert27283 : SearchTree := .node [(25, .node [(13, .node [(5, .node []), (7, .node [])])])]
theorem tree27283 : Closed state27283 := by
  apply closeTree state27283 [] cert27283
  · simp
  · decide
def state27288 := stateFrom [18, 23, 4, 2, 0] 4835008548 1083017232
def cert27288 : SearchTree := .node []
theorem tree27288 : Closed state27288 := by
  apply closeTree state27288 [] cert27288
  · simp
  · decide
def state27292 := stateFrom [22, 23, 4, 2, 0] 12887334918 1087952912
def cert27292 : SearchTree := .node []
theorem tree27292 : Closed state27292 := by
  apply closeTree state27292 [] cert27292
  · simp
  · decide
def state27295 := stateFrom [24, 23, 4, 2, 0] 12888072198 1103666192
def cert27295 : SearchTree := .node []
theorem tree27295 : Closed state27295 := by
  apply closeTree state27295 [] cert27295
  · simp
  · decide
def state27301 := stateFrom [25, 23, 4, 2, 0] 4297072644 1116244496
def cert27301 : SearchTree := .node []
theorem tree27301 : Closed state27301 := by
  apply closeTree state27301 [] cert27301
  · simp
  · decide
def state27304 := stateFrom [28, 23, 4, 2, 0] 4850721828 1418234192
def cert27304 : SearchTree := .node []
theorem tree27304 : Closed state27304 := by
  apply closeTree state27304 [] cert27304
  · simp
  · decide
def state27305 := stateFrom [29, 23, 4, 2, 0] 4599063108 1753778352
def cert27305 : SearchTree := .node []
theorem tree27305 : Closed state27305 := by
  apply closeTree state27305 [] cert27305
  · simp
  · decide
def state27307 := stateFrom [30, 23, 4, 2, 0] 4498399620 1351125072
def cert27307 : SearchTree := .node []
theorem tree27307 : Closed state27307 := by
  apply closeTree state27307 [] cert27307
  · simp
  · decide
def state27309 := stateFrom [33, 23, 4, 2, 0] 4850721828 11820107802
def cert27309 : SearchTree := .node []
theorem tree27309 : Closed state27309 := by
  apply closeTree state27309 [] cert27309
  · simp
  · decide
def state27310 := stateFrom [23, 4, 2, 0] 4297072644 1082689552
def cert27310 : SearchTree := .node [(1, .node []), (5, .node [(6, .node [(16, .node []), (33, .node [])]), (22, .node [(16, .node []), (33, .node [])])]), (6, .hole 0), (7, .hole 1), (10, .hole 2), (14, .hole 3), (17, .hole 4), (18, .hole 5), (22, .hole 6), (24, .hole 7), (25, .hole 8), (28, .hole 9), (29, .hole 10), (30, .hole 11), (33, .hole 12)]
theorem tree27310 : Closed state27310 := by
  apply closeTree state27310 [state27226, state27232, state27250, state27256, state27283, state27288, state27292, state27295, state27301, state27304, state27305, state27307, state27309] cert27310
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree27226
    · exact tree27232
    · exact tree27250
    · exact tree27256
    · exact tree27283
    · exact tree27288
    · exact tree27292
    · exact tree27295
    · exact tree27301
    · exact tree27304
    · exact tree27305
    · exact tree27307
    · exact tree27309
  · decide
def state27370 := stateFrom [15, 24, 4, 2, 0] 4341111300 1094247440
def cert27370 : SearchTree := .node [(26, .node [(23, .node [(21, .node [])])])]
theorem tree27370 : Closed state27370 := by
  apply closeTree state27370 [] cert27370
  · simp
  · decide
def state27389 := stateFrom [21, 24, 4, 2, 0] 6446780428 1094247440
def cert27389 : SearchTree := .node [(26, .node [(17, .node [])])]
theorem tree27389 : Closed state27389 := by
  apply closeTree state27389 [] cert27389
  · simp
  · decide
def state27392 := stateFrom [23, 24, 4, 2, 0] 12889657350 1102081040
def cert27392 : SearchTree := .node []
theorem tree27392 : Closed state27392 := by
  apply closeTree state27392 [] cert27392
  · simp
  · decide
def state27407 := stateFrom [25, 24, 4, 2, 0] 12891205638 1133530640
def cert27407 : SearchTree := .node [(26, .node [(21, .node []), (33, .node [])])]
theorem tree27407 : Closed state27407 := by
  apply closeTree state27407 [] cert27407
  · simp
  · decide
def state27410 := stateFrom [26, 24, 4, 2, 0] 4299165700 1158694160
def cert27410 : SearchTree := .node []
theorem tree27410 : Closed state27410 := by
  apply closeTree state27410 [] cert27410
  · simp
  · decide
def state27411 := stateFrom [27, 24, 4, 2, 0] 6455040012 1259357840
def cert27411 : SearchTree := .node []
theorem tree27411 : Closed state27411 := by
  apply closeTree state27411 [] cert27411
  · simp
  · decide
def state27412 := stateFrom [31, 24, 4, 2, 0] 4433383556 3775939640
def cert27412 : SearchTree := .node []
theorem tree27412 : Closed state27412 := by
  apply closeTree state27412 [] cert27412
  · simp
  · decide
def state27414 := stateFrom [24, 4, 2, 0] 4299165700 1091585040
def cert27414 : SearchTree := .node [(1, .node []), (5, .node []), (6, .node []), (7, .node []), (9, .node [(26, .node [])]), (11, .node []), (15, .hole 0), (16, .node []), (21, .hole 1), (23, .hole 2), (25, .hole 3), (26, .hole 4), (27, .hole 5), (31, .hole 6)]
theorem tree27414 : Closed state27414 := by
  apply closeTree state27414 [state27370, state27389, state27392, state27407, state27410, state27411, state27412] cert27414
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree27370
    · exact tree27389
    · exact tree27392
    · exact tree27407
    · exact tree27410
    · exact tree27411
    · exact tree27412
  · decide
def state27478 := stateFrom [10, 25, 4, 2, 0] 4572350532 1193289488
def cert27478 : SearchTree := .node [(27, .node [])]
theorem tree27478 : Closed state27478 := by
  apply closeTree state27478 [] cert27478
  · simp
  · decide
def state27506 := stateFrom [14, 25, 4, 2, 0] 4320136196 1114665488
def cert27506 : SearchTree := .node [(15, .node [(10, .node [(9, .node [])]), (11, .node [(21, .node []), (22, .node [])]), (33, .node [(22, .node [])])])]
theorem tree27506 : Closed state27506 := by
  apply closeTree state27506 [] cert27506
  · simp
  · decide
def state27533 := stateFrom [15, 25, 4, 2, 0] 4320136196 1109959184
def cert27533 : SearchTree := .node [(27, .node [(10, .node []), (11, .node [(21, .node []), (33, .node [])]), (22, .node [(33, .node [])])])]
theorem tree27533 : Closed state27533 := by
  apply closeTree state27533 [] cert27533
  · simp
  · decide
def state27538 := stateFrom [18, 25, 4, 2, 0] 4438640772 1109729808
def cert27538 : SearchTree := .node []
theorem tree27538 : Closed state27538 := by
  apply closeTree state27538 [] cert27538
  · simp
  · decide
def state27541 := stateFrom [22, 25, 4, 2, 0] 6451169292 1114665488
def cert27541 : SearchTree := .node []
theorem tree27541 : Closed state27541 := by
  apply closeTree state27541 [] cert27541
  · simp
  · decide
def state27544 := stateFrom [24, 25, 4, 2, 0] 12894357510 1130378768
def cert27544 : SearchTree := .node []
theorem tree27544 : Closed state27544 := by
  apply closeTree state27544 [] cert27544
  · simp
  · decide
def state27575 := stateFrom [33, 27, 26, 25, 4, 2, 0] 12897490950 4280297464
def cert27575 : SearchTree := .node [(10, .node []), (21, .node [])]
theorem tree27575 : Closed state27575 := by
  apply closeTree state27575 [] cert27575
  · simp
  · decide
def state27576 := stateFrom [27, 26, 25, 4, 2, 0] 12897490950 1327507344
def cert27576 : SearchTree := .node [(11, .node [(10, .node [])]), (12, .node [(10, .node [])]), (22, .node [(10, .node []), (21, .node [])]), (33, .hole 0)]
theorem tree27576 : Closed state27576 := by
  apply closeTree state27576 [state27575] cert27576
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree27575
  · decide
def state27577 := stateFrom [26, 25, 4, 2, 0] 12897490950 1193289488
def cert27577 : SearchTree := .node [(27, .hole 0)]
theorem tree27577 : Closed state27577 := by
  apply closeTree state27577 [state27576] cert27577
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree27576
  · decide
def state27581 := stateFrom [27, 25, 4, 2, 0] 4303357956 1243619984
def cert27581 : SearchTree := .node []
theorem tree27581 : Closed state27581 := by
  apply closeTree state27581 [] cert27581
  · simp
  · decide
def state27584 := stateFrom [31, 25, 4, 2, 0] 4706011332 3793756728
def cert27584 : SearchTree := .node []
theorem tree27584 : Closed state27584 := by
  apply closeTree state27584 [] cert27584
  · simp
  · decide
def state27586 := stateFrom [25, 4, 2, 0] 4303357956 1109402128
def cert27586 : SearchTree := .node [(1, .node []), (5, .node []), (6, .node []), (7, .node []), (9, .node [(27, .node [(5, .node [(21, .node [])])])]), (10, .hole 0), (14, .hole 1), (15, .hole 2), (18, .hole 3), (22, .hole 4), (24, .hole 5), (26, .hole 6), (27, .hole 7), (31, .hole 8)]
theorem tree27586 : Closed state27586 := by
  apply closeTree state27586 [state27478, state27506, state27533, state27538, state27541, state27544, state27577, state27581, state27584] cert27586
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree27478
    · exact tree27506
    · exact tree27533
    · exact tree27538
    · exact tree27541
    · exact tree27544
    · exact tree27577
    · exact tree27581
    · exact tree27584
  · decide
def state27642 := stateFrom [27, 26, 4, 2, 0] 12910070790 1312822160
def cert27642 : SearchTree := .node [(28, .node [(23, .node [(22, .node [])])])]
theorem tree27642 : Closed state27642 := by
  apply closeTree state27642 [] cert27642
  · simp
  · decide
def state27658 := stateFrom [28, 26, 4, 2, 0] 4311745540 1413484880
def cert27658 : SearchTree := .node [(33, .node [(5, .node [])])]
theorem tree27658 : Closed state27658 := by
  apply closeTree state27658 [] cert27658
  · simp
  · decide
end E34C.Sorted34

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state27661 := stateFrom [26, 4, 2, 0] 4311745540 1145049360
def cert27661 : SearchTree := .node [(1, .node []), (5, .node []), (6, .node []), (9, .node []), (15, .node []), (21, .node []), (25, .node []), (27, .hole 0), (28, .hole 1), (33, .node [])]
theorem tree27661 : Closed state27661 := by
  apply closeTree state27661 [state27642, state27658] cert27661
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree27642
    · exact tree27658
  · decide
def state27740 := stateFrom [32, 29, 13, 27, 4, 2, 0] 4329914884 4171802872
def cert27740 : SearchTree := .node [(12, .node []), (23, .node [(30, .node [])]), (30, .node [])]
theorem tree27740 : Closed state27740 := by
  apply closeTree state27740 [] cert27740
  · simp
  · decide
def state27741 := stateFrom [29, 13, 27, 4, 2, 0] 4329914884 1755326640
def cert27741 : SearchTree := .node [(14, .node [(5, .node []), (23, .node [(30, .node [])]), (30, .node [])]), (32, .hole 0)]
theorem tree27741 : Closed state27741 := by
  apply closeTree state27741 [state27740] cert27741
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree27740
  · decide
def state27744 := stateFrom [13, 27, 4, 2, 0] 4329587204 1218455696
def cert27744 : SearchTree := .node [(18, .node [(14, .node [])]), (29, .hole 0)]
theorem tree27744 : Closed state27744 := by
  apply closeTree state27744 [state27741] cert27744
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree27741
  · decide
def state27768 := stateFrom [26, 27, 4, 2, 0] 12922655238 1300237712
def cert27768 : SearchTree := .node []
theorem tree27768 : Closed state27768 := by
  apply closeTree state27768 [] cert27768
  · simp
  · decide
def state27770 := stateFrom [28, 27, 4, 2, 0] 12935235078 1551894992
def cert27770 : SearchTree := .node []
theorem tree27770 : Closed state27770 := by
  apply closeTree state27770 [] cert27770
  · simp
  · decide
def state27772 := stateFrom [29, 27, 4, 2, 0] 4328522244 1753221296
def cert27772 : SearchTree := .node []
theorem tree27772 : Closed state27772 := by
  apply closeTree state27772 [] cert27772
  · simp
  · decide
def state27774 := stateFrom [33, 27, 4, 2, 0] 5133828708 11953768602
def cert27774 : SearchTree := .node []
theorem tree27774 : Closed state27774 := by
  apply closeTree state27774 [] cert27774
  · simp
  · decide
def state27775 := stateFrom [27, 4, 2, 0] 4328522244 1216350352
def cert27775 : SearchTree := .node [(1, .node []), (6, .node []), (7, .node []), (10, .node []), (13, .hole 0), (14, .node []), (18, .node []), (21, .node []), (22, .node []), (26, .hole 1), (28, .hole 2), (29, .hole 3), (33, .hole 4)]
theorem tree27775 : Closed state27775 := by
  apply closeTree state27775 [state27744, state27768, state27770, state27772, state27774] cert27775
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree27744
    · exact tree27768
    · exact tree27770
    · exact tree27772
    · exact tree27774
  · decide
def state27856 := stateFrom [16, 30, 12, 28, 4, 2, 0] 4362404100 1364218960
def cert27856 : SearchTree := .node [(24, .node [(33, .node [])]), (33, .node [])]
theorem tree27856 : Closed state27856 := by
  apply closeTree state27856 [] cert27856
  · simp
  · decide
def state27875 := stateFrom [17, 30, 12, 28, 4, 2, 0] 4362535172 1911078000
def cert27875 : SearchTree := .node [(1, .node []), (9, .node [(33, .node [])]), (15, .node []), (25, .node []), (33, .node [])]
theorem tree27875 : Closed state27875 := by
  apply closeTree state27875 [] cert27875
  · simp
  · decide
def state27881 := stateFrom [30, 12, 28, 4, 2, 0] 4362404100 1363154000
def cert27881 : SearchTree := .node [(8, .node [(9, .node []), (24, .node [(25, .node [])]), (25, .node [])]), (16, .hole 0), (17, .hole 1)]
theorem tree27881 : Closed state27881 := by
  apply closeTree state27881 [state27856, state27875] cert27881
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree27856
    · exact tree27875
  · decide
def state27883 := stateFrom [12, 28, 4, 2, 0] 4362404100 1363154000
def cert27883 : SearchTree := .node [(30, .hole 0)]
theorem tree27883 : Closed state27883 := by
  apply closeTree state27883 [state27881] cert27883
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree27881
  · decide
def state27929 := stateFrom [17, 28, 4, 2, 0] 4372572420 1359643728
def cert27929 : SearchTree := .node [(30, .node [(8, .node [(29, .node []), (31, .node [])]), (11, .node [(24, .node [])]), (21, .node [(29, .node [])])])]
theorem tree27929 : Closed state27929 := by
  apply closeTree state27929 [] cert27929
  · simp
  · decide
def state27934 := stateFrom [23, 28, 4, 2, 0] 4899504420 1369451600
def cert27934 : SearchTree := .node []
theorem tree27934 : Closed state27934 := by
  apply closeTree state27934 [] cert27934
  · simp
  · decide
def state27936 := stateFrom [25, 28, 4, 2, 0] 6511665420 1400901200
def cert27936 : SearchTree := .node []
theorem tree27936 : Closed state27936 := by
  apply closeTree state27936 [] cert27936
  · simp
  · decide
def state27938 := stateFrom [27, 28, 4, 2, 0] 12960401670 1526728400
def cert27938 : SearchTree := .node []
theorem tree27938 : Closed state27938 := by
  apply closeTree state27938 [] cert27938
  · simp
  · decide
def state27953 := stateFrom [29, 28, 4, 2, 0] 12985565958 2030044400
def cert27953 : SearchTree := .node [(30, .node [(33, .node [])])]
theorem tree27953 : Closed state27953 := by
  apply closeTree state27953 [] cert27953
  · simp
  · decide
def state27954 := stateFrom [30, 28, 4, 2, 0] 4362076420 1358955600
def cert27954 : SearchTree := .node []
theorem tree27954 : Closed state27954 := by
  apply closeTree state27954 [] cert27954
  · simp
  · decide
def state27955 := stateFrom [33, 28, 4, 2, 0] 4898947364 12096373850
def cert27955 : SearchTree := .node []
theorem tree27955 : Closed state27955 := by
  apply closeTree state27955 [] cert27955
  · simp
  · decide
def state27956 := stateFrom [28, 4, 2, 0] 4362076420 1358955600
def cert27956 : SearchTree := .node [(1, .node []), (6, .node []), (7, .node []), (11, .node []), (12, .hole 0), (13, .node [(30, .node [])]), (16, .node []), (17, .hole 1), (21, .node []), (23, .hole 2), (25, .hole 3), (27, .hole 4), (29, .hole 5), (30, .hole 6), (33, .hole 7)]
theorem tree27956 : Closed state27956 := by
  apply closeTree state27956 [state27883, state27929, state27934, state27936, state27938, state27953, state27954, state27955] cert27956
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree27883
    · exact tree27929
    · exact tree27934
    · exact tree27936
    · exact tree27938
    · exact tree27953
    · exact tree27954
    · exact tree27955
  · decide
def state28008 := stateFrom [32, 22, 6, 29, 4, 2, 0] 4437903492 4149237624
def cert28008 : SearchTree := .node [(14, .node [])]
theorem tree28008 : Closed state28008 := by
  apply closeTree state28008 [] cert28008
  · simp
  · decide
def state28009 := stateFrom [22, 6, 29, 4, 2, 0] 4437903492 1917866608
def cert28009 : SearchTree := .node [(7, .node [(14, .node []), (30, .node [])]), (16, .node [(5, .node []), (14, .node [])]), (23, .node [(5, .node [])]), (32, .hole 0)]
theorem tree28009 : Closed state28009 := by
  apply closeTree state28009 [state28008] cert28009
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree28008
  · decide
def state28013 := stateFrom [6, 29, 4, 2, 0] 4437575812 1912603248
def cert28013 : SearchTree := .node [(22, .hole 0)]
theorem tree28013 : Closed state28013 := by
  apply closeTree state28013 [state28009] cert28013
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree28009
  · decide
def state28049 := stateFrom [32, 31, 11, 29, 4, 2, 0] 4430577796 12660517498
def cert28049 : SearchTree := .node [(5, .node []), (12, .node []), (30, .node [])]
theorem tree28049 : Closed state28049 := by
  apply closeTree state28049 [] cert28049
  · simp
  · decide
def state28050 := stateFrom [31, 11, 29, 4, 2, 0] 4430577796 3800042040
def cert28050 : SearchTree := .node [(7, .node [(5, .node []), (21, .node []), (23, .node [])]), (14, .node [(30, .node [])]), (32, .hole 0)]
theorem tree28050 : Closed state28050 := by
  apply closeTree state28050 [state28049] cert28050
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree28049
  · decide
def state28051 := stateFrom [11, 29, 4, 2, 0] 4429512836 1652558384
def cert28051 : SearchTree := .node [(31, .hole 0)]
theorem tree28051 : Closed state28051 := by
  apply closeTree state28051 [state28050] cert28051
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree28050
  · decide
def state28086 := stateFrom [21, 29, 4, 2, 0] 4496425348 1646830128
def cert28086 : SearchTree := .node []
theorem tree28086 : Closed state28086 := by
  apply closeTree state28086 [] cert28086
  · simp
  · decide
def state28089 := stateFrom [22, 29, 4, 2, 0] 4429512836 1649431088
def cert28089 : SearchTree := .node []
theorem tree28089 : Closed state28089 := by
  apply closeTree state28089 [] cert28089
  · simp
  · decide
def state28092 := stateFrom [23, 29, 4, 2, 0] 4698177732 1654663728
def cert28092 : SearchTree := .node []
theorem tree28092 : Closed state28092 := by
  apply closeTree state28092 [] cert28092
  · simp
  · decide
def state28093 := stateFrom [26, 29, 4, 2, 0] 6580867212 1728055088
def cert28093 : SearchTree := .node []
theorem tree28093 : Closed state28093 := by
  apply closeTree state28093 [] cert28093
  · simp
  · decide
def state28094 := stateFrom [28, 29, 4, 2, 0] 13035897990 1979712368
def cert28094 : SearchTree := .node []
theorem tree28094 : Closed state28094 := by
  apply closeTree state28094 [] cert28094
  · simp
  · decide
def state28119 := stateFrom [26, 31, 30, 29, 4, 2, 0] 13086228870 4081063544
def cert28119 : SearchTree := .node [(19, .node [(25, .node [])]), (25, .node [])]
theorem tree28119 : Closed state28119 := by
  apply closeTree state28119 [] cert28119
  · simp
  · decide
def state28120 := stateFrom [31, 30, 29, 4, 2, 0] 13086228870 4060086904
def cert28120 : SearchTree := .node [(7, .node [(14, .node []), (15, .node [])]), (8, .node [(15, .node []), (16, .node [])]), (26, .hole 0)]
theorem tree28120 : Closed state28120 := by
  apply closeTree state28120 [state28119] cert28120
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree28119
  · decide
def state28121 := stateFrom [30, 29, 4, 2, 0] 13086228870 1912603248
def cert28121 : SearchTree := .node [(31, .hole 0)]
theorem tree28121 : Closed state28121 := by
  apply closeTree state28121 [state28120] cert28121
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree28120
  · decide
def state28122 := stateFrom [31, 29, 4, 2, 0] 4429185156 3791651384
def cert28122 : SearchTree := .node []
theorem tree28122 : Closed state28122 := by
  apply closeTree state28122 [] cert28122
  · simp
  · decide
end E34C.Sorted34
