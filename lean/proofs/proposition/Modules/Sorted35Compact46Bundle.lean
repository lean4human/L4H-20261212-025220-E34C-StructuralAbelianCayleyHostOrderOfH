import Sorted35Compact44Bundle

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state26143 := stateFrom [31, 23, 1, 0] 18257813538 2290094352
def cert26143 : SearchTree := .node [(9, .hole 0), (10, .node []), (18, .node [(32, .node [])]), (26, .node []), (28, .node []), (32, .node [])]
theorem tree26143 : Closed state26143 := by
  apply closeTree state26143 [state26115] cert26143
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree26115
  · decide
def state26196 := stateFrom [18, 32, 23, 1, 0] 20407410738 4370862600
def cert26196 : SearchTree := .node [(19, .node [])]
theorem tree26196 : Closed state26196 := by
  apply closeTree state26196 [] cert26196
  · simp
  · decide
def state26202 := stateFrom [19, 32, 23, 1, 0] 19331555346 4371452424
def cert26202 : SearchTree := .node []
theorem tree26202 : Closed state26202 := by
  apply closeTree state26202 [] cert26202
  · simp
  · decide
def state26204 := stateFrom [21, 32, 23, 1, 0] 27938269206 4373664264
def cert26204 : SearchTree := .node []
theorem tree26204 : Closed state26204 := by
  apply closeTree state26204 [] cert26204
  · simp
  · decide
def state26206 := stateFrom [24, 32, 23, 1, 0] 19465773330 4387248648
def cert26206 : SearchTree := .node []
theorem tree26206 : Closed state26206 := by
  apply closeTree state26206 [] cert26206
  · simp
  · decide
def state26228 := stateFrom [13, 28, 27, 32, 23, 1, 0] 20405297202 4810463112
def cert26228 : SearchTree := .node [(8, .node []), (9, .node [(17, .node [])]), (17, .node [])]
theorem tree26228 : Closed state26228 := by
  apply closeTree state26228 [] cert26228
  · simp
  · decide
def state26250 := stateFrom [34, 28, 27, 32, 23, 1, 0] 20405297202 13916707788
def cert26250 : SearchTree := .node [(3, .node [])]
theorem tree26250 : Closed state26250 := by
  apply closeTree state26250 [] cert26250
  · simp
  · decide
def state26251 := stateFrom [28, 27, 32, 23, 1, 0] 20405297202 4773122952
def cert26251 : SearchTree := .node [(4, .node [(3, .node [(9, .node [])]), (9, .node [])]), (13, .hole 0), (30, .node [(17, .node []), (25, .node [])]), (34, .hole 1)]
theorem tree26251 : Closed state26251 := by
  apply closeTree state26251 [state26228, state26250] cert26251
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree26228
    · exact tree26250
  · decide
def state26253 := stateFrom [27, 32, 23, 1, 0] 20405297202 4504687368
def cert26253 : SearchTree := .node [(28, .hole 0)]
theorem tree26253 : Closed state26253 := by
  apply closeTree state26253 [state26251] cert26253
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree26251
  · decide
def state26255 := stateFrom [28, 32, 23, 1, 0] 20405297202 4773122952
def cert26255 : SearchTree := .node []
theorem tree26255 : Closed state26255 := by
  apply closeTree state26255 [] cert26255
  · simp
  · decide
def state26257 := stateFrom [33, 32, 23, 1, 0] 19365110802 12960403980
def cert26257 : SearchTree := .node []
theorem tree26257 : Closed state26257 := by
  apply closeTree state26257 [] cert26257
  · simp
  · decide
def state26258 := stateFrom [32, 23, 1, 0] 19331555346 4370469384
def cert26258 : SearchTree := .node [(10, .node [(27, .node [(4, .node []), (13, .node [])]), (28, .node [(13, .node [(26, .node [])])])]), (15, .node []), (18, .hole 0), (19, .hole 1), (21, .hole 2), (24, .hole 3), (27, .hole 4), (28, .hole 5), (33, .hole 6)]
theorem tree26258 : Closed state26258 := by
  apply closeTree state26258 [state26196, state26202, state26204, state26206, state26253, state26255, state26257] cert26258
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree26196
    · exact tree26202
    · exact tree26204
    · exact tree26206
    · exact tree26253
    · exact tree26255
    · exact tree26257
  · decide
def state26289 := stateFrom [33, 23, 1, 0] 21479038986 8631882756
def cert26289 : SearchTree := .node [(7, .node []), (9, .node []), (20, .node []), (24, .node []), (26, .node []), (28, .node []), (30, .node [])]
theorem tree26289 : Closed state26289 := by
  apply closeTree state26289 [] cert26289
  · simp
  · decide
def state26290 := stateFrom [23, 1, 0] 17184071682 8392704
def cert26290 : SearchTree := .node [(25, .node [(3, .node []), (10, .node []), (26, .node [])]), (26, .hole 0), (27, .hole 1), (28, .hole 2), (29, .hole 3), (30, .hole 4), (31, .hole 5), (32, .hole 6), (33, .hole 7)]
theorem tree26290 : Closed state26290 := by
  apply closeTree state26290 [state25743, state25801, state25841, state25991, state26079, state26143, state26258, state26289] cert26290
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree25743
    · exact tree25801
    · exact tree25841
    · exact tree25991
    · exact tree26079
    · exact tree26143
    · exact tree26258
    · exact tree26289
  · decide
def state26373 := stateFrom [27, 24, 1, 0] 17255371266 4445964552
def cert26373 : SearchTree := .node [(4, .node []), (8, .node []), (15, .node []), (18, .node []), (25, .node []), (28, .node []), (33, .node [])]
theorem tree26373 : Closed state26373 := by
  apply closeTree state26373 [] cert26373
  · simp
  · decide
def state26405 := stateFrom [28, 24, 1, 0] 17322479874 2432698512
def cert26405 : SearchTree := .node [(5, .node []), (16, .node []), (25, .node []), (26, .node []), (29, .node [])]
theorem tree26405 : Closed state26405 := by
  apply closeTree state26405 [] cert26405
  · simp
  · decide
def state26451 := stateFrom [29, 24, 1, 0] 17456697474 1627392096
def cert26451 : SearchTree := .node [(6, .node []), (9, .node []), (17, .node []), (22, .node []), (25, .node []), (31, .node [])]
theorem tree26451 : Closed state26451 := by
  apply closeTree state26451 [] cert26451
  · simp
  · decide
def state26509 := stateFrom [19, 31, 24, 1, 0] 18262003746 2433681552
def cert26509 : SearchTree := .node [(25, .node [(5, .node [(11, .node []), (17, .node [])]), (34, .node [(11, .node []), (28, .node [])])])]
theorem tree26509 : Closed state26509 := by
  apply closeTree state26509 [] cert26509
  · simp
  · decide
def state26519 := stateFrom [31, 24, 1, 0] 18262003746 2432698512
def cert26519 : SearchTree := .node [(8, .node []), (18, .node [(19, .node [])]), (19, .hole 0), (25, .node []), (26, .node []), (29, .node []), (32, .node [])]
theorem tree26519 : Closed state26519 := by
  apply closeTree state26519 [state26509] cert26519
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree26509
  · decide
def state26569 := stateFrom [28, 32, 24, 1, 0] 19335745554 4714400136
def cert26569 : SearchTree := .node []
theorem tree26569 : Closed state26569 := by
  apply closeTree state26569 [] cert26569
  · simp
  · decide
def state26570 := stateFrom [33, 32, 24, 1, 0] 19402854930 13035899148
def cert26570 : SearchTree := .node []
theorem tree26570 : Closed state26570 := by
  apply closeTree state26570 [] cert26570
  · simp
  · decide
def state26571 := stateFrom [32, 24, 1, 0] 19335745554 4445964552
def cert26571 : SearchTree := .node [(9, .node [(28, .node [])]), (10, .node []), (11, .node []), (17, .node []), (20, .node []), (25, .node []), (26, .node []), (28, .hole 0), (33, .hole 1)]
theorem tree26571 : Closed state26571 := by
  apply closeTree state26571 [state26569, state26570] cert26571
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree26569
    · exact tree26570
  · decide
def state26620 := stateFrom [21, 33, 24, 1, 0] 21483229194 8677018116
def cert26620 : SearchTree := .node [(27, .node [(3, .node []), (6, .node []), (29, .node [])])]
theorem tree26620 : Closed state26620 := by
  apply closeTree state26620 [] cert26620
  · simp
  · decide
def state26628 := stateFrom [33, 24, 1, 0] 21483229194 8673823236
def cert26628 : SearchTree := .node [(10, .node []), (11, .node []), (14, .node []), (18, .node []), (21, .hole 0), (25, .node []), (27, .node []), (28, .node [])]
theorem tree26628 : Closed state26628 := by
  apply closeTree state26628 [state26620] cert26628
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree26620
  · decide
def state26629 := stateFrom [24, 1, 0] 17188261890 16779264
def cert26629 : SearchTree := .node [(26, .node [(3, .node []), (4, .node []), (14, .node []), (16, .node []), (27, .node [])]), (27, .hole 0), (28, .hole 1), (29, .hole 2), (31, .hole 3), (32, .hole 4), (33, .hole 5)]
theorem tree26629 : Closed state26629 := by
  apply closeTree state26629 [state26373, state26405, state26451, state26519, state26571, state26628] cert26629
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree26373
    · exact tree26405
    · exact tree26451
    · exact tree26519
    · exact tree26571
    · exact tree26628
  · decide
def state26665 := stateFrom [16, 27, 25, 1, 0] 17263757826 8759379204
def cert26665 : SearchTree := .node []
theorem tree26665 : Closed state26665 := by
  apply closeTree state26665 [] cert26665
  · simp
  · decide
def state26669 := stateFrom [18, 27, 25, 1, 0] 17532193410 8758101252
def cert26669 : SearchTree := .node []
theorem tree26669 : Closed state26669 := by
  apply closeTree state26669 [] cert26669
  · simp
  · decide
def state26673 := stateFrom [28, 27, 25, 1, 0] 21558725130 9026143620
def cert26673 : SearchTree := .node []
theorem tree26673 : Closed state26673 := by
  apply closeTree state26673 [] cert26673
  · simp
  · decide
end E34C.Sorted35

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state26675 := stateFrom [27, 25, 1, 0] 17263757826 8757708036
def cert26675 : SearchTree := .node [(3, .node [(16, .node [(11, .node [(20, .node []), (33, .node [])]), (13, .node [])])]), (4, .node []), (8, .node []), (16, .hole 0), (18, .hole 1), (28, .hole 2)]
theorem tree26675 : Closed state26675 := by
  apply closeTree state26675 [state26665, state26669, state26673] cert26675
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree26665
    · exact tree26669
    · exact tree26673
  · decide
def state26730 := stateFrom [29, 25, 1, 0] 17465084034 2717910096
def cert26730 : SearchTree := .node [(14, .node []), (18, .node []), (22, .node []), (26, .node []), (27, .node [])]
theorem tree26730 : Closed state26730 := by
  apply closeTree state26730 [] cert26730
  · simp
  · decide
def state26815 := stateFrom [23, 31, 19, 30, 25, 1, 0] 17741912130 12252554676
def cert26815 : SearchTree := .node [(17, .node [(22, .node [])]), (22, .node [])]
theorem tree26815 : Closed state26815 := by
  apply closeTree state26815 [] cert26815
  · simp
  · decide
def state26831 := stateFrom [31, 19, 30, 25, 1, 0] 17741912130 3255764016
def cert26831 : SearchTree := .node [(11, .node [(5, .node []), (17, .node [(22, .node [])]), (22, .node [])]), (23, .hole 0), (34, .node [(5, .node []), (22, .node [])])]
theorem tree26831 : Closed state26831 := by
  apply closeTree state26831 [state26815] cert26831
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree26815
  · decide
def state26833 := stateFrom [19, 30, 25, 1, 0] 17733519426 1108280352
def cert26833 : SearchTree := .node [(31, .hole 0)]
theorem tree26833 : Closed state26833 := by
  apply closeTree state26833 [state26831] cert26833
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree26831
  · decide
def state26841 := stateFrom [27, 30, 25, 1, 0] 30618421326 1308624672
def cert26841 : SearchTree := .node []
theorem tree26841 : Closed state26841 := by
  apply closeTree state26841 [] cert26841
  · simp
  · decide
def state26848 := stateFrom [28, 30, 25, 1, 0] 30618421326 1509950880
def cert26848 : SearchTree := .node [(31, .node [])]
theorem tree26848 : Closed state26848 := by
  apply closeTree state26848 [] cert26848
  · simp
  · decide
def state26850 := stateFrom [31, 30, 25, 1, 0] 17733519426 3254780976
def cert26850 : SearchTree := .node []
theorem tree26850 : Closed state26850 := by
  apply closeTree state26850 [] cert26850
  · simp
  · decide
def state26851 := stateFrom [32, 30, 25, 1, 0] 26591889606 7549748280
def cert26851 : SearchTree := .node []
theorem tree26851 : Closed state26851 := by
  apply closeTree state26851 [] cert26851
  · simp
  · decide
def state26852 := stateFrom [30, 25, 1, 0] 17733519426 1107297312
def cert26852 : SearchTree := .node [(8, .node [(31, .node [])]), (10, .node []), (14, .node [(31, .node [])]), (18, .node [(19, .node [])]), (19, .hole 0), (26, .node []), (27, .hole 1), (28, .hole 2), (31, .hole 3), (32, .hole 4)]
theorem tree26852 : Closed state26852 := by
  apply closeTree state26852 [state26833, state26841, state26848, state26850, state26851] cert26852
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree26833
    · exact tree26841
    · exact tree26848
    · exact tree26850
    · exact tree26851
  · decide
def state26900 := stateFrom [10, 31, 25, 1, 0] 18273585186 2785019472
def cert26900 : SearchTree := .node []
theorem tree26900 : Closed state26900 := by
  apply closeTree state26900 [] cert26900
  · simp
  · decide
def state26905 := stateFrom [14, 31, 25, 1, 0] 18270783522 2724226128
def cert26905 : SearchTree := .node []
theorem tree26905 : Closed state26905 := by
  apply closeTree state26905 [] cert26905
  · simp
  · decide
def state26911 := stateFrom [20, 31, 25, 1, 0] 18270390306 2719581264
def cert26911 : SearchTree := .node []
theorem tree26911 : Closed state26911 := by
  apply closeTree state26911 [] cert26911
  · simp
  · decide
def state26915 := stateFrom [26, 31, 25, 1, 0] 18270390306 2785019472
def cert26915 : SearchTree := .node []
theorem tree26915 : Closed state26915 := by
  apply closeTree state26915 [] cert26915
  · simp
  · decide
def state26916 := stateFrom [28, 31, 25, 1, 0] 22565357610 3120563664
def cert26916 : SearchTree := .node []
theorem tree26916 : Closed state26916 := by
  apply closeTree state26916 [] cert26916
  · simp
  · decide
def state26917 := stateFrom [32, 31, 25, 1, 0] 18538825890 7012877400
def cert26917 : SearchTree := .node []
theorem tree26917 : Closed state26917 := by
  apply closeTree state26917 [] cert26917
  · simp
  · decide
def state26918 := stateFrom [31, 25, 1, 0] 18270390306 2717910096
def cert26918 : SearchTree := .node [(7, .node [(8, .node [(17, .node [(29, .node [])]), (23, .node [])])]), (8, .node [(20, .node [(23, .node [])])]), (10, .hole 0), (14, .hole 1), (20, .hole 2), (26, .hole 3), (28, .hole 4), (32, .hole 5)]
theorem tree26918 : Closed state26918 := by
  apply closeTree state26918 [state26900, state26905, state26911, state26915, state26916, state26917] cert26918
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree26900
    · exact tree26905
    · exact tree26911
    · exact tree26915
    · exact tree26916
    · exact tree26917
  · decide
def state26949 := stateFrom [32, 25, 1, 0] 19344132114 4596958344
def cert26949 : SearchTree := .node [(8, .node []), (14, .node []), (21, .node []), (27, .node []), (33, .node [])]
theorem tree26949 : Closed state26949 := by
  apply closeTree state26949 [] cert26949
  · simp
  · decide
def state26977 := stateFrom [33, 25, 1, 0] 21491615754 8757708036
def cert26977 : SearchTree := .node [(9, .node []), (14, .node []), (22, .node []), (26, .node []), (28, .node []), (29, .node [])]
theorem tree26977 : Closed state26977 := by
  apply closeTree state26977 [] cert26977
  · simp
  · decide
def state26978 := stateFrom [25, 1, 0] 17196648450 33555456
def cert26978 : SearchTree := .node [(27, .hole 0), (28, .node [(4, .node []), (16, .node []), (17, .node []), (20, .node []), (26, .node []), (29, .node []), (33, .node [])]), (29, .hole 1), (30, .hole 2), (31, .hole 3), (32, .hole 4), (33, .hole 5)]
theorem tree26978 : Closed state26978 := by
  apply closeTree state26978 [state26675, state26730, state26852, state26918, state26949, state26977] cert26978
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree26675
    · exact tree26730
    · exact tree26852
    · exact tree26918
    · exact tree26949
    · exact tree26977
  · decide
def state27051 := stateFrom [29, 26, 1, 0] 17481860226 4898947656
def cert27051 : SearchTree := .node [(4, .node []), (5, .node []), (16, .node []), (19, .node []), (22, .node []), (27, .node []), (30, .node []), (33, .node [])]
theorem tree27051 : Closed state27051 := by
  apply closeTree state27051 [] cert27051
  · simp
  · decide
def state27089 := stateFrom [30, 26, 1, 0] 17750295618 3288334896
def cert27089 : SearchTree := .node [(5, .node []), (16, .node []), (20, .node []), (24, .node []), (27, .node []), (28, .node []), (32, .node [])]
theorem tree27089 : Closed state27089 := by
  apply closeTree state27089 [] cert27089
  · simp
  · decide
def state27144 := stateFrom [27, 22, 32, 26, 1, 0] 20434650162 5039481672
def cert27144 : SearchTree := .node [(10, .node [(15, .node []), (20, .node [])]), (15, .node []), (20, .node []), (34, .node [(3, .node []), (29, .node [])])]
theorem tree27144 : Closed state27144 := by
  apply closeTree state27144 [] cert27144
  · simp
  · decide
def state27147 := stateFrom [22, 32, 26, 1, 0] 19360908306 4905263688
def cert27147 : SearchTree := .node [(27, .hole 0)]
theorem tree27147 : Closed state27147 := by
  apply closeTree state27147 [state27144] cert27147
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree27144
  · decide
def state27182 := stateFrom [10, 30, 28, 32, 26, 1, 0] 27950842902 6381609960
def cert27182 : SearchTree := .node [(6, .node [(12, .node [])]), (8, .node []), (9, .node [(12, .node [])]), (12, .node [])]
theorem tree27182 : Closed state27182 := by
  apply closeTree state27182 [] cert27182
  · simp
  · decide
def state27188 := stateFrom [30, 28, 32, 26, 1, 0] 27950842902 6375343080
def cert27188 : SearchTree := .node [(4, .node [(6, .node [(14, .node [])]), (8, .node []), (14, .node [])]), (10, .hole 0)]
theorem tree27188 : Closed state27188 := by
  apply closeTree state27188 [state27182] cert27188
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree27182
  · decide
def state27189 := stateFrom [28, 32, 26, 1, 0] 27950842902 5301601224
def cert27189 : SearchTree := .node [(30, .hole 0)]
theorem tree27189 : Closed state27189 := by
  apply closeTree state27189 [state27188] cert27189
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree27188
  · decide
end E34C.Sorted35
