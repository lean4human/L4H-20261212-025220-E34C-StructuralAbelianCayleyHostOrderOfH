import Sorted35Compact52Bundle

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state30625 := stateFrom [22, 17, 25, 2, 5, 0] 5504008488 8636478468
def cert30625 : SearchTree := .node [(3, .node [(6, .node []), (11, .node []), (18, .node []), (23, .node [])]), (15, .node [(18, .node []), (23, .node [])])]
theorem tree30625 : Closed state30625 := by
  apply closeTree state30625 [] cert30625
  · simp
  · decide
def state30630 := stateFrom [17, 25, 2, 5, 0] 5504008488 8632275972
def cert30630 : SearchTree := .node [(22, .hole 0)]
theorem tree30630 : Closed state30630 := by
  apply closeTree state30630 [state30625] cert30630
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree30625
  · decide
def state30647 := stateFrom [25, 2, 5, 0] 5369790504 8631882756
def cert30647 : SearchTree := .node [(7, .node []), (11, .node []), (17, .hole 0), (22, .node []), (28, .node []), (31, .node []), (33, .node []), (34, .node [])]
theorem tree30647 : Closed state30647 := by
  apply closeTree state30647 [state30630] cert30647
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree30630
  · decide
def state30689 := stateFrom [30, 23, 7, 26, 2, 5, 0] 5371412520 11132083860
def cert30689 : SearchTree := .node [(11, .node []), (25, .node [])]
theorem tree30689 : Closed state30689 := by
  apply closeTree state30689 [] cert30689
  · simp
  · decide
def state30690 := stateFrom [23, 7, 26, 2, 5, 0] 5371412520 8951044740
def cert30690 : SearchTree := .node [(3, .node [(17, .node []), (33, .node [])]), (14, .node [(11, .node []), (17, .node []), (33, .node [])]), (30, .hole 0)]
theorem tree30690 : Closed state30690 := by
  apply closeTree state30690 [state30689] cert30690
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree30689
  · decide
def state30701 := stateFrom [7, 26, 2, 5, 0] 5371412520 8942258820
def cert30701 : SearchTree := .node [(23, .hole 0), (34, .node [])]
theorem tree30701 : Closed state30701 := by
  apply closeTree state30701 [state30690] cert30701
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree30690
  · decide
def state30753 := stateFrom [29, 26, 2, 5, 0] 5505040680 9210694212
def cert30753 : SearchTree := .node [(34, .node [(27, .node [(11, .node []), (22, .node [])])])]
theorem tree30753 : Closed state30753 := by
  apply closeTree state30753 [] cert30753
  · simp
  · decide
def state30755 := stateFrom [34, 26, 2, 5, 0] 5505040680 26390563398
def cert30755 : SearchTree := .node []
theorem tree30755 : Closed state30755 := by
  apply closeTree state30755 [] cert30755
  · simp
  · decide
def state30756 := stateFrom [26, 2, 5, 0] 5370822696 8673823236
def cert30756 : SearchTree := .node [(7, .hole 0), (12, .node []), (16, .node []), (18, .node [(34, .node [(27, .node [(11, .node [])])])]), (23, .node []), (29, .hole 1), (31, .node []), (34, .hole 2)]
theorem tree30756 : Closed state30756 := by
  apply closeTree state30756 [state30701, state30753, state30755] cert30756
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree30701
    · exact tree30753
    · exact tree30755
  · decide
def state30786 := stateFrom [27, 2, 5, 0] 5372911656 8757708036
def cert30786 : SearchTree := .node [(7, .node []), (15, .node []), (20, .node []), (24, .node []), (34, .node [])]
theorem tree30786 : Closed state30786 := by
  apply closeTree state30786 [] cert30786
  · simp
  · decide
def state30825 := stateFrom [28, 2, 5, 0] 5377101864 8925479556
def cert30825 : SearchTree := .node [(7, .node []), (15, .node []), (16, .node []), (25, .node []), (31, .node []), (33, .node [])]
theorem tree30825 : Closed state30825 := by
  apply closeTree state30825 [] cert30825
  · simp
  · decide
def state30864 := stateFrom [27, 3, 18, 13, 29, 2, 5, 0] 5386078248 26549348166
def cert30864 : SearchTree := .node [(33, .node [])]
theorem tree30864 : Closed state30864 := by
  apply closeTree state30864 [] cert30864
  · simp
  · decide
def state30867 := stateFrom [3, 18, 13, 29, 2, 5, 0] 5386078248 26547234630
def cert30867 : SearchTree := .node [(6, .node [(14, .node []), (27, .node [])]), (14, .node [(22, .node []), (27, .node [])]), (22, .node []), (27, .hole 0), (33, .node [])]
theorem tree30867 : Closed state30867 := by
  apply closeTree state30867 [state30864] cert30867
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree30864
  · decide
def state30886 := stateFrom [27, 11, 18, 13, 29, 2, 5, 0] 5386078248 9636833220
def cert30886 : SearchTree := .node []
theorem tree30886 : Closed state30886 := by
  apply closeTree state30886 [] cert30886
  · simp
  · decide
def state30888 := stateFrom [11, 18, 13, 29, 2, 5, 0] 5386078248 9601164228
def cert30888 : SearchTree := .node [(6, .node [(14, .node []), (27, .node [])]), (14, .node [(22, .node []), (27, .node [])]), (22, .node []), (25, .node []), (27, .hole 0)]
theorem tree30888 : Closed state30888 := by
  apply closeTree state30888 [state30886] cert30888
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree30886
  · decide
def state30918 := stateFrom [27, 30, 18, 13, 29, 2, 5, 0] 5386078248 26825095110
def cert30918 : SearchTree := .node []
theorem tree30918 : Closed state30918 := by
  apply closeTree state30918 [] cert30918
  · simp
  · decide
def state30920 := stateFrom [30, 18, 13, 29, 2, 5, 0] 5386078248 26755872198
def cert30920 : SearchTree := .node [(6, .node [(14, .node []), (27, .node [(22, .node [])])]), (9, .node []), (14, .node [(27, .node [])]), (25, .node []), (27, .hole 0)]
theorem tree30920 : Closed state30920 := by
  apply closeTree state30920 [state30918] cert30920
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree30918
  · decide
def state30922 := stateFrom [18, 13, 29, 2, 5, 0] 5386078248 9265619268
def cert30922 : SearchTree := .node [(3, .hole 0), (11, .hole 1), (19, .node [(4, .node []), (14, .node [(22, .node [])]), (22, .node []), (31, .node [])]), (30, .hole 2)]
theorem tree30922 : Closed state30922 := by
  apply closeTree state30922 [state30867, state30888, state30920] cert30922
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree30867
    · exact tree30888
    · exact tree30920
  · decide
def state30941 := stateFrom [13, 29, 2, 5, 0] 5386078248 9265226052
def cert30941 : SearchTree := .node [(18, .hole 0), (34, .node [(11, .node [])])]
theorem tree30941 : Closed state30941 := by
  apply closeTree state30941 [state30922] cert30941
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree30922
  · decide
def state30970 := stateFrom [19, 34, 18, 29, 2, 5, 0] 5386078248 26482238790
def cert30970 : SearchTree := .node [(14, .node []), (22, .node [])]
theorem tree30970 : Closed state30970 := by
  apply closeTree state30970 [] cert30970
  · simp
  · decide
def state30981 := stateFrom [30, 34, 18, 29, 2, 5, 0] 5386078248 28903355862
def cert30981 : SearchTree := .node [(14, .node []), (27, .node [])]
theorem tree30981 : Closed state30981 := by
  apply closeTree state30981 [] cert30981
  · simp
  · decide
def state30982 := stateFrom [34, 18, 29, 2, 5, 0] 5386078248 26445488454
def cert30982 : SearchTree := .node [(3, .node [(22, .node []), (27, .node [])]), (11, .node [(6, .node [(27, .node [])]), (22, .node []), (27, .node [])]), (19, .hole 0), (30, .hole 1)]
theorem tree30982 : Closed state30982 := by
  apply closeTree state30982 [state30970, state30981] cert30982
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree30970
    · exact tree30981
  · decide
def state30983 := stateFrom [18, 29, 2, 5, 0] 5386078248 9265619268
def cert30983 : SearchTree := .node [(34, .hole 0)]
theorem tree30983 : Closed state30983 := by
  apply closeTree state30983 [state30982] cert30983
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree30982
  · decide
def state30992 := stateFrom [29, 2, 5, 0] 5385488424 9261023556
def cert30992 : SearchTree := .node [(7, .node [(26, .node [(19, .node [])])]), (13, .hole 0), (18, .hole 1), (26, .node []), (33, .node []), (34, .node [])]
theorem tree30992 : Closed state30992 := by
  apply closeTree state30992 [state30941, state30983] cert30992
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree30941
    · exact tree30983
  · decide
end E34C.Sorted35

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state31031 := stateFrom [31, 2, 5, 0] 5435818536 11274289236
def cert31031 : SearchTree := .node [(7, .node []), (11, .node []), (16, .node []), (17, .node []), (22, .node []), (28, .node []), (34, .node [])]
theorem tree31031 : Closed state31031 := by
  apply closeTree state31031 [] cert31031
  · simp
  · decide
def state31062 := stateFrom [33, 2, 5, 0] 5637144744 10737418260
def cert31062 : SearchTree := .node [(9, .node []), (14, .node []), (23, .node []), (26, .node [])]
theorem tree31062 : Closed state31062 := by
  apply closeTree state31062 [] cert31062
  · simp
  · decide
def state31063 := stateFrom [2, 5, 0] 5368709160 8589934596
def cert31063 : SearchTree := .node [(4, .hole 0), (6, .node [(7, .node []), (9, .node []), (11, .node [])]), (8, .hole 1), (9, .hole 2), (10, .hole 3), (11, .hole 4), (12, .hole 5), (13, .hole 6), (14, .hole 7), (15, .hole 8), (16, .hole 9), (17, .hole 10), (18, .hole 11), (19, .hole 12), (22, .hole 13), (23, .hole 14), (24, .hole 15), (25, .hole 16), (26, .hole 17), (27, .hole 18), (28, .hole 19), (29, .hole 20), (31, .hole 21), (33, .hole 22)]
theorem tree31063 : Closed state31063 := by
  apply closeTree state31063 [state29648, state29853, state29895, state30081, state30119, state30154, state30213, state30245, state30317, state30351, state30380, state30423, state30473, state30502, state30540, state30575, state30647, state30756, state30786, state30825, state30992, state31031, state31062] cert31063
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree29648
    · exact tree29853
    · exact tree29895
    · exact tree30081
    · exact tree30119
    · exact tree30154
    · exact tree30213
    · exact tree30245
    · exact tree30317
    · exact tree30351
    · exact tree30380
    · exact tree30423
    · exact tree30473
    · exact tree30502
    · exact tree30540
    · exact tree30575
    · exact tree30647
    · exact tree30756
    · exact tree30786
    · exact tree30825
    · exact tree30992
    · exact tree31031
    · exact tree31062
  · decide
def state31129 := stateFrom [28, 6, 3, 5, 0] 26881303590 5108666568
def cert31129 : SearchTree := .node []
theorem tree31129 : Closed state31129 := by
  apply closeTree state31129 [] cert31129
  · simp
  · decide
def state31131 := stateFrom [31, 6, 3, 5, 0] 27145536678 7046431320
def cert31131 : SearchTree := .node []
theorem tree31131 : Closed state31131 := by
  apply closeTree state31131 [] cert31131
  · simp
  · decide
def state31132 := stateFrom [6, 3, 5, 0] 26843545638 4831838280
def cert31132 : SearchTree := .node [(8, .node [(13, .node [])]), (11, .node []), (13, .node []), (20, .node []), (21, .node []), (22, .node []), (24, .node []), (28, .hole 0), (31, .hole 1)]
theorem tree31132 : Closed state31132 := by
  apply closeTree state31132 [state31129, state31131] cert31132
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree31129
    · exact tree31131
  · decide
def state31186 := stateFrom [30, 9, 8, 7, 3, 5, 0] 27380416614 6960478104
def cert31186 : SearchTree := .node [(24, .node [(31, .node [])]), (25, .node []), (28, .node [(31, .node [])]), (31, .node [])]
theorem tree31186 : Closed state31186 := by
  apply closeTree state31186 [] cert31186
  · simp
  · decide
def state31187 := stateFrom [9, 8, 7, 3, 5, 0] 27380416614 6912213912
def cert31187 : SearchTree := .node [(29, .node [(27, .node [(31, .node [])]), (28, .node [(31, .node [])]), (31, .node [])]), (30, .hole 0)]
theorem tree31187 : Closed state31187 := by
  apply closeTree state31187 [state31186] cert31187
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree31186
  · decide
def state31204 := stateFrom [8, 7, 3, 5, 0] 26843545638 6845104536
def cert31204 : SearchTree := .node [(9, .hole 0), (13, .node [])]
theorem tree31204 : Closed state31204 := by
  apply closeTree state31204 [state31187] cert31204
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree31187
  · decide
def state31257 := stateFrom [16, 7, 3, 5, 0] 9734988324 6728255640
def cert31257 : SearchTree := .node [(29, .node [(13, .node []), (22, .node [])])]
theorem tree31257 : Closed state31257 := by
  apply closeTree state31257 [] cert31257
  · simp
  · decide
def state31264 := stateFrom [17, 7, 3, 5, 0] 9699345444 6719672472
def cert31264 : SearchTree := .node []
theorem tree31264 : Closed state31264 := by
  apply closeTree state31264 [] cert31264
  · simp
  · decide
def state31270 := stateFrom [18, 7, 3, 5, 0] 9681537060 6715482264
def cert31270 : SearchTree := .node []
theorem tree31270 : Closed state31270 := by
  apply closeTree state31270 [] cert31270
  · simp
  · decide
def state31296 := stateFrom [17, 25, 20, 7, 3, 5, 0] 9668272164 6890247576
def cert31296 : SearchTree := .node [(4, .node []), (19, .node [(34, .node [(32, .node [])])]), (34, .node [])]
theorem tree31296 : Closed state31296 := by
  apply closeTree state31296 [] cert31296
  · simp
  · decide
def state31299 := stateFrom [25, 20, 7, 3, 5, 0] 9668272164 6745523352
def cert31299 : SearchTree := .node [(13, .node [(11, .node [(26, .node [(28, .node [])]), (31, .node [])]), (26, .node []), (31, .node [])]), (17, .hole 0)]
theorem tree31299 : Closed state31299 := by
  apply closeTree state31299 [state31296] cert31299
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree31296
  · decide
def state31304 := stateFrom [20, 7, 3, 5, 0] 9668272164 6711967896
def cert31304 : SearchTree := .node [(25, .hole 0)]
theorem tree31304 : Closed state31304 := by
  apply closeTree state31304 [state31299] cert31304
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree31299
  · decide
def state31309 := stateFrom [22, 7, 3, 5, 0] 9665347620 6715482264
def cert31309 : SearchTree := .node []
theorem tree31309 : Closed state31309 := by
  apply closeTree state31309 [] cert31309
  · simp
  · decide
def state31312 := stateFrom [23, 7, 3, 5, 0] 9665347620 6719672472
def cert31312 : SearchTree := .node []
theorem tree31312 : Closed state31312 := by
  apply closeTree state31312 [] cert31312
  · simp
  · decide
def state31315 := stateFrom [24, 7, 3, 5, 0] 9666183204 6728255640
def cert31315 : SearchTree := .node []
theorem tree31315 : Closed state31315 := by
  apply closeTree state31315 [] cert31315
  · simp
  · decide
def state31317 := stateFrom [25, 7, 3, 5, 0] 9668272164 6745523352
def cert31317 : SearchTree := .node []
theorem tree31317 : Closed state31317 := by
  apply closeTree state31317 [] cert31317
  · simp
  · decide
def state31320 := stateFrom [26, 7, 3, 5, 0] 9672658980 6780109464
def cert31320 : SearchTree := .node []
theorem tree31320 : Closed state31320 := by
  apply closeTree state31320 [] cert31320
  · simp
  · decide
def state31323 := stateFrom [27, 7, 3, 5, 0] 9681537060 6849307032
def cert31323 : SearchTree := .node []
theorem tree31323 : Closed state31323 := by
  apply closeTree state31323 [] cert31323
  · simp
  · decide
def state31325 := stateFrom [28, 7, 3, 5, 0] 9699345444 6719279256
def cert31325 : SearchTree := .node []
theorem tree31325 : Closed state31325 := by
  apply closeTree state31325 [] cert31325
  · simp
  · decide
def state31326 := stateFrom [29, 7, 3, 5, 0] 9734988324 7264536792
def cert31326 : SearchTree := .node []
theorem tree31326 : Closed state31326 := by
  apply closeTree state31326 [] cert31326
  · simp
  · decide
def state31327 := stateFrom [32, 7, 3, 5, 0] 10234102884 6845104536
def cert31327 : SearchTree := .node []
theorem tree31327 : Closed state31327 := by
  apply closeTree state31327 [] cert31327
  · simp
  · decide
def state31328 := stateFrom [7, 3, 5, 0] 9663676452 6710886552
def cert31328 : SearchTree := .node [(1, .node [(9, .node [(29, .node [(23, .node [])])])]), (8, .hole 0), (9, .node []), (12, .node []), (13, .node []), (15, .node []), (16, .hole 1), (17, .hole 2), (18, .hole 3), (20, .hole 4), (22, .hole 5), (23, .hole 6), (24, .hole 7), (25, .hole 8), (26, .hole 9), (27, .hole 10), (28, .hole 11), (29, .hole 12), (32, .hole 13)]
theorem tree31328 : Closed state31328 := by
  apply closeTree state31328 [state31204, state31257, state31264, state31270, state31304, state31309, state31312, state31315, state31317, state31320, state31323, state31325, state31326, state31327] cert31328
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree31204
    · exact tree31257
    · exact tree31264
    · exact tree31270
    · exact tree31304
    · exact tree31309
    · exact tree31312
    · exact tree31315
    · exact tree31317
    · exact tree31320
    · exact tree31323
    · exact tree31325
    · exact tree31326
    · exact tree31327
  · decide
def state31404 := stateFrom [9, 8, 10, 3, 5, 0] 27380416614 6945769368
def cert31404 : SearchTree := .node [(29, .node [(28, .node [(31, .node [])]), (31, .node [])]), (30, .node [(28, .node [(31, .node [])]), (31, .node [])])]
theorem tree31404 : Closed state31404 := by
  apply closeTree state31404 [] cert31404
  · simp
  · decide
def state31432 := stateFrom [26, 12, 8, 10, 3, 5, 0] 11878269492 4742665608
def cert31432 : SearchTree := .node [(22, .node []), (24, .node []), (28, .node [])]
theorem tree31432 : Closed state31432 := by
  apply closeTree state31432 [] cert31432
  · simp
  · decide
def state31440 := stateFrom [30, 12, 8, 10, 3, 5, 0] 11878269492 4745246088
def cert31440 : SearchTree := .node [(25, .node []), (28, .node []), (32, .node [])]
theorem tree31440 : Closed state31440 := by
  apply closeTree state31440 [] cert31440
  · simp
  · decide
def state31441 := stateFrom [12, 8, 10, 3, 5, 0] 11878269492 4739569032
def cert31441 : SearchTree := .node [(2, .node [(11, .node [(32, .node [])]), (28, .node []), (32, .node [])]), (26, .hole 0), (30, .hole 1)]
theorem tree31441 : Closed state31441 := by
  apply closeTree state31441 [state31432, state31440] cert31441
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree31432
    · exact tree31440
  · decide
def state31473 := stateFrom [8, 10, 3, 5, 0] 9663676452 4731176328
def cert31473 : SearchTree := .node [(9, .hole 0), (12, .hole 1), (23, .node [(2, .node [(17, .node [])]), (22, .node [(17, .node [])])])]
theorem tree31473 : Closed state31473 := by
  apply closeTree state31473 [state31404, state31441] cert31473
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree31404
    · exact tree31441
  · decide
def state31526 := stateFrom [23, 10, 3, 5, 0] 9668960292 4605744264
def cert31526 : SearchTree := .node []
theorem tree31526 : Closed state31526 := by
  apply closeTree state31526 [] cert31526
  · simp
  · decide
def state31527 := stateFrom [24, 10, 3, 5, 0] 9665789988 4614327432
def cert31527 : SearchTree := .node []
theorem tree31527 : Closed state31527 := by
  apply closeTree state31527 [] cert31527
  · simp
  · decide
def state31531 := stateFrom [26, 10, 3, 5, 0] 9672658980 4666181256
def cert31531 : SearchTree := .node []
theorem tree31531 : Closed state31531 := by
  apply closeTree state31531 [] cert31531
  · simp
  · decide
def state31533 := stateFrom [29, 10, 3, 5, 0] 9731375652 5150608584
def cert31533 : SearchTree := .node []
theorem tree31533 : Closed state31533 := by
  apply closeTree state31533 [] cert31533
  · simp
  · decide
def state31535 := stateFrom [34, 10, 3, 5, 0] 11827939380 22313698506
def cert31535 : SearchTree := .node []
theorem tree31535 : Closed state31535 := by
  apply closeTree state31535 [] cert31535
  · simp
  · decide
def state31536 := stateFrom [10, 3, 5, 0] 9663676452 4596958344
def cert31536 : SearchTree := .node [(1, .node []), (8, .hole 0), (9, .node []), (11, .node []), (12, .node []), (14, .node []), (15, .node []), (18, .node []), (22, .node []), (23, .hole 1), (24, .hole 2), (26, .hole 3), (29, .hole 4), (34, .hole 5)]
theorem tree31536 : Closed state31536 := by
  apply closeTree state31536 [state31473, state31526, state31527, state31531, state31533, state31535] cert31536
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree31473
    · exact tree31526
    · exact tree31527
    · exact tree31531
    · exact tree31533
    · exact tree31535
  · decide
end E34C.Sorted35
