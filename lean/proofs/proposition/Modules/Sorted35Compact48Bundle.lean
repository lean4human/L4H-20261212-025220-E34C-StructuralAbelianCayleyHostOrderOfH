import Sorted35Compact46Bundle

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state27192 := stateFrom [32, 26, 1, 0] 19360908306 4898947656
def cert27192 : SearchTree := .node [(7, .node []), (21, .node []), (22, .hole 0), (24, .node []), (27, .node [(28, .node [])]), (28, .hole 1), (30, .node []), (33, .node [])]
theorem tree27192 : Closed state27192 := by
  apply closeTree state27192 [state27147, state27189] cert27192
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree27147
    · exact tree27189
  · decide
def state27268 := stateFrom [29, 33, 26, 1, 0] 23655875610 9462350532
def cert27268 : SearchTree := .node [(30, .node [(3, .node [(6, .node []), (7, .node [])]), (10, .node [(6, .node []), (7, .node []), (9, .node [])])])]
theorem tree27268 : Closed state27268 := by
  apply closeTree state27268 [] cert27268
  · simp
  · decide
def state27270 := stateFrom [33, 26, 1, 0] 21508391946 8925479556
def cert27270 : SearchTree := .node [(8, .node []), (12, .node []), (16, .node []), (20, .node []), (23, .node []), (27, .node []), (29, .hole 0), (30, .node [])]
theorem tree27270 : Closed state27270 := by
  apply closeTree state27270 [state27268] cert27270
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree27268
  · decide
def state27271 := stateFrom [26, 1, 0] 17213424642 67109376
def cert27271 : SearchTree := .node [(28, .node [(3, .node []), (16, .node []), (18, .node []), (20, .node []), (29, .node [])]), (29, .hole 0), (30, .hole 1), (32, .hole 2), (33, .hole 3)]
theorem tree27271 : Closed state27271 := by
  apply closeTree state27271 [state27051, state27089, state27192, state27270] cert27271
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree27051
    · exact tree27089
    · exact tree27192
    · exact tree27270
  · decide
def state27324 := stateFrom [30, 27, 1, 0] 17783849538 5502927144
def cert27324 : SearchTree := .node [(4, .node []), (18, .node []), (21, .node []), (28, .node [])]
theorem tree27324 : Closed state27324 := by
  apply closeTree state27324 [] cert27324
  · simp
  · decide
def state27400 := stateFrom [25, 32, 22, 31, 27, 1, 0] 18354275874 15995005404
def cert27400 : SearchTree := .node [(15, .node []), (16, .node [(20, .node [])]), (20, .node [])]
theorem tree27400 : Closed state27400 := by
  apply closeTree state27400 [] cert27400
  · simp
  · decide
def state27403 := stateFrom [32, 22, 31, 27, 1, 0] 18354275874 6582984984
def cert27403 : SearchTree := .node [(9, .node [(4, .node [(8, .node [(3, .node [])])]), (8, .node []), (14, .node [])]), (25, .hole 0)]
theorem tree27403 : Closed state27403 := by
  apply closeTree state27403 [state27400] cert27403
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree27400
  · decide
def state27404 := stateFrom [22, 31, 27, 1, 0] 18320720418 2288017680
def cert27404 : SearchTree := .node [(32, .hole 0)]
theorem tree27404 : Closed state27404 := by
  apply closeTree state27404 [state27403] cert27404
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree27403
  · decide
def state27418 := stateFrom [32, 31, 27, 1, 0] 18320720418 6576668952
def cert27418 : SearchTree := .node []
theorem tree27418 : Closed state27418 := by
  apply closeTree state27418 [] cert27418
  · simp
  · decide
def state27419 := stateFrom [31, 27, 1, 0] 18320720418 2281701648
def cert27419 : SearchTree := .node [(11, .node []), (13, .node []), (18, .node [(32, .node [])]), (21, .node []), (22, .hole 0), (28, .node [(29, .node [])]), (29, .node []), (32, .hole 1)]
theorem tree27419 : Closed state27419 := by
  apply closeTree state27419 [state27404, state27418] cert27419
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree27404
    · exact tree27418
  · decide
def state27451 := stateFrom [32, 27, 1, 0] 19394462226 5502927144
def cert27451 : SearchTree := .node [(6, .node []), (18, .node []), (23, .node []), (25, .node []), (28, .node []), (33, .node [])]
theorem tree27451 : Closed state27451 := by
  apply closeTree state27451 [] cert27451
  · simp
  · decide
def state27496 := stateFrom [33, 27, 1, 0] 21541945866 9261023556
def cert27496 : SearchTree := .node [(7, .node []), (8, .node []), (13, .node []), (15, .node []), (18, .node []), (24, .node []), (28, .node []), (30, .node [])]
theorem tree27496 : Closed state27496 := by
  apply closeTree state27496 [] cert27496
  · simp
  · decide
def state27497 := stateFrom [27, 1, 0] 17246978562 134217984
def cert27497 : SearchTree := .node [(29, .node [(3, .node []), (11, .node []), (18, .node []), (20, .node []), (22, .node []), (30, .node [])]), (30, .hole 0), (31, .hole 1), (32, .hole 2), (33, .hole 3)]
theorem tree27497 : Closed state27497 := by
  apply closeTree state27497 [state27324, state27419, state27451, state27496] cert27497
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree27324
    · exact tree27419
    · exact tree27451
    · exact tree27496
  · decide
def state27562 := stateFrom [31, 28, 1, 0] 18387829026 6710886552
def cert27562 : SearchTree := .node [(4, .node []), (12, .node []), (23, .node []), (26, .node []), (29, .node [])]
theorem tree27562 : Closed state27562 := by
  apply closeTree state27562 [] cert27562
  · simp
  · decide
def state27609 := stateFrom [25, 33, 28, 1, 0] 21609054474 9982446756
def cert27609 : SearchTree := .node [(29, .node [(3, .node [(7, .node [])]), (8, .node [(7, .node []), (12, .node []), (16, .node [])])])]
theorem tree27609 : Closed state27609 := by
  apply closeTree state27609 [] cert27609
  · simp
  · decide
def state27611 := stateFrom [33, 28, 1, 0] 21609054474 9932112036
def cert27611 : SearchTree := .node [(6, .node []), (13, .node []), (25, .hole 0), (29, .node [])]
theorem tree27611 : Closed state27611 := by
  apply closeTree state27611 [state27609] cert27611
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree27609
  · decide
def state27612 := stateFrom [28, 1, 0] 17314087170 268435584
def cert27612 : SearchTree := .node [(30, .node [(3, .node []), (11, .node []), (12, .node []), (20, .node []), (22, .node []), (24, .node []), (31, .node [])]), (31, .hole 0), (33, .hole 1)]
theorem tree27612 : Closed state27612 := by
  apply closeTree state27612 [state27562, state27611] cert27612
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree27562
    · exact tree27611
  · decide
def state27731 := stateFrom [27, 33, 25, 32, 29, 1, 0] 19730006418 14612958828
def cert27731 : SearchTree := .node [(19, .node []), (20, .node [(23, .node [(16, .node [])])]), (23, .node [])]
theorem tree27731 : Closed state27731 := by
  apply closeTree state27731 [] cert27731
  · simp
  · decide
def state27732 := stateFrom [33, 25, 32, 29, 1, 0] 19730006418 13472107596
def cert27732 : SearchTree := .node [(7, .node [(3, .node [(14, .node [(10, .node [])])]), (11, .node []), (14, .node []), (15, .node [])]), (27, .hole 0)]
theorem tree27732 : Closed state27732 := by
  apply closeTree state27732 [state27731] cert27732
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree27731
  · decide
def state27733 := stateFrom [25, 32, 29, 1, 0] 19595788434 4882173000
def cert27733 : SearchTree := .node [(27, .node []), (33, .hole 0)]
theorem tree27733 : Closed state27733 := by
  apply closeTree state27733 [state27732] cert27733
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree27732
  · decide
def state27735 := stateFrom [30, 32, 29, 1, 0] 28185723030 5905580136
def cert27735 : SearchTree := .node []
theorem tree27735 : Closed state27735 := by
  apply closeTree state27735 [] cert27735
  · simp
  · decide
end E34C.Sorted35

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state27736 := stateFrom [33, 32, 29, 1, 0] 19595788434 13421772876
def cert27736 : SearchTree := .node []
theorem tree27736 : Closed state27736 := by
  apply closeTree state27736 [] cert27736
  · simp
  · decide
def state27737 := stateFrom [32, 29, 1, 0] 19595788434 4831838280
def cert27737 : SearchTree := .node [(11, .node [(25, .node [])]), (13, .node []), (18, .node []), (22, .node [(33, .node [])]), (24, .node []), (25, .hole 0), (27, .node []), (30, .hole 1), (33, .hole 2)]
theorem tree27737 : Closed state27737 := by
  apply closeTree state27737 [state27733, state27735, state27736] cert27737
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree27733
    · exact tree27735
    · exact tree27736
  · decide
def state27770 := stateFrom [33, 29, 1, 0] 21743272074 11274289236
def cert27770 : SearchTree := .node [(5, .node []), (12, .node []), (22, .node []), (26, .node []), (30, .node [])]
theorem tree27770 : Closed state27770 := by
  apply closeTree state27770 [] cert27770
  · simp
  · decide
def state27771 := stateFrom [29, 1, 0] 17448304770 536870976
def cert27771 : SearchTree := .node [(31, .node [(3, .node []), (22, .node []), (24, .node []), (26, .node [])]), (32, .hole 0), (33, .hole 1)]
theorem tree27771 : Closed state27771 := by
  apply closeTree state27771 [state27737, state27770] cert27771
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree27737
    · exact tree27770
  · decide
def state27847 := stateFrom [31, 1, 0] 18253611042 2147483664
def cert27847 : SearchTree := .node [(33, .node [(13, .node []), (14, .node [(15, .node [])]), (15, .node []), (25, .node []), (26, .node []), (28, .node [])])]
theorem tree27847 : Closed state27847 := by
  apply closeTree state27847 [] cert27847
  · simp
  · decide
def state27850 := stateFrom [1, 0] 17179869186 0
def cert27850 : SearchTree := .node [(2, .hole 0), (3, .hole 1), (4, .hole 2), (5, .hole 3), (6, .hole 4), (7, .hole 5), (8, .hole 6), (9, .hole 7), (10, .hole 8), (11, .hole 9), (12, .hole 10), (13, .hole 11), (14, .hole 12), (15, .hole 13), (16, .hole 14), (17, .hole 15), (19, .hole 16), (20, .hole 17), (21, .hole 18), (22, .hole 19), (23, .hole 20), (24, .hole 21), (25, .hole 22), (26, .hole 23), (27, .hole 24), (28, .hole 25), (29, .hole 26), (30, .node [(32, .node [(3, .node []), (24, .node []), (26, .node [])])]), (31, .hole 27), (32, .node []), (33, .node [])]
theorem tree27850 : Closed state27850 := by
  apply closeTree state27850 [state5035, state7387, state8868, state10395, state11857, state13089, state14308, state15474, state16426, state17681, state18592, state19709, state20490, state21378, state22278, state23017, state24019, state24665, state25249, state25671, state26290, state26629, state26978, state27271, state27497, state27612, state27771, state27847] cert27850
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree5035
    · exact tree7387
    · exact tree8868
    · exact tree10395
    · exact tree11857
    · exact tree13089
    · exact tree14308
    · exact tree15474
    · exact tree16426
    · exact tree17681
    · exact tree18592
    · exact tree19709
    · exact tree20490
    · exact tree21378
    · exact tree22278
    · exact tree23017
    · exact tree24019
    · exact tree24665
    · exact tree25249
    · exact tree25671
    · exact tree26290
    · exact tree26629
    · exact tree26978
    · exact tree27271
    · exact tree27497
    · exact tree27612
    · exact tree27771
    · exact tree27847
  · decide
def state27918 := stateFrom [11, 2, 1, 5, 0] 7616857656 26323454022
def cert27918 : SearchTree := .node []
theorem tree27918 : Closed state27918 := by
  apply closeTree state27918 [] cert27918
  · simp
  · decide
def state27930 := stateFrom [19, 2, 1, 5, 0] 7516586040 25772507142
def cert27930 : SearchTree := .node []
theorem tree27930 : Closed state27930 := by
  apply closeTree state27930 [] cert27930
  · simp
  · decide
def state27939 := stateFrom [29, 2, 1, 5, 0] 7918846392 26323454022
def cert27939 : SearchTree := .node []
theorem tree27939 : Closed state27939 := by
  apply closeTree state27939 [] cert27939
  · simp
  · decide
def state27940 := stateFrom [33, 2, 1, 5, 0] 7516192824 26038239366
def cert27940 : SearchTree := .node []
theorem tree27940 : Closed state27940 := by
  apply closeTree state27940 [] cert27940
  · simp
  · decide
def state27941 := stateFrom [2, 1, 5, 0] 7516192824 25769803782
def cert27941 : SearchTree := .node [(6, .node [(33, .node [(27, .node [(19, .node []), (22, .node []), (24, .node [])])])]), (7, .node [(33, .node [])]), (11, .hole 0), (19, .hole 1), (29, .hole 2), (33, .hole 3)]
theorem tree27941 : Closed state27941 := by
  apply closeTree state27941 [state27918, state27930, state27939, state27940] cert27941
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree27918
    · exact tree27930
    · exact tree27939
    · exact tree27940
  · decide
def state28032 := stateFrom [8, 1, 5, 0] 7516192824 17582522754
def cert28032 : SearchTree := .node [(6, .node [(11, .node [])]), (11, .node []), (12, .node []), (13, .node []), (33, .node []), (34, .node [])]
theorem tree28032 : Closed state28032 := by
  apply closeTree state28032 [] cert28032
  · simp
  · decide
def state28088 := stateFrom [13, 9, 1, 5, 0] 3229618224 17385399042
def cert28088 : SearchTree := .node [(32, .node [(12, .node []), (23, .node [(11, .node [])])])]
theorem tree28088 : Closed state28088 := by
  apply closeTree state28088 [] cert28088
  · simp
  · decide
def state28120 := stateFrom [15, 9, 1, 5, 0] 3760210032 17415833346
def cert28120 : SearchTree := .node []
theorem tree28120 : Closed state28120 := by
  apply closeTree state28120 [] cert28120
  · simp
  · decide
def state28127 := stateFrom [16, 9, 1, 5, 0] 3490742448 17398565634
def cert28127 : SearchTree := .node []
theorem tree28127 : Closed state28127 := by
  apply closeTree state28127 [] cert28127
  · simp
  · decide
def state28134 := stateFrom [19, 9, 1, 5, 0] 3255174192 17383899906
def cert28134 : SearchTree := .node []
theorem tree28134 : Closed state28134 := by
  apply closeTree state28134 [] cert28134
  · simp
  · decide
def state28158 := stateFrom [20, 9, 1, 5, 0] 3238594608 17382277890
def cert28158 : SearchTree := .node [(25, .node [(11, .node [(22, .node []), (27, .node [])]), (19, .node [(8, .node [])])])]
theorem tree28158 : Closed state28158 := by
  apply closeTree state28158 [] cert28158
  · simp
  · decide
def state28164 := stateFrom [21, 9, 1, 5, 0] 3230699568 17383899906
def cert28164 : SearchTree := .node []
theorem tree28164 : Closed state28164 := by
  apply closeTree state28164 [] cert28164
  · simp
  · decide
def state28168 := stateFrom [23, 9, 1, 5, 0] 3227541552 17389982466
def cert28168 : SearchTree := .node []
theorem tree28168 : Closed state28168 := by
  apply closeTree state28168 [] cert28168
  · simp
  · decide
def state28172 := stateFrom [24, 9, 1, 5, 0] 3230699568 17398565634
def cert28172 : SearchTree := .node []
theorem tree28172 : Closed state28172 := by
  apply closeTree state28172 [] cert28172
  · simp
  · decide
def state28174 := stateFrom [25, 9, 1, 5, 0] 3238594608 17415833346
def cert28174 : SearchTree := .node []
theorem tree28174 : Closed state28174 := by
  apply closeTree state28174 [] cert28174
  · simp
  · decide
def state28177 := stateFrom [26, 9, 1, 5, 0] 3255174192 17383310082
def cert28177 : SearchTree := .node []
theorem tree28177 : Closed state28177 := by
  apply closeTree state28177 [] cert28177
  · simp
  · decide
def state28179 := stateFrom [29, 9, 1, 5, 0] 3490742448 17934846786
def cert28179 : SearchTree := .node []
theorem tree28179 : Closed state28179 := by
  apply closeTree state28179 [] cert28179
  · simp
  · decide
def state28181 := stateFrom [32, 9, 1, 5, 0] 3229618224 21676163850
def cert28181 : SearchTree := .node []
theorem tree28181 : Closed state28181 := by
  apply closeTree state28181 [] cert28181
  · simp
  · decide
def state28182 := stateFrom [33, 9, 1, 5, 0] 7532972088 26239566726
def cert28182 : SearchTree := .node []
theorem tree28182 : Closed state28182 := by
  apply closeTree state28182 [] cert28182
  · simp
  · decide
def state28183 := stateFrom [34, 9, 1, 5, 0] 11844715572 17918067522
def cert28183 : SearchTree := .node []
theorem tree28183 : Closed state28183 := by
  apply closeTree state28183 [] cert28183
  · simp
  · decide
def state28184 := stateFrom [9, 1, 5, 0] 3221225520 17381196546
def cert28184 : SearchTree := .node [(6, .node [(11, .node [])]), (11, .node []), (12, .node []), (13, .hole 0), (14, .node [(19, .node [(17, .node [])]), (32, .node [])]), (15, .hole 1), (16, .hole 2), (19, .hole 3), (20, .hole 4), (21, .hole 5), (23, .hole 6), (24, .hole 7), (25, .hole 8), (26, .hole 9), (29, .hole 10), (32, .hole 11), (33, .hole 12), (34, .hole 13)]
theorem tree28184 : Closed state28184 := by
  apply closeTree state28184 [state28088, state28120, state28127, state28134, state28158, state28164, state28168, state28172, state28174, state28177, state28179, state28181, state28182, state28183] cert28184
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree28088
    · exact tree28120
    · exact tree28127
    · exact tree28134
    · exact tree28158
    · exact tree28164
    · exact tree28168
    · exact tree28172
    · exact tree28174
    · exact tree28177
    · exact tree28179
    · exact tree28181
    · exact tree28182
    · exact tree28183
  · decide
def state28238 := stateFrom [17, 14, 6, 10, 1, 5, 0] 3360039216 22408683210
def cert28238 : SearchTree := .node []
theorem tree28238 : Closed state28238 := by
  apply closeTree state28238 [] cert28238
  · simp
  · decide
def state28253 := stateFrom [30, 14, 6, 10, 1, 5, 0] 3359646000 17837968962
def cert28253 : SearchTree := .node [(3, .node []), (17, .node [(26, .node [])]), (26, .node [])]
theorem tree28253 : Closed state28253 := by
  apply closeTree state28253 [] cert28253
  · simp
  · decide
def state28254 := stateFrom [14, 6, 10, 1, 5, 0] 3359646000 17819518530
def cert28254 : SearchTree := .node [(4, .node [(12, .node []), (17, .node [(26, .node [])]), (26, .node [])]), (8, .node [(3, .node []), (16, .node [])]), (17, .hole 0), (30, .hole 1)]
theorem tree28254 : Closed state28254 := by
  apply closeTree state28254 [state28238, state28253] cert28254
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree28238
    · exact tree28253
  · decide
def state28279 := stateFrom [24, 21, 6, 10, 1, 5, 0] 3239086128 22123861578
def cert28279 : SearchTree := .node [(13, .node []), (19, .node [(28, .node [])]), (28, .node [])]
theorem tree28279 : Closed state28279 := by
  apply closeTree state28279 [] cert28279
  · simp
  · decide
def state28282 := stateFrom [21, 6, 10, 1, 5, 0] 3239086128 17820108354
def cert28282 : SearchTree := .node [(4, .node [(8, .node []), (19, .node [(28, .node [])]), (28, .node [])]), (24, .hole 0)]
theorem tree28282 : Closed state28282 := by
  apply closeTree state28282 [state28279] cert28282
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree28279
  · decide
def state28295 := stateFrom [6, 10, 1, 5, 0] 3221225520 17817404994
def cert28295 : SearchTree := .node [(8, .node [(28, .node [(26, .node [])]), (30, .node [])]), (14, .hole 0), (21, .hole 1), (28, .node [])]
theorem tree28295 : Closed state28295 := by
  apply closeTree state28295 [state28254, state28282] cert28295
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree28254
    · exact tree28282
  · decide
def state28350 := stateFrom [13, 32, 14, 10, 1, 5, 0] 3225821232 21720815370
def cert28350 : SearchTree := .node [(8, .node []), (26, .node [])]
theorem tree28350 : Closed state28350 := by
  apply closeTree state28350 [] cert28350
  · simp
  · decide
end E34C.Sorted35
