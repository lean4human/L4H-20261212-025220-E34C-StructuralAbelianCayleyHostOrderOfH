import Sorted35CompactBase

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state41 := stateFrom [32, 21, 5, 4, 2, 1, 0] 21475819530 12233787828
def cert41 : SearchTree := .node [(13, .node [(15, .node [])]), (14, .node []), (15, .node []), (31, .node [])]
theorem tree41 : Closed state41 := by
  apply closeTree state41 [] cert41
  · simp
  · decide
def state42 := stateFrom [21, 5, 4, 2, 1, 0] 21475819530 11814354996
def cert42 : SearchTree := .node [(16, .node [(13, .node [(15, .node [(14, .node []), (31, .node [])])]), (15, .node [])]), (32, .hole 0)]
theorem tree42 : Closed state42 := by
  apply closeTree state42 [state41] cert42
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree41
  · decide
def state82 := stateFrom [5, 4, 2, 1, 0] 21474836490 11811160116
def cert82 : SearchTree := .node [(21, .hole 0), (22, .node [(15, .node [(14, .node []), (31, .node [])]), (32, .node [(14, .node [])])]), (23, .node [])]
theorem tree82 : Closed state82 := by
  apply closeTree state82 [state42] cert82
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree42
  · decide
def state172 := stateFrom [15, 4, 2, 1, 0] 21495818250 10740613140
def cert172 : SearchTree := .node [(26, .node [(11, .node [(10, .node [])]), (22, .node [(10, .node [])])])]
theorem tree172 : Closed state172 := by
  apply closeTree state172 [] cert172
  · simp
  · decide
def state186 := stateFrom [17, 4, 2, 1, 0] 21480120330 10738401300
def cert186 : SearchTree := .node []
theorem tree186 : Closed state186 := by
  apply closeTree state186 [] cert186
  · simp
  · decide
def state195 := stateFrom [18, 4, 2, 1, 0] 21477539850 10737811476
def cert195 : SearchTree := .node []
theorem tree195 : Closed state195 := by
  apply closeTree state195 [] cert195
  · simp
  · decide
def state201 := stateFrom [21, 4, 2, 1, 0] 21475819530 10740613140
def cert201 : SearchTree := .node []
theorem tree201 : Closed state201 := by
  apply closeTree state201 [] cert201
  · simp
  · decide
def state206 := stateFrom [22, 4, 2, 1, 0] 21476311050 10743734292
def cert206 : SearchTree := .node []
theorem tree206 : Closed state206 := by
  apply closeTree state206 [] cert206
  · simp
  · decide
def state210 := stateFrom [23, 4, 2, 1, 0] 21477539850 10750013460
def cert210 : SearchTree := .node []
theorem tree210 : Closed state210 := by
  apply closeTree state210 [] cert210
  · simp
  · decide
def state213 := stateFrom [24, 4, 2, 1, 0] 21480120330 10762590228
def cert213 : SearchTree := .node []
theorem tree213 : Closed state213 := by
  apply closeTree state213 [] cert213
  · simp
  · decide
def state215 := stateFrom [25, 4, 2, 1, 0] 21485342730 10787752980
def cert215 : SearchTree := .node []
theorem tree215 : Closed state215 := by
  apply closeTree state215 [] cert215
  · simp
  · decide
def state216 := stateFrom [26, 4, 2, 1, 0] 21495818250 10838083092
def cert216 : SearchTree := .node []
theorem tree216 : Closed state216 := by
  apply closeTree state216 [] cert216
  · simp
  · decide
def state217 := stateFrom [27, 4, 2, 1, 0] 21516784650 10938745620
def cert217 : SearchTree := .node []
theorem tree217 : Closed state217 := by
  apply closeTree state217 [] cert217
  · simp
  · decide
def state218 := stateFrom [28, 4, 2, 1, 0] 21558725130 11140071828
def cert218 : SearchTree := .node []
theorem tree218 : Closed state218 := by
  apply closeTree state218 [] cert218
  · simp
  · decide
def state219 := stateFrom [29, 4, 2, 1, 0] 21642609930 11542724820
def cert219 : SearchTree := .node []
theorem tree219 : Closed state219 := by
  apply closeTree state219 [] cert219
  · simp
  · decide
def state220 := stateFrom [30, 4, 2, 1, 0] 21810381450 12348031092
def cert220 : SearchTree := .node []
theorem tree220 : Closed state220 := by
  apply closeTree state220 [] cert220
  · simp
  · decide
def state221 := stateFrom [31, 4, 2, 1, 0] 22145925450 11811160116
def cert221 : SearchTree := .node []
theorem tree221 : Closed state221 := by
  apply closeTree state221 [] cert221
  · simp
  · decide
def state222 := stateFrom [4, 2, 1, 0] 21474836490 10737418260
def cert222 : SearchTree := .node [(5, .hole 0), (7, .node []), (9, .node []), (10, .node []), (11, .node []), (12, .node []), (13, .node []), (14, .node []), (15, .hole 1), (16, .node []), (17, .hole 2), (18, .hole 3), (21, .hole 4), (22, .hole 5), (23, .hole 6), (24, .hole 7), (25, .hole 8), (26, .hole 9), (27, .hole 10), (28, .hole 11), (29, .hole 12), (30, .hole 13), (31, .hole 14)]
theorem tree222 : Closed state222 := by
  apply closeTree state222 [state82, state172, state186, state195, state201, state206, state210, state213, state215, state216, state217, state218, state219, state220, state221] cert222
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree82
    · exact tree172
    · exact tree186
    · exact tree195
    · exact tree201
    · exact tree206
    · exact tree210
    · exact tree213
    · exact tree215
    · exact tree216
    · exact tree217
    · exact tree218
    · exact tree219
    · exact tree220
    · exact tree221
  · decide
def state265 := stateFrom [31, 23, 6, 5, 2, 1, 0] 19329859602 14742992748
def cert265 : SearchTree := .node [(13, .node []), (30, .node [])]
theorem tree265 : Closed state265 := by
  apply closeTree state265 [] cert265
  · simp
  · decide
def state271 := stateFrom [34, 23, 6, 5, 2, 1, 0] 19329859602 14793324780
def cert271 : SearchTree := .node [(13, .node []), (30, .node [])]
theorem tree271 : Closed state271 := by
  apply closeTree state271 [] cert271
  · simp
  · decide
def state272 := stateFrom [23, 6, 5, 2, 1, 0] 19329859602 14508109932
def cert272 : SearchTree := .node [(14, .node [(13, .node []), (28, .node [])]), (17, .node [(13, .node [])]), (21, .node [(25, .node [])]), (31, .hole 0), (34, .hole 1)]
theorem tree272 : Closed state272 := by
  apply closeTree state272 [state265, state271] cert272
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree265
    · exact tree271
  · decide
def state304 := stateFrom [33, 6, 5, 2, 1, 0] 19730006418 14495514732
def cert304 : SearchTree := .node [(27, .node [(19, .node []), (20, .node [])]), (31, .node [(23, .node []), (24, .node [])])]
theorem tree304 : Closed state304 := by
  apply closeTree state304 [] cert304
  · simp
  · decide
def state305 := stateFrom [6, 5, 2, 1, 0] 19327352850 14495514732
def cert305 : SearchTree := .node [(22, .node [(34, .node [(14, .node [])])]), (23, .hole 0), (33, .hole 1)]
theorem tree305 : Closed state305 := by
  apply closeTree state305 [state272, state304] cert305
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree272
    · exact tree304
  · decide
def state349 := stateFrom [31, 33, 9, 5, 2, 1, 0] 19612567698 14701044588
def cert349 : SearchTree := .node [(27, .node [])]
theorem tree349 : Closed state349 := by
  apply closeTree state349 [] cert349
  · simp
  · decide
def state350 := stateFrom [33, 9, 5, 2, 1, 0] 19612567698 14159971116
def cert350 : SearchTree := .node [(7, .node [(14, .node []), (18, .node [])]), (11, .node [(15, .node [])]), (24, .node [(17, .node []), (23, .node [])]), (31, .hole 0)]
theorem tree350 : Closed state350 := by
  apply closeTree state350 [state349] cert350
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree349
  · decide
def state351 := stateFrom [9, 5, 2, 1, 0] 19595788434 14159971116
def cert351 : SearchTree := .node [(33, .hole 0)]
theorem tree351 : Closed state351 := by
  apply closeTree state351 [state350] cert351
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree350
  · decide
def state405 := stateFrom [28, 5, 2, 1, 0] 19402854930 14361297324
def cert405 : SearchTree := .node []
theorem tree405 : Closed state405 := by
  apply closeTree state405 [] cert405
  · simp
  · decide
def state406 := stateFrom [29, 5, 2, 1, 0] 19478350098 14763950316
def cert406 : SearchTree := .node []
theorem tree406 : Closed state406 := by
  apply closeTree state406 [] cert406
  · simp
  · decide
def state407 := stateFrom [30, 5, 2, 1, 0] 19629343890 14495514732
def cert407 : SearchTree := .node []
theorem tree407 : Closed state407 := by
  apply closeTree state407 [] cert407
  · simp
  · decide
def state408 := stateFrom [33, 5, 2, 1, 0] 19595788434 13958643756
def cert408 : SearchTree := .node []
theorem tree408 : Closed state408 := by
  apply closeTree state408 [] cert408
  · simp
  · decide
def state409 := stateFrom [5, 2, 1, 0] 19327352850 13958643756
def cert409 : SearchTree := .node [(6, .hole 0), (9, .hole 1), (11, .node []), (13, .node []), (14, .node []), (17, .node []), (18, .node []), (21, .node []), (22, .node []), (23, .node []), (28, .hole 2), (29, .hole 3), (30, .hole 4), (33, .hole 5)]
theorem tree409 : Closed state409 := by
  apply closeTree state409 [state305, state351, state405, state406, state407, state408] cert409
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree305
    · exact tree351
    · exact tree405
    · exact tree406
    · exact tree407
    · exact tree408
  · decide
def state444 := stateFrom [22, 7, 6, 2, 1, 0] 18255282210 11549040852
def cert444 : SearchTree := .node [(10, .node []), (15, .node [(10, .node [])]), (19, .node [(4, .node []), (24, .node [])]), (30, .node [(10, .node [])])]
theorem tree444 : Closed state444 := by
  apply closeTree state444 [] cert444
  · simp
  · decide
def state493 := stateFrom [32, 7, 6, 2, 1, 0] 18354275874 15837692124
def cert493 : SearchTree := .node [(25, .node [(20, .node []), (24, .node [])]), (34, .node [(24, .node [])])]
theorem tree493 : Closed state493 := by
  apply closeTree state493 [] cert493
  · simp
  · decide
def state494 := stateFrom [7, 6, 2, 1, 0] 18253611042 11542724820
def cert494 : SearchTree := .node [(22, .hole 0), (24, .node [(13, .node []), (17, .node [(16, .node [])]), (30, .node [])]), (32, .hole 1)]
theorem tree494 : Closed state494 := by
  apply closeTree state494 [state444, state493] cert494
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree444
    · exact tree493
  · decide
def state549 := stateFrom [22, 6, 2, 1, 0] 18255282210 11280605268
def cert549 : SearchTree := .node []
theorem tree549 : Closed state549 := by
  apply closeTree state549 [] cert549
  · simp
  · decide
def state552 := stateFrom [23, 6, 2, 1, 0] 18256117794 11286884436
def cert552 : SearchTree := .node []
theorem tree552 : Closed state552 := by
  apply closeTree state552 [] cert552
  · simp
  · decide
def state555 := stateFrom [24, 6, 2, 1, 0] 18258206754 11299461204
def cert555 : SearchTree := .node []
theorem tree555 : Closed state555 := by
  apply closeTree state555 [] cert555
  · simp
  · decide
def state558 := stateFrom [26, 6, 2, 1, 0] 18271471650 11374954068
def cert558 : SearchTree := .node []
theorem tree558 : Closed state558 := by
  apply closeTree state558 [] cert558
  · simp
  · decide
def state559 := stateFrom [27, 6, 2, 1, 0] 18289280034 11475616596
def cert559 : SearchTree := .node []
theorem tree559 : Closed state559 := by
  apply closeTree state559 [] cert559
  · simp
  · decide
def state560 := stateFrom [28, 6, 2, 1, 0] 18324922914 11676942804
def cert560 : SearchTree := .node []
theorem tree560 : Closed state560 := by
  apply closeTree state560 [] cert560
  · simp
  · decide
def state562 := stateFrom [32, 6, 2, 1, 0] 18320720418 15569256540
def cert562 : SearchTree := .node []
theorem tree562 : Closed state562 := by
  apply closeTree state562 [] cert562
  · simp
  · decide
end E34C.Sorted35

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state563 := stateFrom [6, 2, 1, 0] 18253611042 11274289236
def cert563 : SearchTree := .node [(7, .hole 0), (9, .node []), (11, .node []), (13, .node []), (15, .node []), (16, .node []), (17, .node []), (18, .node []), (20, .node []), (22, .hole 1), (23, .hole 2), (24, .hole 3), (26, .hole 4), (27, .hole 5), (28, .hole 6), (32, .hole 7)]
theorem tree563 : Closed state563 := by
  apply closeTree state563 [state494, state549, state552, state555, state558, state559, state560, state562] cert563
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree494
    · exact tree549
    · exact tree552
    · exact tree555
    · exact tree558
    · exact tree559
    · exact tree560
    · exact tree562
  · decide
def state612 := stateFrom [23, 25, 8, 7, 2, 1, 0] 17725526082 10124651940
def cert612 : SearchTree := .node [(5, .node []), (11, .node []), (22, .node [])]
theorem tree612 : Closed state612 := by
  apply closeTree state612 [] cert612
  · simp
  · decide
def state633 := stateFrom [34, 25, 8, 7, 2, 1, 0] 17725526082 14478741420
def cert633 : SearchTree := .node [(5, .node []), (11, .node []), (28, .node [])]
theorem tree633 : Closed state633 := by
  apply closeTree state633 [] cert633
  · simp
  · decide
def state634 := stateFrom [25, 8, 7, 2, 1, 0] 17725526082 10116664740
def cert634 : SearchTree := .node [(12, .node [(11, .node [])]), (17, .node [(5, .node []), (11, .node [])]), (23, .hole 0), (29, .node [(11, .node []), (28, .node [])]), (34, .hole 1)]
theorem tree634 : Closed state634 := by
  apply closeTree state634 [state612, state633] cert634
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree612
    · exact tree633
  · decide
def state667 := stateFrom [29, 31, 8, 7, 2, 1, 0] 17741912130 12220129716
def cert667 : SearchTree := .node [(5, .node []), (17, .node []), (28, .node [])]
theorem tree667 : Closed state667 := by
  apply closeTree state667 [] cert667
  · simp
  · decide
def state674 := stateFrom [34, 31, 8, 7, 2, 1, 0] 17741912130 16575890364
def cert674 : SearchTree := .node [(22, .node [])]
theorem tree674 : Closed state674 := by
  apply closeTree state674 [] cert674
  · simp
  · decide
def state675 := stateFrom [31, 8, 7, 2, 1, 0] 17741912130 12213813684
def cert675 : SearchTree := .node [(11, .node [(17, .node [])]), (17, .node [(5, .node [])]), (23, .node [(5, .node []), (17, .node [])]), (29, .hole 0), (34, .hole 1)]
theorem tree675 : Closed state675 := by
  apply closeTree state675 [state667, state674] cert675
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree667
    · exact tree674
  · decide
def state677 := stateFrom [8, 7, 2, 1, 0] 17716740162 10066330020
def cert677 : SearchTree := .node [(25, .hole 0), (31, .hole 1)]
theorem tree677 : Closed state677 := by
  apply closeTree state677 [state634, state675] cert677
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree634
    · exact tree675
  · decide
def state727 := stateFrom [29, 31, 13, 7, 2, 1, 0] 17733912642 12226998708
def cert727 : SearchTree := .node [(5, .node []), (23, .node [(28, .node [])]), (28, .node [])]
theorem tree727 : Closed state727 := by
  apply closeTree state727 [] cert727
  · simp
  · decide
def state738 := stateFrom [31, 13, 7, 2, 1, 0] 17733912642 12092190900
def cert738 : SearchTree := .node [(11, .node [(5, .node []), (28, .node [])]), (17, .node [(23, .node []), (28, .node [])]), (29, .hole 0), (34, .node [(23, .node [])])]
theorem tree738 : Closed state738 := by
  apply closeTree state738 [state727] cert738
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree727
  · decide
def state740 := stateFrom [13, 7, 2, 1, 0] 17733519426 9944707236
def cert740 : SearchTree := .node [(31, .hole 0)]
theorem tree740 : Closed state740 := by
  apply closeTree state740 [state738] cert740
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree738
  · decide
def state771 := stateFrom [22, 7, 2, 1, 0] 17717821506 9938428068
def cert771 : SearchTree := .node []
theorem tree771 : Closed state771 := by
  apply closeTree state771 [] cert771
  · simp
  · decide
def state776 := stateFrom [23, 7, 2, 1, 0] 17719443522 9944707236
def cert776 : SearchTree := .node []
theorem tree776 : Closed state776 := by
  apply closeTree state776 [] cert776
  · simp
  · decide
def state780 := stateFrom [24, 7, 2, 1, 0] 17721335874 9957284004
def cert780 : SearchTree := .node []
theorem tree780 : Closed state780 := by
  apply closeTree state780 [] cert780
  · simp
  · decide
def state783 := stateFrom [25, 7, 2, 1, 0] 17725526082 9982446756
def cert783 : SearchTree := .node []
theorem tree783 : Closed state783 := by
  apply closeTree state783 [] cert783
  · simp
  · decide
def state785 := stateFrom [27, 7, 2, 1, 0] 17751376962 10133439396
def cert785 : SearchTree := .node []
theorem tree785 : Closed state785 := by
  apply closeTree state785 [] cert785
  · simp
  · decide
def state787 := stateFrom [28, 7, 2, 1, 0] 17785963074 10066330020
def cert787 : SearchTree := .node []
theorem tree787 : Closed state787 := by
  apply closeTree state787 [] cert787
  · simp
  · decide
def state788 := stateFrom [31, 7, 2, 1, 0] 17733519426 12079595700
def cert788 : SearchTree := .node []
theorem tree788 : Closed state788 := by
  apply closeTree state788 [] cert788
  · simp
  · decide
def state789 := stateFrom [33, 7, 2, 1, 0] 19931333202 14227079340
def cert789 : SearchTree := .node []
theorem tree789 : Closed state789 := by
  apply closeTree state789 [] cert789
  · simp
  · decide
def state790 := stateFrom [7, 2, 1, 0] 17716740162 9932112036
def cert790 : SearchTree := .node [(3, .node []), (8, .hole 0), (10, .node []), (11, .node []), (13, .hole 1), (15, .node []), (16, .node []), (17, .node []), (18, .node []), (20, .node []), (22, .hole 2), (23, .hole 3), (24, .hole 4), (25, .hole 5), (27, .hole 6), (28, .hole 7), (31, .hole 8), (33, .hole 9)]
theorem tree790 : Closed state790 := by
  apply closeTree state790 [state677, state740, state771, state776, state780, state783, state785, state787, state788, state789] cert790
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree677
    · exact tree740
    · exact tree771
    · exact tree776
    · exact tree780
    · exact tree783
    · exact tree785
    · exact tree787
    · exact tree788
    · exact tree789
  · decide
def state848 := stateFrom [20, 23, 9, 8, 2, 1, 0] 17451499650 13653457740
def cert848 : SearchTree := .node [(5, .node [(27, .node [])]), (6, .node [(19, .node [])]), (13, .node []), (19, .node [(27, .node [])]), (27, .node [])]
theorem tree848 : Closed state848 := by
  apply closeTree state848 [] cert848
  · simp
  · decide
def state862 := stateFrom [23, 9, 8, 2, 1, 0] 17451499650 9340728132
def cert862 : SearchTree := .node [(14, .node [(13, .node [])]), (20, .hole 0), (34, .node [(6, .node []), (13, .node []), (27, .node [])])]
theorem tree862 : Closed state862 := by
  apply closeTree state862 [state848] cert862
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree848
  · decide
def state895 := stateFrom [34, 26, 9, 8, 2, 1, 0] 17465477250 13656655692
def cert895 : SearchTree := .node [(6, .node []), (23, .node [])]
theorem tree895 : Closed state895 := by
  apply closeTree state895 [] cert895
  · simp
  · decide
def state896 := stateFrom [26, 9, 8, 2, 1, 0] 17465477250 9361688388
def cert896 : SearchTree := .node [(11, .node [(4, .node [])]), (17, .node [(6, .node [])]), (28, .node [(4, .node []), (21, .node [])]), (34, .hole 0)]
theorem tree896 : Closed state896 := by
  apply closeTree state896 [state895] cert896
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree895
  · decide
def state931 := stateFrom [28, 30, 9, 8, 2, 1, 0] 17454620802 10403545956
def cert931 : SearchTree := .node [(6, .node []), (27, .node [])]
theorem tree931 : Closed state931 := by
  apply closeTree state931 [] cert931
  · simp
  · decide
def state944 := stateFrom [34, 30, 9, 8, 2, 1, 0] 17454620802 16877881212
def cert944 : SearchTree := .node [(6, .node []), (20, .node []), (27, .node [])]
theorem tree944 : Closed state944 := by
  apply closeTree state944 [] cert944
  · simp
  · decide
def state945 := stateFrom [30, 9, 8, 2, 1, 0] 17454620802 10401874788
def cert945 : SearchTree := .node [(13, .node [(6, .node []), (20, .node []), (27, .node [])]), (20, .node [(6, .node []), (27, .node [])]), (28, .hole 0), (34, .hole 1)]
theorem tree945 : Closed state945 := by
  apply closeTree state945 [state931, state944] cert945
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree931
    · exact tree944
  · decide
def state948 := stateFrom [9, 8, 2, 1, 0] 17448304770 9328132932
def cert948 : SearchTree := .node [(23, .hole 0), (26, .hole 1), (30, .hole 2)]
theorem tree948 : Closed state948 := by
  apply closeTree state948 [state862, state896, state945] cert948
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree862
    · exact tree896
    · exact tree945
  · decide
def state991 := stateFrom [21, 8, 2, 1, 0] 17453097090 9264218436
def cert991 : SearchTree := .node []
theorem tree991 : Closed state991 := by
  apply closeTree state991 [] cert991
  · simp
  · decide
def state996 := stateFrom [23, 8, 2, 1, 0] 17451499650 9273618756
def cert996 : SearchTree := .node []
theorem tree996 : Closed state996 := by
  apply closeTree state996 [] cert996
  · simp
  · decide
def state998 := stateFrom [25, 8, 2, 1, 0] 17457090690 9311358276
def cert998 : SearchTree := .node []
theorem tree998 : Closed state998 := by
  apply closeTree state998 [] cert998
  · simp
  · decide
def state1000 := stateFrom [26, 8, 2, 1, 0] 17465477250 9361688388
def cert1000 : SearchTree := .node []
theorem tree1000 : Closed state1000 := by
  apply closeTree state1000 [] cert1000
  · simp
  · decide
def state1003 := stateFrom [27, 8, 2, 1, 0] 17482450050 9328132932
def cert1003 : SearchTree := .node []
theorem tree1003 : Closed state1003 := by
  apply closeTree state1003 [] cert1003
  · simp
  · decide
def state1004 := stateFrom [30, 8, 2, 1, 0] 17452507266 10334765412
def cert1004 : SearchTree := .node []
theorem tree1004 : Closed state1004 := by
  apply closeTree state1004 [] cert1004
  · simp
  · decide
def state1005 := stateFrom [32, 8, 2, 1, 0] 18538825890 15703474524
def cert1005 : SearchTree := .node []
theorem tree1005 : Closed state1005 := by
  apply closeTree state1005 [] cert1005
  · simp
  · decide
def state1006 := stateFrom [33, 8, 2, 1, 0] 19629343890 13555990860
def cert1006 : SearchTree := .node []
theorem tree1006 : Closed state1006 := by
  apply closeTree state1006 [] cert1006
  · simp
  · decide
end E34C.Sorted35
