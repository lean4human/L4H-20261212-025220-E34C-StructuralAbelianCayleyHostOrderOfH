import Mixed26CompactBase

namespace E34C.Mixed26
set_option maxRecDepth 10000
def state41 := stateFrom [6, 2, 1, 0] 35651618 22020180
def cert41 : SearchTree := .node [(7, .node []), (17, .node [])]
theorem tree41 : Closed state41 := by
  apply closeTree state41 [] cert41
  · simp
  · decide
def state69 := stateFrom [8, 2, 1, 0] 34078850 18088260
def cert69 : SearchTree := .node [(9, .node []), (15, .node []), (21, .node [])]
theorem tree69 : Closed state69 := by
  apply closeTree state69 [] cert69
  · simp
  · decide
def state82 := stateFrom [9, 2, 1, 0] 33816834 17433220
def cert82 : SearchTree := .node [(10, .node [])]
theorem tree82 : Closed state82 := by
  apply closeTree state82 [] cert82
  · simp
  · decide
def state96 := stateFrom [10, 2, 1, 0] 33686018 17106180
def cert96 : SearchTree := .node [(3, .node []), (11, .node []), (19, .node [])]
theorem tree96 : Closed state96 := by
  apply closeTree state96 [] cert96
  · simp
  · decide
def state112 := stateFrom [11, 2, 1, 0] 33620994 16943620
def cert112 : SearchTree := .node [(3, .node []), (12, .node []), (18, .node [])]
theorem tree112 : Closed state112 := by
  apply closeTree state112 [] cert112
  · simp
  · decide
def state126 := stateFrom [12, 2, 1, 0] 33589250 16864260
def cert126 : SearchTree := .node [(13, .node []), (17, .node [])]
theorem tree126 : Closed state126 := by
  apply closeTree state126 [] cert126
  · simp
  · decide
def state139 := stateFrom [13, 2, 1, 0] 33574914 16820228
def cert139 : SearchTree := .node [(3, .node []), (16, .node [])]
theorem tree139 : Closed state139 := by
  apply closeTree state139 [] cert139
  · simp
  · decide
def state155 := stateFrom [14, 2, 1, 0] 33562626 16797700
def cert155 : SearchTree := .node [(3, .node []), (8, .node []), (15, .node []), (21, .node [])]
theorem tree155 : Closed state155 := by
  apply closeTree state155 [] cert155
  · simp
  · decide
def state174 := stateFrom [15, 2, 1, 0] 33574914 16820228
def cert174 : SearchTree := .node [(3, .node []), (16, .node [])]
theorem tree174 : Closed state174 := by
  apply closeTree state174 [] cert174
  · simp
  · decide
def state190 := stateFrom [16, 2, 1, 0] 33589250 16864260
def cert190 : SearchTree := .node [(3, .node []), (13, .node []), (17, .node [])]
theorem tree190 : Closed state190 := by
  apply closeTree state190 [] cert190
  · simp
  · decide
def state205 := stateFrom [17, 2, 1, 0] 33620994 16943620
def cert205 : SearchTree := .node [(3, .node []), (7, .node []), (12, .node []), (18, .node [])]
theorem tree205 : Closed state205 := by
  apply closeTree state205 [] cert205
  · simp
  · decide
def state217 := stateFrom [18, 2, 1, 0] 33686018 17106180
def cert217 : SearchTree := .node [(11, .node []), (19, .node [])]
theorem tree217 : Closed state217 := by
  apply closeTree state217 [] cert217
  · simp
  · decide
def state229 := stateFrom [19, 2, 1, 0] 33816834 17433220
def cert229 : SearchTree := .node [(3, .node []), (20, .node [])]
theorem tree229 : Closed state229 := by
  apply closeTree state229 [] cert229
  · simp
  · decide
def state242 := stateFrom [20, 2, 1, 0] 34078850 18088260
def cert242 : SearchTree := .node [(11, .node []), (21, .node [])]
theorem tree242 : Closed state242 := by
  apply closeTree state242 [] cert242
  · simp
  · decide
def state256 := stateFrom [21, 2, 1, 0] 34603074 19398820
def cert256 : SearchTree := .node [(8, .node []), (15, .node []), (22, .node [])]
theorem tree256 : Closed state256 := by
  apply closeTree state256 [] cert256
  · simp
  · decide
def state268 := stateFrom [22, 2, 1, 0] 35651618 22020180
def cert268 : SearchTree := .node [(12, .node []), (17, .node []), (23, .node [])]
theorem tree268 : Closed state268 := by
  apply closeTree state268 [] cert268
  · simp
  · decide
def state283 := stateFrom [23, 2, 1, 0] 37748754 27263020
def cert283 : SearchTree := .node [(24, .node [])]
theorem tree283 : Closed state283 := by
  apply closeTree state283 [] cert283
  · simp
  · decide
def state298 := stateFrom [24, 2, 1, 0] 41943050 20971540
def cert298 : SearchTree := .node [(5, .node [])]
theorem tree298 : Closed state298 := by
  apply closeTree state298 [] cert298
  · simp
  · decide
def state299 := stateFrom [2, 1, 0] 33554434 16777220
def cert299 : SearchTree := .node [(4, .node [(5, .node []), (7, .node []), (16, .node [])]), (5, .node [(6, .node [])]), (6, .hole 0), (7, .node [(8, .node [])]), (8, .hole 1), (9, .hole 2), (10, .hole 3), (11, .hole 4), (12, .hole 5), (13, .hole 6), (14, .hole 7), (15, .hole 8), (16, .hole 9), (17, .hole 10), (18, .hole 11), (19, .hole 12), (20, .hole 13), (21, .hole 14), (22, .hole 15), (23, .hole 16), (24, .hole 17)]
theorem tree299 : Closed state299 := by
  apply closeTree state299 [state41, state69, state82, state96, state112, state126, state139, state155, state174, state190, state205, state217, state229, state242, state256, state268, state283, state298] cert299
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree41
    · exact tree69
    · exact tree82
    · exact tree96
    · exact tree112
    · exact tree126
    · exact tree139
    · exact tree155
    · exact tree174
    · exact tree190
    · exact tree205
    · exact tree217
    · exact tree229
    · exact tree242
    · exact tree256
    · exact tree268
    · exact tree283
    · exact tree298
  · decide
def state336 := stateFrom [11, 3, 1, 0] 50398214 8685832
def cert336 : SearchTree := .node []
theorem tree336 : Closed state336 := by
  apply closeTree state336 [] cert336
  · simp
  · decide
def state345 := stateFrom [12, 3, 1, 0] 50366470 8540680
def cert345 : SearchTree := .node [(14, .node [])]
theorem tree345 : Closed state345 := by
  apply closeTree state345 [] cert345
  · simp
  · decide
def state352 := stateFrom [13, 3, 1, 0] 50352134 8463368
def cert352 : SearchTree := .node []
theorem tree352 : Closed state352 := by
  apply closeTree state352 [] cert352
  · simp
  · decide
def state357 := stateFrom [14, 3, 1, 0] 50339846 8443912
def cert357 : SearchTree := .node [(16, .node [])]
theorem tree357 : Closed state357 := by
  apply closeTree state357 [] cert357
  · simp
  · decide
def state375 := stateFrom [16, 3, 1, 0] 50366470 8463368
def cert375 : SearchTree := .node [(4, .node []), (5, .node []), (14, .node []), (17, .node []), (18, .node [])]
theorem tree375 : Closed state375 := by
  apply closeTree state375 [] cert375
  · simp
  · decide
def state382 := stateFrom [17, 3, 1, 0] 50398214 8540680
def cert382 : SearchTree := .node []
theorem tree382 : Closed state382 := by
  apply closeTree state382 [] cert382
  · simp
  · decide
def state389 := stateFrom [18, 3, 1, 0] 50463238 8685832
def cert389 : SearchTree := .node []
theorem tree389 : Closed state389 := by
  apply closeTree state389 [] cert389
  · simp
  · decide
def state396 := stateFrom [19, 3, 1, 0] 50594054 8979592
def cert396 : SearchTree := .node []
theorem tree396 : Closed state396 := by
  apply closeTree state396 [] cert396
  · simp
  · decide
def state403 := stateFrom [20, 3, 1, 0] 50856070 9568840
def cert403 : SearchTree := .node []
theorem tree403 : Closed state403 := by
  apply closeTree state403 [] cert403
  · simp
  · decide
def state411 := stateFrom [21, 3, 1, 0] 51380294 10748200
def cert411 : SearchTree := .node []
theorem tree411 : Closed state411 := by
  apply closeTree state411 [] cert411
  · simp
  · decide
def state417 := stateFrom [22, 3, 1, 0] 52428838 13107352
def cert417 : SearchTree := .node []
theorem tree417 : Closed state417 := by
  apply closeTree state417 [] cert417
  · simp
  · decide
def state422 := stateFrom [23, 3, 1, 0] 54525974 9437256
def cert422 : SearchTree := .node []
theorem tree422 : Closed state422 := by
  apply closeTree state422 [] cert422
  · simp
  · decide
def state423 := stateFrom [3, 1, 0] 50331654 8388616
def cert423 : SearchTree := .node [(6, .node [(4, .node []), (8, .node [])]), (7, .node [(5, .node [])]), (8, .node []), (9, .node []), (10, .node []), (11, .hole 0), (12, .hole 1), (13, .hole 2), (14, .hole 3), (16, .hole 4), (17, .hole 5), (18, .hole 6), (19, .hole 7), (20, .hole 8), (21, .hole 9), (22, .hole 10), (23, .hole 11)]
theorem tree423 : Closed state423 := by
  apply closeTree state423 [state336, state345, state352, state357, state375, state382, state389, state396, state403, state411, state417, state422] cert423
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree336
    · exact tree345
    · exact tree352
    · exact tree357
    · exact tree375
    · exact tree382
    · exact tree389
    · exact tree396
    · exact tree403
    · exact tree411
    · exact tree417
    · exact tree422
  · decide
def state457 := stateFrom [10, 4, 1, 0] 42074634 5309520
def cert457 : SearchTree := .node []
theorem tree457 : Closed state457 := by
  apply closeTree state457 [] cert457
  · simp
  · decide
def state464 := stateFrom [12, 4, 1, 0] 41977866 4477200
def cert464 : SearchTree := .node []
theorem tree464 : Closed state464 := by
  apply closeTree state464 [] cert464
  · simp
  · decide
def state469 := stateFrom [13, 4, 1, 0] 41963530 4334096
def cert469 : SearchTree := .node []
theorem tree469 : Closed state469 := by
  apply closeTree state469 [] cert469
  · simp
  · decide
def state475 := stateFrom [14, 4, 1, 0] 41951242 4281360
def cert475 : SearchTree := .node [(17, .node [])]
theorem tree475 : Closed state475 := by
  apply closeTree state475 [] cert475
  · simp
  · decide
def state481 := stateFrom [15, 4, 1, 0] 41963530 4229136
def cert481 : SearchTree := .node [(16, .node [])]
theorem tree481 : Closed state481 := by
  apply closeTree state481 [] cert481
  · simp
  · decide
def state488 := stateFrom [16, 4, 1, 0] 41977866 4281360
def cert488 : SearchTree := .node []
theorem tree488 : Closed state488 := by
  apply closeTree state488 [] cert488
  · simp
  · decide
def state494 := stateFrom [17, 4, 1, 0] 42009610 4334096
def cert494 : SearchTree := .node []
theorem tree494 : Closed state494 := by
  apply closeTree state494 [] cert494
  · simp
  · decide
def state501 := stateFrom [18, 4, 1, 0] 42074634 4477200
def cert501 : SearchTree := .node []
theorem tree501 : Closed state501 := by
  apply closeTree state501 [] cert501
  · simp
  · decide
def state509 := stateFrom [20, 4, 1, 0] 42467466 5309520
def cert509 : SearchTree := .node []
theorem tree509 : Closed state509 := by
  apply closeTree state509 [] cert509
  · simp
  · decide
def state514 := stateFrom [21, 4, 1, 0] 42991690 6423088
def cert514 : SearchTree := .node []
theorem tree514 : Closed state514 := by
  apply closeTree state514 [] cert514
  · simp
  · decide
def state520 := stateFrom [22, 4, 1, 0] 44040234 4456720
def cert520 : SearchTree := .node []
theorem tree520 : Closed state520 := by
  apply closeTree state520 [] cert520
  · simp
  · decide
def state531 := stateFrom [24, 4, 1, 0] 41943050 22020180
def cert531 : SearchTree := .node []
theorem tree531 : Closed state531 := by
  apply closeTree state531 [] cert531
  · simp
  · decide
def state532 := stateFrom [4, 1, 0] 41943050 4194320
def cert532 : SearchTree := .node [(2, .node [(5, .node []), (7, .node []), (16, .node [])]), (6, .node [(7, .node [])]), (8, .node [(5, .node [])]), (10, .hole 0), (12, .hole 1), (13, .hole 2), (14, .hole 3), (15, .hole 4), (16, .hole 5), (17, .hole 6), (18, .hole 7), (20, .hole 8), (21, .hole 9), (22, .hole 10), (24, .hole 11)]
theorem tree532 : Closed state532 := by
  apply closeTree state532 [state457, state464, state469, state475, state481, state488, state494, state501, state509, state514, state520, state531] cert532
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree457
    · exact tree464
    · exact tree469
    · exact tree475
    · exact tree481
    · exact tree488
    · exact tree494
    · exact tree501
    · exact tree509
    · exact tree514
    · exact tree520
    · exact tree531
  · decide
def state577 := stateFrom [12, 5, 1, 0] 37783570 2642080
def cert577 : SearchTree := .node []
theorem tree577 : Closed state577 := by
  apply closeTree state577 [] cert577
  · simp
  · decide
def state582 := stateFrom [13, 5, 1, 0] 37769234 2367776
def cert582 : SearchTree := .node []
theorem tree582 : Closed state582 := by
  apply closeTree state582 [] cert582
  · simp
  · decide
def state586 := stateFrom [14, 5, 1, 0] 37756946 2249248
def cert586 : SearchTree := .node [(18, .node [])]
theorem tree586 : Closed state586 := by
  apply closeTree state586 [] cert586
  · simp
  · decide
def state592 := stateFrom [18, 5, 1, 0] 37880338 2367776
def cert592 : SearchTree := .node [(14, .node [])]
theorem tree592 : Closed state592 := by
  apply closeTree state592 [] cert592
  · simp
  · decide
def state598 := stateFrom [19, 5, 1, 0] 38011154 2642080
def cert598 : SearchTree := .node []
theorem tree598 : Closed state598 := by
  apply closeTree state598 [] cert598
  · simp
  · decide
end E34C.Mixed26

namespace E34C.Mixed26
set_option maxRecDepth 10000
def state603 := stateFrom [21, 5, 1, 0] 38797394 2163744
def cert603 : SearchTree := .node []
theorem tree603 : Closed state603 := by
  apply closeTree state603 [] cert603
  · simp
  · decide
def state613 := stateFrom [23, 5, 1, 0] 37748754 10748200
def cert613 : SearchTree := .node [(6, .node []), (14, .node [])]
theorem tree613 : Closed state613 := by
  apply closeTree state613 [] cert613
  · simp
  · decide
def state619 := stateFrom [24, 5, 1, 0] 46137370 19398820
def cert619 : SearchTree := .node []
theorem tree619 : Closed state619 := by
  apply closeTree state619 [] cert619
  · simp
  · decide
def state620 := stateFrom [5, 1, 0] 37748754 2097184
def cert620 : SearchTree := .node [(2, .node [(6, .node [])]), (7, .node []), (8, .node []), (10, .node [(6, .node []), (14, .node [])]), (11, .node []), (12, .hole 0), (13, .hole 1), (14, .hole 2), (18, .hole 3), (19, .hole 4), (21, .hole 5), (23, .hole 6), (24, .hole 7)]
theorem tree620 : Closed state620 := by
  apply closeTree state620 [state577, state582, state586, state592, state598, state603, state613, state619] cert620
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree577
    · exact tree582
    · exact tree586
    · exact tree592
    · exact tree598
    · exact tree603
    · exact tree613
    · exact tree619
  · decide
def state648 := stateFrom [8, 6, 1, 0] 36176034 18088260
def cert648 : SearchTree := .node []
theorem tree648 : Closed state648 := by
  apply closeTree state648 [] cert648
  · simp
  · decide
def state656 := stateFrom [10, 6, 1, 0] 35783202 5309520
def cert656 : SearchTree := .node []
theorem tree656 : Closed state656 := by
  apply closeTree state656 [] cert656
  · simp
  · decide
def state662 := stateFrom [12, 6, 1, 0] 35686434 1069120
def cert662 : SearchTree := .node [(7, .node []), (17, .node [])]
theorem tree662 : Closed state662 := by
  apply closeTree state662 [] cert662
  · simp
  · decide
def state666 := stateFrom [13, 6, 1, 0] 35672098 1581248
def cert666 : SearchTree := .node []
theorem tree666 : Closed state666 := by
  apply closeTree state666 [] cert666
  · simp
  · decide
def state673 := stateFrom [14, 6, 1, 0] 35659810 1331520
def cert673 : SearchTree := .node [(19, .node [])]
theorem tree673 : Closed state673 := by
  apply closeTree state673 [] cert673
  · simp
  · decide
def state678 := stateFrom [16, 6, 1, 0] 35686434 1115200
def cert678 : SearchTree := .node [(17, .node [])]
theorem tree678 : Closed state678 := by
  apply closeTree state678 [] cert678
  · simp
  · decide
def state681 := stateFrom [17, 6, 1, 0] 35718178 1215040
def cert681 : SearchTree := .node [(7, .node [])]
theorem tree681 : Closed state681 := by
  apply closeTree state681 [] cert681
  · simp
  · decide
def state688 := stateFrom [18, 6, 1, 0] 35783202 1331520
def cert688 : SearchTree := .node []
theorem tree688 : Closed state688 := by
  apply closeTree state688 [] cert688
  · simp
  · decide
def state694 := stateFrom [19, 6, 1, 0] 35914018 1581248
def cert694 : SearchTree := .node []
theorem tree694 : Closed state694 := by
  apply closeTree state694 [] cert694
  · simp
  · decide
def state698 := stateFrom [20, 6, 1, 0] 36176034 1069120
def cert698 : SearchTree := .node []
theorem tree698 : Closed state698 := by
  apply closeTree state698 [] cert698
  · simp
  · decide
def state710 := stateFrom [22, 6, 1, 0] 35651618 5309520
def cert710 : SearchTree := .node [(7, .node []), (17, .node [])]
theorem tree710 : Closed state710 := by
  apply closeTree state710 [] cert710
  · simp
  · decide
def state717 := stateFrom [23, 6, 1, 0] 39845938 9568840
def cert717 : SearchTree := .node []
theorem tree717 : Closed state717 := by
  apply closeTree state717 [] cert717
  · simp
  · decide
def state723 := stateFrom [24, 6, 1, 0] 44040234 18088260
def cert723 : SearchTree := .node []
theorem tree723 : Closed state723 := by
  apply closeTree state723 [] cert723
  · simp
  · decide
def state724 := stateFrom [6, 1, 0] 35651618 1048640
def cert724 : SearchTree := .node [(2, .node [(7, .node []), (17, .node [])]), (3, .node [(4, .node []), (8, .node [])]), (4, .node [(7, .node [])]), (8, .hole 0), (10, .hole 1), (12, .hole 2), (13, .hole 3), (14, .hole 4), (16, .hole 5), (17, .hole 6), (18, .hole 7), (19, .hole 8), (20, .hole 9), (22, .hole 10), (23, .hole 11), (24, .hole 12)]
theorem tree724 : Closed state724 := by
  apply closeTree state724 [state648, state656, state662, state666, state673, state678, state681, state688, state694, state698, state710, state717, state723] cert724
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree648
    · exact tree656
    · exact tree662
    · exact tree666
    · exact tree673
    · exact tree678
    · exact tree681
    · exact tree688
    · exact tree694
    · exact tree698
    · exact tree710
    · exact tree717
    · exact tree723
  · decide
def state772 := stateFrom [14, 7, 1, 0] 34611266 544896
def cert772 : SearchTree := .node [(8, .node [])]
theorem tree772 : Closed state772 := by
  apply closeTree state772 [] cert772
  · simp
  · decide
def state779 := stateFrom [15, 7, 1, 0] 34623554 821632
def cert779 : SearchTree := .node []
theorem tree779 : Closed state779 := by
  apply closeTree state779 [] cert779
  · simp
  · decide
def state787 := stateFrom [18, 7, 1, 0] 34734658 821632
def cert787 : SearchTree := .node []
theorem tree787 : Closed state787 := by
  apply closeTree state787 [] cert787
  · simp
  · decide
def state791 := stateFrom [19, 7, 1, 0] 34865474 544896
def cert791 : SearchTree := .node []
theorem tree791 : Closed state791 := by
  apply closeTree state791 [] cert791
  · simp
  · decide
def state801 := stateFrom [21, 7, 1, 0] 34603074 2642080
def cert801 : SearchTree := .node [(8, .node [])]
theorem tree801 : Closed state801 := by
  apply closeTree state801 [] cert801
  · simp
  · decide
def state807 := stateFrom [22, 7, 1, 0] 36700258 4753552
def cert807 : SearchTree := .node []
theorem tree807 : Closed state807 := by
  apply closeTree state807 [] cert807
  · simp
  · decide
def state813 := stateFrom [24, 7, 1, 0] 42991690 17433220
def cert813 : SearchTree := .node []
theorem tree813 : Closed state813 := by
  apply closeTree state813 [] cert813
  · simp
  · decide
def state814 := stateFrom [7, 1, 0] 34603074 524416
def cert814 : SearchTree := .node [(2, .node [(8, .node [])]), (3, .node [(5, .node [])]), (5, .node []), (9, .node []), (11, .node []), (12, .node []), (14, .hole 0), (15, .hole 1), (18, .hole 2), (19, .hole 3), (21, .hole 4), (22, .hole 5), (24, .hole 6)]
theorem tree814 : Closed state814 := by
  apply closeTree state814 [state772, state779, state787, state791, state801, state807, state813] cert814
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree772
    · exact tree779
    · exact tree787
    · exact tree791
    · exact tree801
    · exact tree807
    · exact tree813
  · decide
def state850 := stateFrom [6, 8, 1, 0] 36176034 18088260
def cert850 : SearchTree := .node []
theorem tree850 : Closed state850 := by
  apply closeTree state850 [] cert850
  · simp
  · decide
def state855 := stateFrom [10, 8, 1, 0] 34210434 17106180
def cert855 : SearchTree := .node []
theorem tree855 : Closed state855 := by
  apply closeTree state855 [] cert855
  · simp
  · decide
def state862 := stateFrom [12, 8, 1, 0] 34113666 4477200
def cert862 : SearchTree := .node []
theorem tree862 : Closed state862 := by
  apply closeTree state862 [] cert862
  · simp
  · decide
def state866 := stateFrom [13, 8, 1, 0] 34099330 2367776
def cert866 : SearchTree := .node []
theorem tree866 : Closed state866 := by
  apply closeTree state866 [] cert866
  · simp
  · decide
def state872 := stateFrom [14, 8, 1, 0] 34087042 1331520
def cert872 : SearchTree := .node [(15, .node []), (21, .node [])]
theorem tree872 : Closed state872 := by
  apply closeTree state872 [] cert872
  · simp
  · decide
def state877 := stateFrom [16, 8, 1, 0] 34113666 328960
def cert877 : SearchTree := .node [(9, .node [])]
theorem tree877 : Closed state877 := by
  apply closeTree state877 [] cert877
  · simp
  · decide
def state882 := stateFrom [17, 8, 1, 0] 34145410 393984
def cert882 : SearchTree := .node [(18, .node [])]
theorem tree882 : Closed state882 := by
  apply closeTree state882 [] cert882
  · simp
  · decide
def state886 := stateFrom [18, 8, 1, 0] 34210434 328960
def cert886 : SearchTree := .node []
theorem tree886 : Closed state886 := by
  apply closeTree state886 [] cert886
  · simp
  · decide
def state896 := stateFrom [20, 8, 1, 0] 34078850 1331520
def cert896 : SearchTree := .node [(21, .node [])]
theorem tree896 : Closed state896 := by
  apply closeTree state896 [] cert896
  · simp
  · decide
def state915 := stateFrom [14, 21, 8, 1, 0] 35127490 2388256
def cert915 : SearchTree := .node [(15, .node [(6, .node [(5, .node []), (12, .node [])]), (19, .node [(12, .node []), (18, .node [])]), (25, .node [])])]
theorem tree915 : Closed state915 := by
  apply closeTree state915 [] cert915
  · simp
  · decide
def state933 := stateFrom [15, 21, 8, 1, 0] 35127490 2423072
def cert933 : SearchTree := .node [(14, .node [(6, .node [(5, .node []), (12, .node [])]), (19, .node [(12, .node []), (18, .node [])]), (25, .node [])])]
theorem tree933 : Closed state933 := by
  apply closeTree state933 [] cert933
  · simp
  · decide
def state935 := stateFrom [21, 8, 1, 0] 35127490 2367776
def cert935 : SearchTree := .node [(14, .hole 0), (15, .hole 1)]
theorem tree935 : Closed state935 := by
  apply closeTree state935 [state915, state933] cert935
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree915
    · exact tree933
  · decide
def state941 := stateFrom [22, 8, 1, 0] 36176034 4477200
def cert941 : SearchTree := .node []
theorem tree941 : Closed state941 := by
  apply closeTree state941 [] cert941
  · simp
  · decide
def state944 := stateFrom [23, 8, 1, 0] 38273170 8685832
def cert944 : SearchTree := .node []
theorem tree944 : Closed state944 := by
  apply closeTree state944 [] cert944
  · simp
  · decide
def state950 := stateFrom [24, 8, 1, 0] 42467466 17106180
def cert950 : SearchTree := .node []
theorem tree950 : Closed state950 := by
  apply closeTree state950 [] cert950
  · simp
  · decide
def state951 := stateFrom [8, 1, 0] 34078850 262400
def cert951 : SearchTree := .node [(2, .node [(9, .node []), (15, .node []), (21, .node [])]), (3, .node []), (4, .node [(5, .node [])]), (5, .node []), (6, .hole 0), (10, .hole 1), (12, .hole 2), (13, .hole 3), (14, .hole 4), (16, .hole 5), (17, .hole 6), (18, .hole 7), (20, .hole 8), (21, .hole 9), (22, .hole 10), (23, .hole 11), (24, .hole 12)]
theorem tree951 : Closed state951 := by
  apply closeTree state951 [state850, state855, state862, state866, state872, state877, state882, state886, state896, state935, state941, state944, state950] cert951
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree850
    · exact tree855
    · exact tree862
    · exact tree866
    · exact tree872
    · exact tree877
    · exact tree882
    · exact tree886
    · exact tree896
    · exact tree935
    · exact tree941
    · exact tree944
    · exact tree950
  · decide
def state1002 := stateFrom [16, 9, 1, 0] 33851650 722560
def cert1002 : SearchTree := .node []
theorem tree1002 : Closed state1002 := by
  apply closeTree state1002 [] cert1002
  · simp
  · decide
def state1015 := stateFrom [19, 9, 1, 0] 33816834 722560
def cert1015 : SearchTree := .node []
theorem tree1015 : Closed state1015 := by
  apply closeTree state1015 [] cert1015
  · simp
  · decide
def state1021 := stateFrom [20, 9, 1, 0] 34341250 1215040
def cert1021 : SearchTree := .node []
theorem tree1021 : Closed state1021 := by
  apply closeTree state1021 [] cert1021
  · simp
  · decide
def state1028 := stateFrom [21, 9, 1, 0] 34865474 2249248
def cert1028 : SearchTree := .node []
theorem tree1028 : Closed state1028 := by
  apply closeTree state1028 [] cert1028
  · simp
  · decide
def state1034 := stateFrom [22, 9, 1, 0] 35914018 4334096
def cert1034 : SearchTree := .node []
theorem tree1034 : Closed state1034 := by
  apply closeTree state1034 [] cert1034
  · simp
  · decide
def state1042 := stateFrom [23, 9, 1, 0] 38011154 8540680
def cert1042 : SearchTree := .node []
theorem tree1042 : Closed state1042 := by
  apply closeTree state1042 [] cert1042
  · simp
  · decide
def state1048 := stateFrom [24, 9, 1, 0] 42205450 16943620
def cert1048 : SearchTree := .node []
theorem tree1048 : Closed state1048 := by
  apply closeTree state1048 [] cert1048
  · simp
  · decide
def state1049 := stateFrom [9, 1, 0] 33816834 131584
def cert1049 : SearchTree := .node [(2, .node [(10, .node [])]), (3, .node []), (7, .node []), (11, .node []), (13, .node []), (14, .node [(22, .node [])]), (16, .hole 0), (19, .hole 1), (20, .hole 2), (21, .hole 3), (22, .hole 4), (23, .hole 5), (24, .hole 6)]
theorem tree1049 : Closed state1049 := by
  apply closeTree state1049 [state1002, state1015, state1021, state1028, state1034, state1042, state1048] cert1049
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1002
    · exact tree1015
    · exact tree1021
    · exact tree1028
    · exact tree1034
    · exact tree1042
    · exact tree1048
  · decide
def state1081 := stateFrom [5, 10, 1, 0] 37880338 2163744
def cert1081 : SearchTree := .node [(6, .node []), (14, .node [])]
theorem tree1081 : Closed state1081 := by
  apply closeTree state1081 [] cert1081
  · simp
  · decide
def state1099 := stateFrom [12, 10, 1, 0] 33720834 16864260
def cert1099 : SearchTree := .node []
theorem tree1099 : Closed state1099 := by
  apply closeTree state1099 [] cert1099
  · simp
  · decide
def state1105 := stateFrom [13, 10, 1, 0] 33706498 8463368
def cert1105 : SearchTree := .node []
theorem tree1105 : Closed state1105 := by
  apply closeTree state1105 [] cert1105
  · simp
  · decide
end E34C.Mixed26
