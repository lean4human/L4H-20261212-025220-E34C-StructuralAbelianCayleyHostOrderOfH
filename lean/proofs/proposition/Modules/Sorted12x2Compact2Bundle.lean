import Sorted12x2Compact0Bundle

namespace E34C.Sorted12x2
set_option maxRecDepth 10000
def state426 := stateFrom [17, 1, 4, 0] 3153968 197378
def cert426 : SearchTree := .node [(12, .node [])]
theorem tree426 : Closed state426 := by
  apply closeTree state426 [] cert426
  · simp
  · decide
def state427 := stateFrom [1, 4, 0] 3145776 2
def cert427 : SearchTree := .node [(6, .node []), (8, .node [(12, .node []), (13, .node [])]), (9, .node [(12, .node []), (13, .node [])]), (12, .hole 0), (13, .hole 1), (16, .hole 2), (17, .hole 3)]
theorem tree427 : Closed state427 := by
  apply closeTree state427 [state420, state422, state424, state426] cert427
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree420
    · exact tree422
    · exact tree424
    · exact tree426
  · decide
def state440 := stateFrom [13, 5, 4, 0] 1180178 2171168
def cert440 : SearchTree := .node [(12, .node [])]
theorem tree440 : Closed state440 := by
  apply closeTree state440 [] cert440
  · simp
  · decide
def state442 := stateFrom [16, 5, 4, 0] 1052690 2171168
def cert442 : SearchTree := .node [(17, .node [])]
theorem tree442 : Closed state442 := by
  apply closeTree state442 [] cert442
  · simp
  · decide
def state447 := stateFrom [17, 5, 4, 0] 1056786 2232864
def cert447 : SearchTree := .node [(9, .node []), (16, .node []), (21, .node [])]
theorem tree447 : Closed state447 := by
  apply closeTree state447 [] cert447
  · simp
  · decide
def state449 := stateFrom [21, 5, 4, 0] 1180178 2162976
def cert449 : SearchTree := .node [(12, .node [])]
theorem tree449 : Closed state449 := by
  apply closeTree state449 [] cert449
  · simp
  · decide
def state450 := stateFrom [5, 4, 0] 1048594 2097184
def cert450 : SearchTree := .node [(6, .node [(7, .node [])]), (8, .node [(9, .node []), (12, .node [])]), (10, .node []), (12, .node [(13, .node [])]), (13, .hole 0), (16, .hole 1), (17, .hole 2), (21, .hole 3)]
theorem tree450 : Closed state450 := by
  apply closeTree state450 [state440, state442, state447, state449] cert450
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree440
    · exact tree442
    · exact tree447
    · exact tree449
  · decide
def state467 := stateFrom [12, 6, 4, 0] 5308692 266304
def cert467 : SearchTree := .node [(10, .node [(14, .node [])]), (14, .node [])]
theorem tree467 : Closed state467 := by
  apply closeTree state467 [] cert467
  · simp
  · decide
def state471 := stateFrom [18, 6, 4, 0] 5260308 266304
def cert471 : SearchTree := .node [(16, .node [])]
theorem tree471 : Closed state471 := by
  apply closeTree state471 [] cert471
  · simp
  · decide
def state472 := stateFrom [6, 4, 0] 5242900 262208
def cert472 : SearchTree := .node [(7, .node [(5, .node [(9, .node [(22, .node []), (23, .node [])])]), (9, .node [])]), (12, .hole 0), (16, .node [(18, .node [])]), (18, .hole 1)]
theorem tree472 : Closed state472 := by
  apply closeTree state472 [state467, state471] cert472
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree467
    · exact tree471
  · decide
def state486 := stateFrom [9, 4, 0] 3145776 131584
def cert486 : SearchTree := .node [(16, .node [(13, .node [])]), (17, .node [(12, .node [])])]
theorem tree486 : Closed state486 := by
  apply closeTree state486 [] cert486
  · simp
  · decide
def state495 := stateFrom [10, 4, 0] 1310800 17408
def cert495 : SearchTree := .node [(12, .node []), (22, .node [(2, .node []), (14, .node []), (16, .node [])])]
theorem tree495 : Closed state495 := by
  apply closeTree state495 [] cert495
  · simp
  · decide
def state496 := stateFrom [12, 4, 0] 1114384 4096
def cert496 : SearchTree := .node []
theorem tree496 : Closed state496 := by
  apply closeTree state496 [] cert496
  · simp
  · decide
def state497 := stateFrom [16, 4, 0] 1052688 65792
def cert497 : SearchTree := .node []
theorem tree497 : Closed state497 := by
  apply closeTree state497 [] cert497
  · simp
  · decide
def state498 := stateFrom [4, 0] 1048592 0
def cert498 : SearchTree := .node [(1, .hole 0), (5, .hole 1), (6, .hole 2), (8, .node [(9, .node [(12, .node []), (13, .node [])]), (10, .node [(14, .node [])]), (16, .node [(1, .node [])])]), (9, .hole 3), (10, .hole 4), (12, .hole 5), (16, .hole 6)]
theorem tree498 : Closed state498 := by
  apply closeTree state498 [state427, state450, state472, state486, state495, state496, state497] cert498
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree427
    · exact tree450
    · exact tree472
    · exact tree486
    · exact tree495
    · exact tree496
    · exact tree497
  · decide
def state508 := stateFrom [12, 1, 5, 0] 3277360 12290
def cert508 : SearchTree := .node [(16, .node [])]
theorem tree508 : Closed state508 := by
  apply closeTree state508 [] cert508
  · simp
  · decide
def state510 := stateFrom [13, 1, 5, 0] 3211568 12290
def cert510 : SearchTree := .node [(17, .node [])]
theorem tree510 : Closed state510 := by
  apply closeTree state510 [] cert510
  · simp
  · decide
def state512 := stateFrom [16, 1, 5, 0] 3153968 197378
def cert512 : SearchTree := .node [(12, .node [])]
theorem tree512 : Closed state512 := by
  apply closeTree state512 [] cert512
  · simp
  · decide
def state514 := stateFrom [17, 1, 5, 0] 3149872 197378
def cert514 : SearchTree := .node [(13, .node [])]
theorem tree514 : Closed state514 := by
  apply closeTree state514 [] cert514
  · simp
  · decide
def state515 := stateFrom [1, 5, 0] 3145776 2
def cert515 : SearchTree := .node [(6, .node []), (8, .node [(12, .node []), (13, .node [])]), (9, .node [(12, .node []), (13, .node [])]), (12, .hole 0), (13, .hole 1), (16, .hole 2), (17, .hole 3)]
theorem tree515 : Closed state515 := by
  apply closeTree state515 [state508, state510, state512, state514] cert515
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree508
    · exact tree510
    · exact tree512
    · exact tree514
  · decide
def state539 := stateFrom [16, 2, 5, 0] 10493992 4277508
def cert539 : SearchTree := .node []
theorem tree539 : Closed state539 := by
  apply closeTree state539 [] cert539
  · simp
  · decide
def state541 := stateFrom [17, 2, 5, 0] 10489896 4360708
def cert541 : SearchTree := .node []
theorem tree541 : Closed state541 := by
  apply closeTree state541 [] cert541
  · simp
  · decide
def state546 := stateFrom [2, 5, 0] 10485800 4194308
def cert546 : SearchTree := .node [(4, .node [(7, .node [])]), (6, .node [(7, .node [])]), (8, .node [(7, .node [])]), (11, .node []), (13, .node []), (16, .hole 0), (17, .hole 1)]
theorem tree546 : Closed state546 := by
  apply closeTree state546 [state539, state541] cert546
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree539
    · exact tree541
  · decide
def state559 := stateFrom [12, 4, 5, 0] 2228770 1118480
def cert559 : SearchTree := .node [(13, .node [])]
theorem tree559 : Closed state559 := by
  apply closeTree state559 [] cert559
  · simp
  · decide
def state561 := stateFrom [13, 4, 5, 0] 2162978 1188368
def cert561 : SearchTree := .node [(12, .node [])]
theorem tree561 : Closed state561 := by
  apply closeTree state561 [] cert561
  · simp
  · decide
def state564 := stateFrom [16, 4, 5, 0] 2105378 1118480
def cert564 : SearchTree := .node [(17, .node [])]
theorem tree564 : Closed state564 := by
  apply closeTree state564 [] cert564
  · simp
  · decide
def state568 := stateFrom [17, 4, 5, 0] 2101282 1188368
def cert568 : SearchTree := .node [(9, .node []), (16, .node []), (20, .node [])]
theorem tree568 : Closed state568 := by
  apply closeTree state568 [] cert568
  · simp
  · decide
def state570 := stateFrom [20, 4, 5, 0] 2228770 1114384
def cert570 : SearchTree := .node [(13, .node [])]
theorem tree570 : Closed state570 := by
  apply closeTree state570 [] cert570
  · simp
  · decide
def state571 := stateFrom [4, 5, 0] 2097186 1048592
def cert571 : SearchTree := .node [(6, .node [(7, .node []), (9, .node [])]), (8, .node [(6, .node []), (9, .node []), (13, .node [])]), (10, .node []), (12, .hole 0), (13, .hole 1), (16, .hole 2), (17, .hole 3), (20, .hole 4)]
theorem tree571 : Closed state571 := by
  apply closeTree state571 [state559, state561, state564, state568, state570] cert571
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree559
    · exact tree561
    · exact tree564
    · exact tree568
    · exact tree570
  · decide
def state587 := stateFrom [8, 6, 5, 0] 10485800 4522308
def cert587 : SearchTree := .node [(7, .node []), (9, .node []), (11, .node [])]
theorem tree587 : Closed state587 := by
  apply closeTree state587 [] cert587
  · simp
  · decide
def state597 := stateFrom [16, 6, 5, 0] 10493992 345408
def cert597 : SearchTree := .node []
theorem tree597 : Closed state597 := by
  apply closeTree state597 [] cert597
  · simp
  · decide
def state599 := stateFrom [17, 6, 5, 0] 10489896 428608
def cert599 : SearchTree := .node []
theorem tree599 : Closed state599 := by
  apply closeTree state599 [] cert599
  · simp
  · decide
def state602 := stateFrom [18, 6, 5, 0] 10520616 266304
def cert602 : SearchTree := .node []
theorem tree602 : Closed state602 := by
  apply closeTree state602 [] cert602
  · simp
  · decide
end E34C.Sorted12x2

namespace E34C.Sorted12x2
set_option maxRecDepth 10000
def state606 := stateFrom [6, 5, 0] 10485800 262208
def cert606 : SearchTree := .node [(7, .node [(4, .node [(9, .node [(22, .node []), (23, .node [])])]), (9, .node [])]), (8, .hole 0), (12, .node []), (13, .node []), (16, .hole 1), (17, .hole 2), (18, .hole 3)]
theorem tree606 : Closed state606 := by
  apply closeTree state606 [state587, state597, state599, state602] cert606
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree587
    · exact tree597
    · exact tree599
    · exact tree602
  · decide
def state620 := stateFrom [16, 8, 5, 0] 2105376 65792
def cert620 : SearchTree := .node [(1, .node []), (12, .node [])]
theorem tree620 : Closed state620 := by
  apply closeTree state620 [] cert620
  · simp
  · decide
def state623 := stateFrom [17, 8, 5, 0] 2101280 197376
def cert623 : SearchTree := .node [(13, .node []), (20, .node [])]
theorem tree623 : Closed state623 := by
  apply closeTree state623 [] cert623
  · simp
  · decide
def state627 := stateFrom [20, 8, 5, 0] 2228768 1118480
def cert627 : SearchTree := .node [(1, .node []), (13, .node [])]
theorem tree627 : Closed state627 := by
  apply closeTree state627 [] cert627
  · simp
  · decide
def state628 := stateFrom [8, 5, 0] 2097184 65792
def cert628 : SearchTree := .node [(9, .node [(12, .node []), (13, .node [])]), (10, .node [(15, .node [])]), (12, .node [(1, .node []), (13, .node [])]), (16, .hole 0), (17, .hole 1), (20, .hole 2)]
theorem tree628 : Closed state628 := by
  apply closeTree state628 [state620, state623, state627] cert628
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree620
    · exact tree623
    · exact tree627
  · decide
def state657 := stateFrom [10, 5, 0] 2621600 17408
def cert657 : SearchTree := .node [(12, .node []), (13, .node []), (16, .node []), (20, .node []), (22, .node [(3, .node []), (15, .node []), (17, .node [])])]
theorem tree657 : Closed state657 := by
  apply closeTree state657 [] cert657
  · simp
  · decide
def state665 := stateFrom [12, 5, 0] 2228768 4096
def cert665 : SearchTree := .node [(13, .node [(4, .node [])]), (16, .node [(1, .node [])]), (20, .node [(1, .node []), (13, .node [])])]
theorem tree665 : Closed state665 := by
  apply closeTree state665 [] cert665
  · simp
  · decide
def state673 := stateFrom [16, 5, 0] 2105376 65792
def cert673 : SearchTree := .node [(17, .node [(4, .node [])]), (20, .node [(1, .node [])])]
theorem tree673 : Closed state673 := by
  apply closeTree state673 [] cert673
  · simp
  · decide
def state674 := stateFrom [17, 5, 0] 2101280 131584
def cert674 : SearchTree := .node []
theorem tree674 : Closed state674 := by
  apply closeTree state674 [] cert674
  · simp
  · decide
def state675 := stateFrom [20, 5, 0] 2228768 1048592
def cert675 : SearchTree := .node []
theorem tree675 : Closed state675 := by
  apply closeTree state675 [] cert675
  · simp
  · decide
def state676 := stateFrom [5, 0] 2097184 0
def cert676 : SearchTree := .node [(1, .hole 0), (2, .hole 1), (4, .hole 2), (6, .hole 3), (8, .hole 4), (9, .node [(16, .node [(12, .node [])]), (17, .node [(13, .node [])])]), (10, .hole 5), (12, .hole 6), (13, .node [(17, .node [(1, .node [])])]), (16, .hole 7), (17, .hole 8), (20, .hole 9)]
theorem tree676 : Closed state676 := by
  apply closeTree state676 [state515, state546, state571, state606, state628, state657, state665, state673, state674, state675] cert676
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree515
    · exact tree546
    · exact tree571
    · exact tree606
    · exact tree628
    · exact tree657
    · exact tree665
    · exact tree673
    · exact tree674
    · exact tree675
  · decide
def state700 := stateFrom [2, 6, 0] 1310800 4194308
def cert700 : SearchTree := .node [(7, .node []), (10, .node [(14, .node []), (22, .node [])]), (12, .node [(8, .node [])]), (14, .node [])]
theorem tree700 : Closed state700 := by
  apply closeTree state700 [] cert700
  · simp
  · decide
def state723 := stateFrom [15, 3, 6, 0] 2490976 8427528
def cert723 : SearchTree := .node []
theorem tree723 : Closed state723 := by
  apply closeTree state723 [] cert723
  · simp
  · decide
def state725 := stateFrom [17, 3, 6, 0] 2394208 8537608
def cert725 : SearchTree := .node []
theorem tree725 : Closed state725 := by
  apply closeTree state725 [] cert725
  · simp
  · decide
def state728 := stateFrom [19, 3, 6, 0] 2367584 8978824
def cert728 : SearchTree := .node [(14, .node []), (22, .node [])]
theorem tree728 : Closed state728 := by
  apply closeTree state728 [] cert728
  · simp
  · decide
def state731 := stateFrom [3, 6, 0] 2359392 8388616
def cert731 : SearchTree := .node [(4, .node []), (7, .node []), (11, .node [(14, .node []), (22, .node [])]), (12, .node [(9, .node [])]), (14, .node []), (15, .hole 0), (17, .hole 1), (19, .hole 2)]
theorem tree731 : Closed state731 := by
  apply closeTree state731 [state723, state725, state728] cert731
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree723
    · exact tree725
    · exact tree728
  · decide
def state747 := stateFrom [14, 4, 6, 0] 4522308 1066000
def cert747 : SearchTree := .node [(20, .node [])]
theorem tree747 : Closed state747 := by
  apply closeTree state747 [] cert747
  · simp
  · decide
def state749 := stateFrom [20, 4, 6, 0] 4473924 1114384
def cert749 : SearchTree := .node []
theorem tree749 : Closed state749 := by
  apply closeTree state749 [] cert749
  · simp
  · decide
def state750 := stateFrom [4, 6, 0] 4456516 1048592
def cert750 : SearchTree := .node [(5, .node []), (7, .node []), (8, .node [(10, .node [])]), (9, .node []), (12, .node [(10, .node [])]), (14, .hole 0), (16, .node []), (20, .hole 1)]
theorem tree750 : Closed state750 := by
  apply closeTree state750 [state747, state749] cert750
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree747
    · exact tree749
  · decide
def state779 := stateFrom [20, 5, 6, 0] 8668232 3277360
def cert779 : SearchTree := .node []
theorem tree779 : Closed state779 := by
  apply closeTree state779 [] cert779
  · simp
  · decide
def state782 := stateFrom [5, 6, 0] 8650824 2097184
def cert782 : SearchTree := .node [(7, .node []), (8, .node []), (9, .node []), (12, .node [(11, .node [])]), (15, .node []), (17, .node []), (19, .node []), (20, .hole 0)]
theorem tree782 : Closed state782 := by
  apply closeTree state782 [state779] cert782
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree779
  · decide
def state793 := stateFrom [15, 7, 6, 0] 393794 625024
def cert793 : SearchTree := .node [(14, .node []), (22, .node [])]
theorem tree793 : Closed state793 := by
  apply closeTree state793 [] cert793
  · simp
  · decide
def state795 := stateFrom [7, 6, 0] 262210 524416
def cert795 : SearchTree := .node [(8, .node []), (9, .node []), (12, .node [(13, .node [])]), (14, .node [(15, .node [])]), (15, .hole 0), (19, .node [])]
theorem tree795 : Closed state795 := by
  apply closeTree state795 [state793] cert795
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree793
  · decide
def state804 := stateFrom [8, 6, 0] 4456516 65792
def cert804 : SearchTree := .node [(12, .node [(10, .node []), (14, .node [])]), (16, .node []), (20, .node [])]
theorem tree804 : Closed state804 := by
  apply closeTree state804 [] cert804
  · simp
  · decide
end E34C.Sorted12x2
