import Sorted35Compact36Bundle

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state21507 := stateFrom [34, 31, 6, 21, 16, 1, 0] 17214505986 16918733052
def cert21507 : SearchTree := .node [(9, .node [(14, .node [(29, .node [])]), (33, .node [(8, .node [])])]), (14, .hole 0), (19, .hole 1), (24, .node [(33, .node [(23, .node [])])]), (33, .hole 2)]
theorem tree21507 : Closed state21507 := by
  apply closeTree state21507 [state21494, state21501, state21506] cert21507
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree21494
    · exact tree21501
    · exact tree21506
  · decide
def state21508 := stateFrom [31, 6, 21, 16, 1, 0] 17214505986 3760799856
def cert21508 : SearchTree := .node [(9, .node [(19, .node [])]), (10, .node [(9, .node [])]), (24, .node [(14, .node [])]), (25, .node [(24, .node [])]), (34, .hole 0)]
theorem tree21508 : Closed state21508 := by
  apply closeTree state21508 [state21507] cert21508
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree21507
  · decide
def state21510 := stateFrom [6, 21, 16, 1, 0] 17214505986 1613316192
def cert21510 : SearchTree := .node [(17, .node []), (31, .hole 0)]
theorem tree21510 : Closed state21510 := by
  apply closeTree state21510 [state21508] cert21510
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree21508
  · decide
def state21558 := stateFrom [17, 21, 16, 1, 0] 19328434194 1076838432
def cert21558 : SearchTree := .node [(18, .node []), (19, .node [])]
theorem tree21558 : Closed state21558 := by
  apply closeTree state21558 [] cert21558
  · simp
  · decide
def state21583 := stateFrom [18, 21, 16, 1, 0] 30065852430 1076838432
def cert21583 : SearchTree := .node [(19, .node [(32, .node [(12, .node [(30, .node [])]), (29, .node []), (30, .node [])])])]
theorem tree21583 : Closed state21583 := by
  apply closeTree state21583 [] cert21583
  · simp
  · decide
def state21600 := stateFrom [22, 21, 16, 1, 0] 17717821506 1080647712
def cert21600 : SearchTree := .node [(31, .node [])]
theorem tree21600 : Closed state21600 := by
  apply closeTree state21600 [] cert21600
  · simp
  · decide
def state21608 := stateFrom [24, 21, 16, 1, 0] 21610135818 1101617184
def cert21608 : SearchTree := .node []
theorem tree21608 : Closed state21608 := by
  apply closeTree state21608 [] cert21608
  · simp
  · decide
def state21611 := stateFrom [25, 21, 16, 1, 0] 19395543570 1126779936
def cert21611 : SearchTree := .node []
theorem tree21611 : Closed state21611 := by
  apply closeTree state21611 [] cert21611
  · simp
  · decide
def state21613 := stateFrom [27, 21, 16, 1, 0] 17734600770 1277772576
def cert21613 : SearchTree := .node []
theorem tree21613 : Closed state21613 := by
  apply closeTree state21613 [] cert21613
  · simp
  · decide
def state21616 := stateFrom [29, 21, 16, 1, 0] 17319371010 1881751776
def cert21616 : SearchTree := .node []
theorem tree21616 : Closed state21616 := by
  apply closeTree state21616 [] cert21616
  · simp
  · decide
def state21617 := stateFrom [31, 21, 16, 1, 0] 17214505986 3223928880
def cert21617 : SearchTree := .node []
theorem tree21617 : Closed state21617 := by
  apply closeTree state21617 [] cert21617
  · simp
  · decide
def state21618 := stateFrom [33, 21, 16, 1, 0] 17189736450 13961347116
def cert21618 : SearchTree := .node []
theorem tree21618 : Closed state21618 := by
  apply closeTree state21618 [] cert21618
  · simp
  · decide
def state21619 := stateFrom [21, 16, 1, 0] 17180950530 1076445216
def cert21619 : SearchTree := .node [(3, .node []), (4, .node []), (6, .hole 0), (9, .node []), (10, .node []), (12, .node []), (14, .node []), (17, .hole 1), (18, .hole 2), (19, .node []), (22, .hole 3), (23, .node []), (24, .hole 4), (25, .hole 5), (27, .hole 6), (29, .hole 7), (31, .hole 8), (33, .hole 9)]
theorem tree21619 : Closed state21619 := by
  apply closeTree state21619 [state21510, state21558, state21583, state21600, state21608, state21611, state21613, state21616, state21617, state21618] cert21619
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree21510
    · exact tree21558
    · exact tree21583
    · exact tree21600
    · exact tree21608
    · exact tree21611
    · exact tree21613
    · exact tree21616
    · exact tree21617
    · exact tree21618
  · decide
def state21683 := stateFrom [34, 30, 23, 22, 16, 1, 0] 17585717634 12378388596
def cert21683 : SearchTree := .node [(6, .node []), (13, .node [])]
theorem tree21683 : Closed state21683 := by
  apply closeTree state21683 [] cert21683
  · simp
  · decide
def state21684 := stateFrom [30, 23, 22, 16, 1, 0] 17585717634 1623797856
def cert21684 : SearchTree := .node [(20, .node [(6, .node []), (13, .node [])]), (27, .node [(6, .node []), (13, .node [])]), (34, .hole 0)]
theorem tree21684 : Closed state21684 := by
  apply closeTree state21684 [state21683] cert21684
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree21683
  · decide
def state21687 := stateFrom [23, 22, 16, 1, 0] 17451499650 550056000
def cert21687 : SearchTree := .node [(30, .hole 0)]
theorem tree21687 : Closed state21687 := by
  apply closeTree state21687 [state21684] cert21687
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree21684
  · decide
def state21695 := stateFrom [22, 16, 1, 0] 17183064066 541663296
def cert21695 : SearchTree := .node [(7, .node []), (17, .node []), (19, .node []), (23, .hole 0), (30, .node []), (31, .node [])]
theorem tree21695 : Closed state21695 := by
  apply closeTree state21695 [state21687] cert21695
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree21687
  · decide
def state21723 := stateFrom [23, 16, 1, 0] 17185153026 277418112
def cert21723 : SearchTree := .node [(3, .node []), (10, .node []), (17, .node []), (24, .node []), (31, .node [])]
theorem tree21723 : Closed state21723 := by
  apply closeTree state21723 [] cert21723
  · simp
  · decide
def state21776 := stateFrom [24, 16, 1, 0] 17189343234 151587072
def cert21776 : SearchTree := .node [(3, .node []), (4, .node []), (9, .node []), (17, .node []), (25, .node []), (28, .node []), (31, .node []), (33, .node [])]
theorem tree21776 : Closed state21776 := by
  apply closeTree state21776 [] cert21776
  · simp
  · decide
def state21826 := stateFrom [25, 16, 1, 0] 17197729794 101254656
def cert21826 : SearchTree := .node [(3, .node []), (5, .node []), (10, .node []), (14, .node []), (17, .node []), (27, .node []), (31, .node [])]
theorem tree21826 : Closed state21826 := by
  apply closeTree state21826 [] cert21826
  · simp
  · decide
def state21869 := stateFrom [20, 17, 7, 27, 16, 1, 0] 17281615362 7403940312
def cert21869 : SearchTree := .node [(5, .node []), (19, .node [(30, .node [])]), (30, .node [])]
theorem tree21869 : Closed state21869 := by
  apply closeTree state21869 [] cert21869
  · simp
  · decide
def state21884 := stateFrom [17, 7, 27, 16, 1, 0] 17281615362 957286848
def cert21884 : SearchTree := .node [(5, .node []), (9, .node [(19, .node []), (24, .node [])]), (20, .hole 0), (30, .node []), (34, .node [(19, .node []), (24, .node [])])]
theorem tree21884 : Closed state21884 := by
  apply closeTree state21884 [state21869] cert21884
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree21869
  · decide
def state21889 := stateFrom [7, 27, 16, 1, 0] 17248059906 956893632
def cert21889 : SearchTree := .node [(17, .hole 0)]
theorem tree21889 : Closed state21889 := by
  apply closeTree state21889 [state21884] cert21889
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree21884
  · decide
def state21924 := stateFrom [27, 16, 1, 0] 17248059906 151587072
def cert21924 : SearchTree := .node [(4, .node []), (6, .node []), (7, .hole 0), (12, .node []), (17, .node []), (18, .node []), (25, .node []), (28, .node [])]
theorem tree21924 : Closed state21924 := by
  apply closeTree state21924 [state21889] cert21924
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree21889
  · decide
def state21962 := stateFrom [28, 16, 1, 0] 17315168514 277418112
def cert21962 : SearchTree := .node [(13, .node []), (17, .node []), (22, .node []), (24, .node []), (29, .node []), (31, .node [])]
theorem tree21962 : Closed state21962 := by
  apply closeTree state21962 [] cert21962
  · simp
  · decide
def state22000 := stateFrom [20, 30, 9, 29, 16, 1, 0] 17451499650 4014550896
def cert22000 : SearchTree := .node [(5, .node [(13, .node [])]), (6, .node []), (13, .node [(19, .node [])]), (19, .node []), (27, .node [])]
theorem tree22000 : Closed state22000 := by
  apply closeTree state22000 [] cert22000
  · simp
  · decide
end E34C.Sorted35

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state22015 := stateFrom [34, 30, 9, 29, 16, 1, 0] 17451499650 12588099444
def cert22015 : SearchTree := .node [(6, .node []), (13, .node [(19, .node [])]), (19, .node []), (27, .node []), (33, .node [])]
theorem tree22015 : Closed state22015 := by
  apply closeTree state22015 [] cert22015
  · simp
  · decide
def state22016 := stateFrom [30, 9, 29, 16, 1, 0] 17451499650 1816732512
def cert22016 : SearchTree := .node [(7, .node [(6, .node []), (27, .node [])]), (20, .hole 0), (34, .hole 1)]
theorem tree22016 : Closed state22016 := by
  apply closeTree state22016 [state22000, state22015] cert22016
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree22000
    · exact tree22015
  · decide
def state22018 := stateFrom [9, 29, 16, 1, 0] 17449386114 742990656
def cert22018 : SearchTree := .node [(30, .hole 0)]
theorem tree22018 : Closed state22018 := by
  apply closeTree state22018 [state22016] cert22018
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree22016
  · decide
def state22045 := stateFrom [29, 16, 1, 0] 17449386114 541663296
def cert22045 : SearchTree := .node [(9, .hole 0), (14, .node []), (30, .node [(31, .node [(7, .node [])])]), (31, .node [])]
theorem tree22045 : Closed state22045 := by
  apply closeTree state22045 [state22018] cert22045
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree22018
  · decide
def state22109 := stateFrom [22, 30, 16, 1, 0] 17852039490 1080647712
def cert22109 : SearchTree := .node [(23, .node [(6, .node [(13, .node [])]), (20, .node [(13, .node [])]), (27, .node []), (34, .node [])])]
theorem tree22109 : Closed state22109 := by
  apply closeTree state22109 [] cert22109
  · simp
  · decide
def state22130 := stateFrom [30, 16, 1, 0] 17717821506 1076445216
def cert22130 : SearchTree := .node [(5, .node []), (10, .node []), (17, .node []), (22, .hole 0), (23, .node [(24, .node []), (31, .node [])]), (24, .node []), (31, .node [])]
theorem tree22130 : Closed state22130 := by
  apply closeTree state22130 [state22109] cert22130
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree22109
  · decide
def state22188 := stateFrom [30, 17, 12, 32, 16, 1, 0] 20402176050 13454243916
def cert22188 : SearchTree := .node [(10, .node [(26, .node [])]), (25, .node []), (26, .node [])]
theorem tree22188 : Closed state22188 := by
  apply closeTree state22188 [] cert22188
  · simp
  · decide
def state22190 := stateFrom [17, 12, 32, 16, 1, 0] 20402176050 4321122312
def cert22190 : SearchTree := .node [(4, .node [(3, .node [(19, .node [(23, .node [])])]), (19, .node [])]), (30, .hole 0)]
theorem tree22190 : Closed state22190 := by
  apply closeTree state22190 [state22188] cert22190
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree22188
  · decide
def state22196 := stateFrom [12, 32, 16, 1, 0] 19328434194 4320729096
def cert22196 : SearchTree := .node [(17, .hole 0)]
theorem tree22196 : Closed state22196 := by
  apply closeTree state22196 [state22190] cert22196
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree22190
  · decide
def state22236 := stateFrom [18, 32, 16, 1, 0] 27920482326 4295950344
def cert22236 : SearchTree := .node []
theorem tree22236 : Closed state22236 := by
  apply closeTree state22236 [] cert22236
  · simp
  · decide
def state22241 := stateFrom [24, 32, 16, 1, 0] 19462652178 4320729096
def cert22241 : SearchTree := .node []
theorem tree22241 : Closed state22241 := by
  apply closeTree state22241 [] cert22241
  · simp
  · decide
def state22246 := stateFrom [28, 32, 16, 1, 0] 19336826898 4698210696
def cert22246 : SearchTree := .node []
theorem tree22246 : Closed state22246 := by
  apply closeTree state22246 [] cert22246
  · simp
  · decide
def state22247 := stateFrom [30, 32, 16, 1, 0] 27920482326 5906169960
def cert22247 : SearchTree := .node []
theorem tree22247 : Closed state22247 := by
  apply closeTree state22247 [] cert22247
  · simp
  · decide
def state22248 := stateFrom [33, 32, 16, 1, 0] 19328827410 12885491724
def cert22248 : SearchTree := .node []
theorem tree22248 : Closed state22248 := by
  apply closeTree state22248 [] cert22248
  · simp
  · decide
def state22249 := stateFrom [32, 16, 1, 0] 19328434194 4295557128
def cert22249 : SearchTree := .node [(6, .node []), (9, .node []), (11, .node []), (12, .hole 0), (14, .node []), (17, .node [(18, .node []), (24, .node []), (28, .node [])]), (18, .hole 1), (24, .hole 2), (28, .hole 3), (30, .hole 4), (33, .hole 5)]
theorem tree22249 : Closed state22249 := by
  apply closeTree state22249 [state22196, state22236, state22241, state22246, state22247, state22248] cert22249
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree22196
    · exact tree22236
    · exact tree22241
    · exact tree22246
    · exact tree22247
    · exact tree22248
  · decide
def state22277 := stateFrom [33, 16, 1, 0] 21475917834 8590917636
def cert22277 : SearchTree := .node [(13, .node []), (19, .node []), (30, .node [])]
theorem tree22277 : Closed state22277 := by
  apply closeTree state22277 [] cert22277
  · simp
  · decide
def state22278 := stateFrom [16, 1, 0] 17180950530 589824
def cert22278 : SearchTree := .node [(19, .node [(4, .node []), (14, .node []), (31, .node []), (33, .node [])]), (21, .hole 0), (22, .hole 1), (23, .hole 2), (24, .hole 3), (25, .hole 4), (27, .hole 5), (28, .hole 6), (29, .hole 7), (30, .hole 8), (32, .hole 9), (33, .hole 10)]
theorem tree22278 : Closed state22278 := by
  apply closeTree state22278 [state21619, state21695, state21723, state21776, state21826, state21924, state21962, state22045, state22130, state22249, state22277] cert22278
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree21619
    · exact tree21695
    · exact tree21723
    · exact tree21776
    · exact tree21826
    · exact tree21924
    · exact tree21962
    · exact tree22045
    · exact tree22130
    · exact tree22249
    · exact tree22277
  · decide
def state22329 := stateFrom [7, 20, 17, 1, 0] 17218216962 5101748424
def cert22329 : SearchTree := .node []
theorem tree22329 : Closed state22329 := by
  apply closeTree state22329 [] cert22329
  · simp
  · decide
def state22336 := stateFrom [8, 20, 17, 1, 0] 17255961090 4699095432
def cert22336 : SearchTree := .node []
theorem tree22336 : Closed state22336 := by
  apply closeTree state22336 [] cert22336
  · simp
  · decide
def state22344 := stateFrom [11, 20, 17, 1, 0] 17784439362 4346776584
def cert22344 : SearchTree := .node []
theorem tree22344 : Closed state22344 := by
  apply closeTree state22344 [] cert22344
  · simp
  · decide
def state22351 := stateFrom [12, 20, 17, 1, 0] 18388418850 4321613832
def cert22351 : SearchTree := .node []
theorem tree22351 : Closed state22351 := by
  apply closeTree state22351 [] cert22351
  · simp
  · decide
def state22357 := stateFrom [13, 20, 17, 1, 0] 19596378258 4309037064
def cert22357 : SearchTree := .node []
theorem tree22357 : Closed state22357 := by
  apply closeTree state22357 [] cert22357
  · simp
  · decide
def state22362 := stateFrom [15, 20, 17, 1, 0] 26844135462 4298555400
def cert22362 : SearchTree := .node []
theorem tree22362 : Closed state22362 := by
  apply closeTree state22362 [] cert22362
  · simp
  · decide
def state22369 := stateFrom [18, 20, 17, 1, 0] 25770393606 4296441864
def cert22369 : SearchTree := .node []
theorem tree22369 : Closed state22369 := by
  apply closeTree state22369 [] cert22369
  · simp
  · decide
def state22376 := stateFrom [21, 20, 17, 1, 0] 19327942674 4298555400
def cert22376 : SearchTree := .node []
theorem tree22376 : Closed state22376 := by
  apply closeTree state22376 [] cert22376
  · simp
  · decide
def state22379 := stateFrom [22, 20, 17, 1, 0] 26844135462 4302757896
def cert22379 : SearchTree := .node []
theorem tree22379 : Closed state22379 := by
  apply closeTree state22379 [] cert22379
  · simp
  · decide
def state22382 := stateFrom [24, 20, 17, 1, 0] 19596378258 4321613832
def cert22382 : SearchTree := .node []
theorem tree22382 : Closed state22382 := by
  apply closeTree state22382 [] cert22382
  · simp
  · decide
def state22385 := stateFrom [25, 20, 17, 1, 0] 18388418850 4346776584
def cert22385 : SearchTree := .node []
theorem tree22385 : Closed state22385 := by
  apply closeTree state22385 [] cert22385
  · simp
  · decide
def state22387 := stateFrom [27, 20, 17, 1, 0] 17482450050 4497769224
def cert22387 : SearchTree := .node []
theorem tree22387 : Closed state22387 := by
  apply closeTree state22387 [] cert22387
  · simp
  · decide
def state22390 := stateFrom [30, 20, 17, 1, 0] 17218216962 5907054696
def cert22390 : SearchTree := .node []
theorem tree22390 : Closed state22390 := by
  apply closeTree state22390 [] cert22390
  · simp
  · decide
def state22392 := stateFrom [33, 20, 17, 1, 0] 17184661506 12886376460
def cert22392 : SearchTree := .node []
theorem tree22392 : Closed state22392 := by
  apply closeTree state22392 [] cert22392
  · simp
  · decide
def state22393 := stateFrom [20, 17, 1, 0] 17180459010 4296441864
def cert22393 : SearchTree := .node [(4, .node [(18, .node []), (33, .node [(13, .node [(12, .node [])]), (22, .node [(28, .node [])]), (29, .node [])])]), (7, .hole 0), (8, .hole 1), (11, .hole 2), (12, .hole 3), (13, .hole 4), (15, .hole 5), (18, .hole 6), (21, .hole 7), (22, .hole 8), (24, .hole 9), (25, .hole 10), (27, .hole 11), (30, .hole 12), (33, .hole 13)]
theorem tree22393 : Closed state22393 := by
  apply closeTree state22393 [state22329, state22336, state22344, state22351, state22357, state22362, state22369, state22376, state22379, state22382, state22385, state22387, state22390, state22392] cert22393
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree22329
    · exact tree22336
    · exact tree22344
    · exact tree22351
    · exact tree22357
    · exact tree22362
    · exact tree22369
    · exact tree22376
    · exact tree22379
    · exact tree22382
    · exact tree22385
    · exact tree22387
    · exact tree22390
    · exact tree22392
  · decide
def state22476 := stateFrom [22, 17, 1, 0] 17182572546 1078337568
def cert22476 : SearchTree := .node [(3, .node []), (8, .node []), (18, .node []), (23, .node []), (24, .node []), (33, .node [])]
theorem tree22476 : Closed state22476 := by
  apply closeTree state22476 [] cert22476
  · simp
  · decide
def state22539 := stateFrom [23, 17, 1, 0] 17184661506 545656896
def cert22539 : SearchTree := .node [(3, .node []), (4, .node []), (7, .node []), (10, .node []), (18, .node []), (24, .node []), (30, .node []), (33, .node [])]
theorem tree22539 : Closed state22539 := by
  apply closeTree state22539 [] cert22539
  · simp
  · decide
def state22594 := stateFrom [32, 24, 17, 1, 0] 17324151042 6728059032
def cert22594 : SearchTree := .node []
theorem tree22594 : Closed state22594 := by
  apply closeTree state22594 [] cert22594
  · simp
  · decide
def state22595 := stateFrom [33, 24, 17, 1, 0] 17255961090 13170509964
def cert22595 : SearchTree := .node []
theorem tree22595 : Closed state22595 := by
  apply closeTree state22595 [] cert22595
  · simp
  · decide
def state22596 := stateFrom [24, 17, 1, 0] 17188851714 285608064
def cert22596 : SearchTree := .node [(3, .node []), (5, .node [(32, .node [])]), (8, .node []), (11, .node []), (18, .node []), (25, .node []), (29, .node []), (32, .hole 0), (33, .hole 1)]
theorem tree22596 : Closed state22596 := by
  apply closeTree state22596 [state22594, state22595] cert22596
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree22594
    · exact tree22595
  · decide
def state22627 := stateFrom [25, 17, 1, 0] 17197238274 168166656
def cert22627 : SearchTree := .node [(6, .node []), (14, .node []), (18, .node []), (28, .node [])]
theorem tree22627 : Closed state22627 := by
  apply closeTree state22627 [] cert22627
  · simp
  · decide
end E34C.Sorted35
