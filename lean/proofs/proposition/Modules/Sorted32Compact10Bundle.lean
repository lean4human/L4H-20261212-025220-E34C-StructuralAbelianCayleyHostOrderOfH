import Sorted32Compact8Bundle

namespace E34C.Sorted32
set_option maxRecDepth 10000
def state6298 := stateFrom [27, 8, 1, 0] 2248147138 151527712
def cert6298 : SearchTree := .node [(9, .node []), (15, .node []), (28, .node [])]
theorem tree6298 : Closed state6298 := by
  apply closeTree state6298 [] cert6298
  · simp
  · decide
def state6321 := stateFrom [28, 8, 1, 0] 2315255970 286265616
def cert6321 : SearchTree := .node [(3, .node []), (21, .node [])]
theorem tree6321 : Closed state6321 := by
  apply closeTree state6321 [] cert6321
  · simp
  · decide
def state6343 := stateFrom [29, 8, 1, 0] 2449473682 555747592
def cert6343 : SearchTree := .node [(9, .node []), (22, .node []), (30, .node [])]
theorem tree6343 : Closed state6343 := by
  apply closeTree state6343 [] cert6343
  · simp
  · decide
def state6362 := stateFrom [30, 8, 1, 0] 2717909130 1094714628
def cert6362 : SearchTree := .node [(5, .node [])]
theorem tree6362 : Closed state6362 := by
  apply closeTree state6362 [] cert6362
  · simp
  · decide
def state6363 := stateFrom [8, 1, 0] 2181038210 16777472
def cert6363 : SearchTree := .node [(10, .node [(17, .node [])]), (11, .node [(9, .node []), (18, .node [])]), (12, .node [(5, .node []), (19, .node [])]), (13, .hole 0), (14, .hole 1), (16, .hole 2), (17, .hole 3), (18, .hole 4), (19, .hole 5), (20, .hole 6), (21, .hole 7), (22, .hole 8), (23, .hole 9), (24, .hole 10), (26, .hole 11), (27, .hole 12), (28, .hole 13), (29, .hole 14), (30, .hole 15)]
theorem tree6363 : Closed state6363 := by
  apply closeTree state6363 [state5876, state5932, state5972, state6014, state6031, state6045, state6079, state6147, state6169, state6188, state6226, state6276, state6298, state6321, state6343, state6362] cert6363
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree5876
    · exact tree5932
    · exact tree5972
    · exact tree6014
    · exact tree6031
    · exact tree6045
    · exact tree6079
    · exact tree6147
    · exact tree6169
    · exact tree6188
    · exact tree6226
    · exact tree6276
    · exact tree6298
    · exact tree6321
    · exact tree6343
    · exact tree6362
  · decide
def state6424 := stateFrom [13, 9, 1, 0] 2165313794 277357072
def cert6424 : SearchTree := .node [(11, .node []), (29, .node [])]
theorem tree6424 : Closed state6424 := by
  apply closeTree state6424 [] cert6424
  · simp
  · decide
def state6439 := stateFrom [14, 9, 1, 0] 2164793602 142885408
def cert6439 : SearchTree := .node [(22, .node [])]
theorem tree6439 : Closed state6439 := by
  apply closeTree state6439 [] cert6439
  · simp
  · decide
def state6479 := stateFrom [15, 9, 1, 0] 2164539650 75661888
def cert6479 : SearchTree := .node [(16, .node [(23, .node [(18, .node [(11, .node [])])])]), (17, .node []), (23, .node []), (28, .node [])]
theorem tree6479 : Closed state6479 := by
  apply closeTree state6479 [] cert6479
  · simp
  · decide
def state6507 := stateFrom [16, 9, 1, 0] 2164424962 42009216
def cert6507 : SearchTree := .node [(10, .node []), (26, .node [])]
theorem tree6507 : Closed state6507 := by
  apply closeTree state6507 [] cert6507
  · simp
  · decide
def state6543 := stateFrom [15, 26, 10, 18, 9, 1, 0] 2164490498 786714344
def cert6543 : SearchTree := .node [(7, .node [(14, .node []), (30, .node [])]), (14, .node [(23, .node [])]), (23, .node [(30, .node [])]), (30, .node [])]
theorem tree6543 : Closed state6543 := by
  apply closeTree state6543 [] cert6543
  · simp
  · decide
def state6565 := stateFrom [31, 26, 10, 18, 9, 1, 0] 2164490498 1324117732
def cert6565 : SearchTree := .node [(7, .node [(14, .node []), (30, .node [])]), (14, .node [(23, .node [])]), (23, .node [(30, .node [])]), (30, .node [])]
theorem tree6565 : Closed state6565 := by
  apply closeTree state6565 [] cert6565
  · simp
  · decide
def state6566 := stateFrom [26, 10, 18, 9, 1, 0] 2164490498 113526464
def cert6566 : SearchTree := .node [(15, .hole 0), (31, .hole 1)]
theorem tree6566 : Closed state6566 := by
  apply closeTree state6566 [state6543, state6565] cert6566
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree6543
    · exact tree6565
  · decide
def state6569 := stateFrom [10, 18, 9, 1, 0] 2164424962 12862976
def cert6569 : SearchTree := .node [(26, .hole 0)]
theorem tree6569 : Closed state6569 := by
  apply closeTree state6569 [state6566] cert6569
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6566
  · decide
def state6589 := stateFrom [18, 9, 1, 0] 2164424962 8667648
def cert6589 : SearchTree := .node [(3, .node []), (10, .hole 0), (11, .node []), (19, .node []), (26, .node [])]
theorem tree6589 : Closed state6589 := by
  apply closeTree state6589 [state6569] cert6589
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6569
  · decide
def state6606 := stateFrom [19, 9, 1, 0] 2164539650 13116928
def cert6606 : SearchTree := .node [(17, .node []), (23, .node []), (27, .node [])]
theorem tree6606 : Closed state6606 := by
  apply closeTree state6606 [] cert6606
  · simp
  · decide
def state6619 := stateFrom [20, 9, 1, 0] 2164793602 11540992
def cert6619 : SearchTree := .node [(28, .node [])]
theorem tree6619 : Closed state6619 := by
  apply closeTree state6619 [] cert6619
  · simp
  · decide
def state6645 := stateFrom [22, 9, 1, 0] 2166360322 13116928
def cert6645 : SearchTree := .node [(10, .node [(30, .node [])]), (30, .node [])]
theorem tree6645 : Closed state6645 := by
  apply closeTree state6645 [] cert6645
  · simp
  · decide
def state6671 := stateFrom [23, 9, 1, 0] 2168456450 8667648
def cert6671 : SearchTree := .node [(7, .node []), (16, .node []), (17, .node []), (19, .node [])]
theorem tree6671 : Closed state6671 := by
  apply closeTree state6671 [] cert6671
  · simp
  · decide
def state6731 := stateFrom [26, 25, 9, 1, 0] 2164424962 109118144
def cert6731 : SearchTree := .node []
theorem tree6731 : Closed state6731 := by
  apply closeTree state6731 [] cert6731
  · simp
  · decide
def state6733 := stateFrom [27, 25, 9, 1, 0] 3238281478 243335904
def cert6733 : SearchTree := .node []
theorem tree6733 : Closed state6733 := by
  apply closeTree state6733 [] cert6733
  · simp
  · decide
def state6736 := stateFrom [25, 9, 1, 0] 2164261122 42009216
def cert6736 : SearchTree := .node [(3, .node []), (7, .node []), (10, .node []), (11, .node []), (15, .node []), (17, .node []), (19, .node []), (23, .node []), (26, .hole 0), (27, .hole 1)]
theorem tree6736 : Closed state6736 := by
  apply closeTree state6736 [state6731, state6733] cert6736
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree6731
    · exact tree6733
  · decide
def state6761 := stateFrom [26, 9, 1, 0] 2197815682 75661888
def cert6761 : SearchTree := .node [(10, .node []), (16, .node []), (19, .node []), (27, .node [])]
theorem tree6761 : Closed state6761 := by
  apply closeTree state6761 [] cert6761
  · simp
  · decide
def state6782 := stateFrom [27, 9, 1, 0] 2231370050 142885408
def cert6782 : SearchTree := .node [(3, .node []), (10, .node [])]
theorem tree6782 : Closed state6782 := by
  apply closeTree state6782 [] cert6782
  · simp
  · decide
def state6806 := stateFrom [28, 9, 1, 0] 2298478882 277357072
def cert6806 : SearchTree := .node [(4, .node []), (10, .node []), (29, .node [])]
theorem tree6806 : Closed state6806 := by
  apply closeTree state6806 [] cert6806
  · simp
  · decide
def state6823 := stateFrom [29, 9, 1, 0] 2432696594 546312712
def cert6823 : SearchTree := .node [(13, .node [])]
theorem tree6823 : Closed state6823 := by
  apply closeTree state6823 [] cert6823
  · simp
  · decide
def state6848 := stateFrom [30, 9, 1, 0] 2701132042 1084230148
def cert6848 : SearchTree := .node [(6, .node []), (10, .node [])]
theorem tree6848 : Closed state6848 := by
  apply closeTree state6848 [] cert6848
  · simp
  · decide
def state6849 := stateFrom [9, 1, 0] 2164261122 8389120
def cert6849 : SearchTree := .node [(11, .node [(19, .node []), (26, .node [])]), (12, .node [(10, .node []), (13, .node []), (20, .node [])]), (13, .hole 0), (14, .hole 1), (15, .hole 2), (16, .hole 3), (18, .hole 4), (19, .hole 5), (20, .hole 6), (22, .hole 7), (23, .hole 8), (25, .hole 9), (26, .hole 10), (27, .hole 11), (28, .hole 12), (29, .hole 13), (30, .hole 14)]
theorem tree6849 : Closed state6849 := by
  apply closeTree state6849 [state6424, state6439, state6479, state6507, state6589, state6606, state6619, state6645, state6671, state6736, state6761, state6782, state6806, state6823, state6848] cert6849
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree6424
    · exact tree6439
    · exact tree6479
    · exact tree6507
    · exact tree6589
    · exact tree6606
    · exact tree6619
    · exact tree6645
    · exact tree6671
    · exact tree6736
    · exact tree6761
    · exact tree6782
    · exact tree6806
    · exact tree6823
    · exact tree6848
  · decide
def state6924 := stateFrom [14, 10, 1, 0] 2156405250 272909328
def cert6924 : SearchTree := .node [(11, .node []), (15, .node [])]
theorem tree6924 : Closed state6924 := by
  apply closeTree state6924 [] cert6924
  · simp
  · decide
def state6961 := stateFrom [29, 15, 10, 1, 0] 2156683778 943883320
def cert6961 : SearchTree := .node []
theorem tree6961 : Closed state6961 := by
  apply closeTree state6961 [] cert6961
  · simp
  · decide
def state6962 := stateFrom [15, 10, 1, 0] 2156151298 138576928
def cert6962 : SearchTree := .node [(6, .node []), (11, .node []), (28, .node [(29, .node [(13, .node []), (18, .node [(4, .node []), (17, .node [])])])]), (29, .hole 0)]
theorem tree6962 : Closed state6962 := by
  apply closeTree state6962 [state6961] cert6962
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree6961
  · decide
def state7029 := stateFrom [22, 23, 26, 18, 17, 10, 1, 0] 2172715778 1048509688
def cert7029 : SearchTree := .node []
theorem tree7029 : Closed state7029 := by
  apply closeTree state7029 [] cert7029
  · simp
  · decide
end E34C.Sorted32

namespace E34C.Sorted32
set_option maxRecDepth 10000
def state7030 := stateFrom [23, 26, 18, 17, 10, 1, 0] 2172715778 776922344
def cert7030 : SearchTree := .node [(7, .node [(14, .node [(6, .node [])]), (22, .node [(30, .node [])])]), (14, .node []), (15, .node [(22, .node [])]), (22, .hole 0)]
theorem tree7030 : Closed state7030 := by
  apply closeTree state7030 [state7029] cert7030
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree7029
  · decide
def state7047 := stateFrom [30, 31, 26, 18, 17, 10, 1, 0] 2172715778 2122251516
def cert7047 : SearchTree := .node []
theorem tree7047 : Closed state7047 := by
  apply closeTree state7047 [] cert7047
  · simp
  · decide
def state7048 := stateFrom [31, 26, 18, 17, 10, 1, 0] 2172715778 1315892452
def cert7048 : SearchTree := .node [(7, .node [(22, .node [])]), (15, .node [(22, .node [(14, .node [])]), (30, .node [(6, .node [])])]), (22, .node []), (30, .hole 0)]
theorem tree7048 : Closed state7048 := by
  apply closeTree state7048 [state7047] cert7048
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree7047
  · decide
def state7049 := stateFrom [26, 18, 17, 10, 1, 0] 2172715778 105301184
def cert7049 : SearchTree := .node [(23, .hole 0), (31, .hole 1)]
theorem tree7049 : Closed state7049 := by
  apply closeTree state7049 [state7030, state7048] cert7049
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree7030
    · exact tree7048
  · decide
def state7052 := stateFrom [18, 17, 10, 1, 0] 2172715778 38192256
def cert7052 : SearchTree := .node [(19, .node []), (26, .hole 0)]
theorem tree7052 : Closed state7052 := by
  apply closeTree state7052 [state7049] cert7052
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree7049
  · decide
def state7062 := stateFrom [17, 10, 1, 0] 2155938306 37913728
def cert7062 : SearchTree := .node [(8, .node []), (11, .node []), (18, .hole 0), (19, .node []), (26, .node [])]
theorem tree7062 : Closed state7062 := by
  apply closeTree state7062 [state7052] cert7062
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree7052
  · decide
def state7100 := stateFrom [18, 10, 1, 0] 2156036610 21251328
def cert7100 : SearchTree := .node [(3, .node [(19, .node [])]), (11, .node [(27, .node [])]), (19, .node []), (27, .node [])]
theorem tree7100 : Closed state7100 := by
  apply closeTree state7100 [] cert7100
  · simp
  · decide
def state7142 := stateFrom [20, 10, 1, 0] 2156405250 5248000
def cert7142 : SearchTree := .node [(6, .node []), (7, .node []), (11, .node [(29, .node [])]), (15, .node []), (29, .node [])]
theorem tree7142 : Closed state7142 := by
  apply closeTree state7142 [] cert7142
  · simp
  · decide
def state7173 := stateFrom [21, 10, 1, 0] 2156925442 6294528
def cert7173 : SearchTree := .node [(19, .node []), (22, .node [(30, .node [])]), (30, .node [])]
theorem tree7173 : Closed state7173 := by
  apply closeTree state7173 [] cert7173
  · simp
  · decide
def state7197 := stateFrom [22, 10, 1, 0] 2157971970 5248000
def cert7197 : SearchTree := .node [(13, .node [])]
theorem tree7197 : Closed state7197 := by
  apply closeTree state7197 [] cert7197
  · simp
  · decide
def state7240 := stateFrom [19, 24, 10, 1, 0] 2290090530 21783808
def cert7240 : SearchTree := .node []
theorem tree7240 : Closed state7240 := by
  apply closeTree state7240 [] cert7240
  · simp
  · decide
def state7244 := stateFrom [22, 24, 10, 1, 0] 3230667270 23350528
def cert7244 : SearchTree := .node []
theorem tree7244 : Closed state7244 := by
  apply closeTree state7244 [] cert7244
  · simp
  · decide
def state7248 := stateFrom [25, 24, 10, 1, 0] 2156036610 54805888
def cert7248 : SearchTree := .node []
theorem tree7248 : Closed state7248 := by
  apply closeTree state7248 [] cert7248
  · simp
  · decide
def state7250 := stateFrom [26, 24, 10, 1, 0] 3229680134 121914816
def cert7250 : SearchTree := .node []
theorem tree7250 : Closed state7250 := by
  apply closeTree state7250 [] cert7250
  · simp
  · decide
def state7253 := stateFrom [29, 24, 10, 1, 0] 2290623010 826557720
def cert7253 : SearchTree := .node []
theorem tree7253 : Closed state7253 := by
  apply closeTree state7253 [] cert7253
  · simp
  · decide
def state7255 := stateFrom [24, 10, 1, 0] 2155872770 21251328
def cert7255 : SearchTree := .node [(8, .node []), (11, .node []), (15, .node [(19, .node [(4, .node []), (27, .node [(22, .node [])])])]), (17, .node []), (19, .hole 0), (22, .hole 1), (25, .hole 2), (26, .hole 3), (29, .hole 4)]
theorem tree7255 : Closed state7255 := by
  apply closeTree state7255 [state7240, state7244, state7248, state7250, state7253] cert7255
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree7240
    · exact tree7244
    · exact tree7248
    · exact tree7250
    · exact tree7253
  · decide
def state7279 := stateFrom [25, 10, 1, 0] 2172650242 37913728
def cert7279 : SearchTree := .node [(11, .node []), (16, .node []), (19, .node []), (26, .node [])]
theorem tree7279 : Closed state7279 := by
  apply closeTree state7279 [] cert7279
  · simp
  · decide
def state7333 := stateFrom [23, 18, 17, 26, 10, 1, 0] 2206204802 743433320
def cert7333 : SearchTree := .node [(14, .node []), (15, .node [(30, .node [])]), (22, .node []), (30, .node [])]
theorem tree7333 : Closed state7333 := by
  apply closeTree state7333 [] cert7333
  · simp
  · decide
def state7343 := stateFrom [31, 18, 17, 26, 10, 1, 0] 2206204802 1282403428
def cert7343 : SearchTree := .node [(6, .node []), (22, .node []), (30, .node [])]
theorem tree7343 : Closed state7343 := by
  apply closeTree state7343 [] cert7343
  · simp
  · decide
def state7344 := stateFrom [18, 17, 26, 10, 1, 0] 2206204802 71812160
def cert7344 : SearchTree := .node [(7, .node [(6, .node []), (14, .node []), (15, .node [(30, .node [])]), (30, .node [])]), (23, .hole 0), (31, .hole 1)]
theorem tree7344 : Closed state7344 := by
  apply closeTree state7344 [state7333, state7343] cert7344
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree7333
    · exact tree7343
  · decide
def state7349 := stateFrom [17, 26, 10, 1, 0] 2189427330 71533632
def cert7349 : SearchTree := .node [(18, .hole 0)]
theorem tree7349 : Closed state7349 := by
  apply closeTree state7349 [state7344] cert7349
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree7344
  · decide
def state7374 := stateFrom [19, 18, 26, 10, 1, 0] 2206204802 72344640
def cert7374 : SearchTree := .node [(7, .node [(15, .node []), (16, .node [])]), (23, .node [(15, .node []), (16, .node [])]), (31, .node [(30, .node [])])]
theorem tree7374 : Closed state7374 := by
  apply closeTree state7374 [] cert7374
  · simp
  · decide
def state7377 := stateFrom [18, 26, 10, 1, 0] 2206204802 71812160
def cert7377 : SearchTree := .node [(19, .hole 0)]
theorem tree7377 : Closed state7377 := by
  apply closeTree state7377 [state7374] cert7377
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree7374
  · decide
def state7392 := stateFrom [26, 10, 1, 0] 2189427330 71369792
def cert7392 : SearchTree := .node [(3, .node [(11, .node []), (27, .node [])]), (11, .node [(19, .node [])]), (17, .hole 0), (18, .hole 1), (19, .node [(27, .node [])]), (27, .node [])]
theorem tree7392 : Closed state7392 := by
  apply closeTree state7392 [state7349, state7377] cert7392
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree7349
    · exact tree7377
  · decide
def state7413 := stateFrom [27, 10, 1, 0] 2222981698 138576928
def cert7413 : SearchTree := .node [(4, .node []), (11, .node []), (18, .node []), (19, .node [])]
theorem tree7413 : Closed state7413 := by
  apply closeTree state7413 [] cert7413
  · simp
  · decide
def state7439 := stateFrom [28, 10, 1, 0] 2290090530 272909328
def cert7439 : SearchTree := .node [(11, .node []), (15, .node []), (19, .node []), (29, .node [])]
theorem tree7439 : Closed state7439 := by
  apply closeTree state7439 [] cert7439
  · simp
  · decide
def state7463 := stateFrom [29, 10, 1, 0] 2424308242 541598728
def cert7463 : SearchTree := .node [(6, .node []), (11, .node [])]
theorem tree7463 : Closed state7463 := by
  apply closeTree state7463 [] cert7463
  · simp
  · decide
def state7483 := stateFrom [30, 10, 1, 0] 2692743690 1078989828
def cert7483 : SearchTree := .node [(7, .node []), (11, .node [])]
theorem tree7483 : Closed state7483 := by
  apply closeTree state7483 [] cert7483
  · simp
  · decide
end E34C.Sorted32
