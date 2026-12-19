import Sorted35Compact60Bundle

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state35302 := stateFrom [25, 6, 5, 0] 18254692386 571016256
def cert35302 : SearchTree := .node [(7, .node [(24, .node [(17, .node [])])]), (11, .node []), (21, .hole 0), (24, .node []), (26, .node []), (33, .node [])]
theorem tree35302 : Closed state35302 := by
  apply closeTree state35302 [state35287] cert35302
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree35287
  · decide
def state35327 := stateFrom [26, 6, 5, 0] 18255724578 605061696
def cert35327 : SearchTree := .node [(7, .node []), (16, .node []), (25, .node []), (27, .node []), (31, .node [])]
theorem tree35327 : Closed state35327 := by
  apply closeTree state35327 [] cert35327
  · simp
  · decide
def state35358 := stateFrom [27, 6, 5, 0] 18257813538 673202496
def cert35358 : SearchTree := .node [(7, .node []), (11, .node []), (26, .node []), (28, .node [(32, .node [])]), (32, .node [])]
theorem tree35358 : Closed state35358 := by
  apply closeTree state35358 [] cert35358
  · simp
  · decide
def state35414 := stateFrom [28, 6, 5, 0] 18262003746 809509056
def cert35414 : SearchTree := .node [(7, .node []), (11, .node [(29, .node [])]), (16, .node []), (18, .node []), (29, .node []), (33, .node [])]
theorem tree35414 : Closed state35414 := by
  apply closeTree state35414 [] cert35414
  · simp
  · decide
def state35440 := stateFrom [29, 6, 5, 0] 18270390306 545263680
def cert35440 : SearchTree := .node [(7, .node []), (28, .node [])]
theorem tree35440 : Closed state35440 := by
  apply closeTree state35440 [] cert35440
  · simp
  · decide
def state35474 := stateFrom [31, 6, 5, 0] 18320720418 2717910096
def cert35474 : SearchTree := .node [(7, .node []), (11, .node []), (15, .node []), (20, .node []), (32, .node [])]
theorem tree35474 : Closed state35474 := by
  apply closeTree state35474 [] cert35474
  · simp
  · decide
def state35518 := stateFrom [7, 32, 6, 5, 0] 18421384482 13757317836
def cert35518 : SearchTree := .node []
theorem tree35518 : Closed state35518 := by
  apply closeTree state35518 [] cert35518
  · simp
  · decide
def state35526 := stateFrom [14, 32, 6, 5, 0] 18388222242 4901061192
def cert35526 : SearchTree := .node []
theorem tree35526 : Closed state35526 := by
  apply closeTree state35526 [] cert35526
  · simp
  · decide
def state35532 := stateFrom [19, 32, 6, 5, 0] 18392031522 4901651016
def cert35532 : SearchTree := .node []
theorem tree35532 : Closed state35532 := by
  apply closeTree state35532 [] cert35532
  · simp
  · decide
def state35539 := stateFrom [31, 32, 6, 5, 0] 18421384482 7046431320
def cert35539 : SearchTree := .node []
theorem tree35539 : Closed state35539 := by
  apply closeTree state35539 [] cert35539
  · simp
  · decide
def state35540 := stateFrom [33, 32, 6, 5, 0] 18387829026 13757317836
def cert35540 : SearchTree := .node []
theorem tree35540 : Closed state35540 := by
  apply closeTree state35540 [] cert35540
  · simp
  · decide
def state35541 := stateFrom [32, 6, 5, 0] 18387829026 4898947656
def cert35541 : SearchTree := .node [(2, .node [(33, .node [(8, .node [(12, .node []), (16, .node [])]), (30, .node [(22, .node []), (26, .node [])])])]), (7, .hole 0), (14, .hole 1), (19, .hole 2), (31, .hole 3), (33, .hole 4)]
theorem tree35541 : Closed state35541 := by
  apply closeTree state35541 [state35518, state35526, state35532, state35539, state35540] cert35541
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree35518
    · exact tree35526
    · exact tree35532
    · exact tree35539
    · exact tree35540
  · decide
def state35589 := stateFrom [33, 6, 5, 0] 18522046626 9261023556
def cert35589 : SearchTree := .node [(2, .node []), (11, .node []), (13, .node []), (18, .node []), (20, .node []), (26, .node []), (32, .node [])]
theorem tree35589 : Closed state35589 := by
  apply closeTree state35589 [] cert35589
  · simp
  · decide
def state35590 := stateFrom [6, 5, 0] 18253611042 536870976
def cert35590 : SearchTree := .node [(8, .hole 0), (9, .hole 1), (10, .hole 2), (12, .hole 3), (13, .node [(11, .node [(14, .node [])]), (14, .node []), (18, .node []), (21, .node []), (33, .node [])]), (14, .hole 4), (15, .hole 5), (16, .hole 6), (17, .hole 7), (18, .hole 8), (19, .hole 9), (21, .hole 10), (22, .hole 11), (24, .hole 12), (25, .hole 13), (26, .hole 14), (27, .hole 15), (28, .hole 16), (29, .hole 17), (31, .hole 18), (32, .hole 19), (33, .hole 20)]
theorem tree35590 : Closed state35590 := by
  apply closeTree state35590 [state34391, state34466, state34657, state34764, state34851, state34938, state34964, state35010, state35065, state35101, state35132, state35174, state35218, state35302, state35327, state35358, state35414, state35440, state35474, state35541, state35589] cert35590
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree34391
    · exact tree34466
    · exact tree34657
    · exact tree34764
    · exact tree34851
    · exact tree34938
    · exact tree34964
    · exact tree35010
    · exact tree35065
    · exact tree35101
    · exact tree35132
    · exact tree35174
    · exact tree35218
    · exact tree35302
    · exact tree35327
    · exact tree35358
    · exact tree35414
    · exact tree35440
    · exact tree35474
    · exact tree35541
    · exact tree35589
  · decide
def state35684 := stateFrom [31, 25, 30, 9, 8, 10, 7, 5, 0] 26843545638 7516192728
def cert35684 : SearchTree := .node [(26, .node [])]
theorem tree35684 : Closed state35684 := by
  apply closeTree state35684 [] cert35684
  · simp
  · decide
def state35687 := stateFrom [32, 25, 30, 9, 8, 10, 7, 5, 0] 26843545638 6979321752
def cert35687 : SearchTree := .node [(27, .node [])]
theorem tree35687 : Closed state35687 := by
  apply closeTree state35687 [] cert35687
  · simp
  · decide
def state35688 := stateFrom [25, 30, 9, 8, 10, 7, 5, 0] 26843545638 6962542488
def cert35688 : SearchTree := .node [(28, .node [(26, .node [(27, .node [(34, .node [])])]), (27, .node [])]), (29, .node [(24, .node []), (27, .node [])]), (31, .hole 0), (32, .hole 1)]
theorem tree35688 : Closed state35688 := by
  apply closeTree state35688 [state35684, state35687] cert35688
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree35684
    · exact tree35687
  · decide
def state35697 := stateFrom [29, 30, 9, 8, 10, 7, 5, 0] 26843545638 7515799512
def cert35697 : SearchTree := .node [(32, .node [(27, .node [])])]
theorem tree35697 : Closed state35697 := by
  apply closeTree state35697 [] cert35697
  · simp
  · decide
def state35700 := stateFrom [30, 9, 8, 10, 7, 5, 0] 26843545638 6961559448
def cert35700 : SearchTree := .node [(24, .node []), (25, .hole 0), (28, .node [(31, .node [(26, .node [])]), (32, .node [(27, .node [])])]), (29, .hole 1), (31, .node []), (32, .node [])]
theorem tree35700 : Closed state35700 := by
  apply closeTree state35700 [state35688, state35697] cert35700
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree35688
    · exact tree35697
  · decide
def state35715 := stateFrom [31, 33, 9, 8, 10, 7, 5, 0] 26843545638 6977257368
def cert35715 : SearchTree := .node []
theorem tree35715 : Closed state35715 := by
  apply closeTree state35715 [] cert35715
  · simp
  · decide
def state35716 := stateFrom [32, 33, 9, 8, 10, 7, 5, 0] 26843545638 6975143832
def cert35716 : SearchTree := .node []
theorem tree35716 : Closed state35716 := by
  apply closeTree state35716 [] cert35716
  · simp
  · decide
def state35717 := stateFrom [33, 9, 8, 10, 7, 5, 0] 26843545638 6970941336
def cert35717 : SearchTree := .node [(27, .node [(31, .node [])]), (28, .node [(31, .node [(26, .node []), (29, .node [])]), (32, .node [(27, .node [])])]), (31, .hole 0), (32, .hole 1)]
theorem tree35717 : Closed state35717 := by
  apply closeTree state35717 [state35715, state35716] cert35717
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree35715
    · exact tree35716
  · decide
def state35727 := stateFrom [34, 9, 8, 10, 7, 5, 0] 26843545638 7499419608
def cert35727 : SearchTree := .node [(29, .node [(32, .node [(27, .node []), (31, .node [])])]), (32, .node [])]
theorem tree35727 : Closed state35727 := by
  apply closeTree state35727 [] cert35727
  · simp
  · decide
def state35728 := stateFrom [9, 8, 10, 7, 5, 0] 26843545638 6945769368
def cert35728 : SearchTree := .node [(1, .node [(31, .node [])]), (29, .node [(23, .node []), (24, .node []), (28, .node [(31, .node [])]), (31, .node [])]), (30, .hole 0), (33, .hole 1), (34, .hole 2)]
theorem tree35728 : Closed state35728 := by
  apply closeTree state35728 [state35700, state35717, state35727] cert35728
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree35700
    · exact tree35717
    · exact tree35727
  · decide
def state35755 := stateFrom [31, 12, 8, 10, 7, 5, 0] 28991029302 4826161032
def cert35755 : SearchTree := .node [(26, .node []), (27, .node []), (29, .node [(32, .node [(28, .node [])])]), (32, .node [])]
theorem tree35755 : Closed state35755 := by
  apply closeTree state35755 [] cert35755
  · simp
  · decide
end E34C.Sorted35

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state35764 := stateFrom [33, 12, 8, 10, 7, 5, 0] 28991029302 4808791944
def cert35764 : SearchTree := .node [(28, .node []), (29, .node [(32, .node [])]), (32, .node [])]
theorem tree35764 : Closed state35764 := by
  apply closeTree state35764 [] cert35764
  · simp
  · decide
def state35773 := stateFrom [34, 12, 8, 10, 7, 5, 0] 28991029302 5364531144
def cert35773 : SearchTree := .node [(29, .node [(32, .node [(28, .node [])])]), (32, .node [])]
theorem tree35773 : Closed state35773 := by
  apply closeTree state35773 [] cert35773
  · simp
  · decide
def state35774 := stateFrom [12, 8, 10, 7, 5, 0] 28991029302 4739569032
def cert35774 : SearchTree := .node [(30, .node [(26, .node []), (28, .node []), (29, .node [(32, .node [])]), (32, .node [])]), (31, .hole 0), (33, .hole 1), (34, .hole 2)]
theorem tree35774 : Closed state35774 := by
  apply closeTree state35774 [state35755, state35764, state35773] cert35774
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree35755
    · exact tree35764
    · exact tree35773
  · decide
def state35783 := stateFrom [8, 10, 7, 5, 0] 26843545638 4731176328
def cert35783 : SearchTree := .node [(9, .hole 0), (12, .hole 1)]
theorem tree35783 : Closed state35783 := by
  apply closeTree state35783 [state35728, state35774] cert35783
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree35728
    · exact tree35774
  · decide
def state35818 := stateFrom [31, 12, 11, 10, 7, 5, 0] 28991029302 5229895368
def cert35818 : SearchTree := .node [(26, .node []), (27, .node []), (29, .node [(32, .node [(28, .node [])])]), (32, .node [])]
theorem tree35818 : Closed state35818 := by
  apply closeTree state35818 [] cert35818
  · simp
  · decide
def state35826 := stateFrom [33, 12, 11, 10, 7, 5, 0] 28991029302 5232426696
def cert35826 : SearchTree := .node [(28, .node []), (29, .node [(32, .node [])]), (32, .node [])]
theorem tree35826 : Closed state35826 := by
  apply closeTree state35826 [] cert35826
  · simp
  · decide
def state35836 := stateFrom [34, 12, 11, 10, 7, 5, 0] 28991029302 5297421768
def cert35836 : SearchTree := .node [(29, .node [(32, .node [(28, .node [])])]), (32, .node [])]
theorem tree35836 : Closed state35836 := by
  apply closeTree state35836 [] cert35836
  · simp
  · decide
def state35837 := stateFrom [12, 11, 10, 7, 5, 0] 28991029302 5159001288
def cert35837 : SearchTree := .node [(30, .node [(26, .node []), (28, .node []), (29, .node [(32, .node [])]), (32, .node [])]), (31, .hole 0), (33, .hole 1), (34, .hole 2)]
theorem tree35837 : Closed state35837 := by
  apply closeTree state35837 [state35818, state35826, state35836] cert35837
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree35818
    · exact tree35826
    · exact tree35836
  · decide
def state35845 := stateFrom [11, 10, 7, 5, 0] 28991029302 5150608584
def cert35845 : SearchTree := .node [(12, .hole 0)]
theorem tree35845 : Closed state35845 := by
  apply closeTree state35845 [state35837] cert35845
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree35837
  · decide
def state35875 := stateFrom [12, 10, 7, 5, 0] 9663676452 4605351048
def cert35875 : SearchTree := .node [(27, .node [(18, .node [(13, .node [])]), (33, .node [(13, .node []), (31, .node [])])])]
theorem tree35875 : Closed state35875 := by
  apply closeTree state35875 [] cert35875
  · simp
  · decide
def state35904 := stateFrom [27, 10, 7, 5, 0] 9665151012 4735378824
def cert35904 : SearchTree := .node []
theorem tree35904 : Closed state35904 := by
  apply closeTree state35904 [] cert35904
  · simp
  · decide
def state35906 := stateFrom [28, 10, 7, 5, 0] 9666183204 4605351048
def cert35906 : SearchTree := .node []
theorem tree35906 : Closed state35906 := by
  apply closeTree state35906 [] cert35906
  · simp
  · decide
def state35907 := stateFrom [29, 10, 7, 5, 0] 9668468772 5150608584
def cert35907 : SearchTree := .node []
theorem tree35907 : Closed state35907 := by
  apply closeTree state35907 [] cert35907
  · simp
  · decide
def state35908 := stateFrom [31, 10, 7, 5, 0] 9682569252 6811551384
def cert35908 : SearchTree := .node []
theorem tree35908 : Closed state35908 := by
  apply closeTree state35908 [] cert35908
  · simp
  · decide
def state35909 := stateFrom [34, 10, 7, 5, 0] 9814673700 22313698506
def cert35909 : SearchTree := .node []
theorem tree35909 : Closed state35909 := by
  apply closeTree state35909 [] cert35909
  · simp
  · decide
def state35910 := stateFrom [10, 7, 5, 0] 9663676452 4596958344
def cert35910 : SearchTree := .node [(1, .node []), (8, .hole 0), (9, .node []), (11, .hole 1), (12, .hole 2), (15, .node []), (18, .node []), (19, .node []), (22, .node []), (24, .node []), (26, .node []), (27, .hole 3), (28, .hole 4), (29, .hole 5), (31, .hole 6), (34, .hole 7)]
theorem tree35910 : Closed state35910 := by
  apply closeTree state35910 [state35783, state35845, state35875, state35904, state35906, state35907, state35908, state35909] cert35910
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree35783
    · exact tree35845
    · exact tree35875
    · exact tree35904
    · exact tree35906
    · exact tree35907
    · exact tree35908
    · exact tree35909
  · decide
def state35974 := stateFrom [13, 12, 11, 7, 5, 0] 27380416614 2579511696
def cert35974 : SearchTree := .node [(29, .node []), (30, .node [(31, .node [])]), (32, .node [(31, .node [])]), (33, .node [(31, .node []), (32, .node [])])]
theorem tree35974 : Closed state35974 := by
  apply closeTree state35974 [] cert35974
  · simp
  · decide
def state35981 := stateFrom [12, 11, 7, 5, 0] 27380416614 2441091216
def cert35981 : SearchTree := .node [(13, .hole 0)]
theorem tree35981 : Closed state35981 := by
  apply closeTree state35981 [state35974] cert35981
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree35974
  · decide
def state35992 := stateFrom [16, 11, 7, 5, 0] 10267656804 2433288336
def cert35992 : SearchTree := .node []
theorem tree35992 : Closed state35992 := by
  apply closeTree state35992 [] cert35992
  · simp
  · decide
def state35996 := stateFrom [17, 11, 7, 5, 0] 10234102884 2441484432
def cert35996 : SearchTree := .node []
theorem tree35996 : Closed state35996 := by
  apply closeTree state35996 [] cert35996
  · simp
  · decide
def state36005 := stateFrom [11, 7, 5, 0] 10200547428 2432698512
def cert36005 : SearchTree := .node [(1, .node []), (9, .node [(12, .node [(32, .node [(31, .node [])]), (33, .node [(31, .node [])])])]), (12, .hole 0), (13, .node []), (16, .hole 1), (17, .hole 2)]
theorem tree36005 : Closed state36005 := by
  apply closeTree state36005 [state35981, state35992, state35996] cert36005
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree35981
    · exact tree35992
    · exact tree35996
  · decide
def state36053 := stateFrom [18, 13, 7, 5, 0] 9814673700 809902272
def cert36053 : SearchTree := .node []
theorem tree36053 : Closed state36053 := by
  apply closeTree state36053 [] cert36053
  · simp
  · decide
def state36059 := stateFrom [34, 13, 7, 5, 0] 9800007972 17989378242
def cert36059 : SearchTree := .node []
theorem tree36059 : Closed state36059 := by
  apply closeTree state36059 [] cert36059
  · simp
  · decide
def state36060 := stateFrom [13, 7, 5, 0] 9797894436 809509056
def cert36060 : SearchTree := .node [(4, .node []), (11, .node []), (12, .node [(15, .node [(1, .node [(31, .node [])])])]), (15, .node []), (17, .node []), (18, .hole 0), (34, .hole 1)]
theorem tree36060 : Closed state36060 := by
  apply closeTree state36060 [state36053, state36059] cert36060
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree36053
    · exact tree36059
  · decide
def state36118 := stateFrom [26, 16, 12, 14, 7, 5, 0] 11878269492 329866368
def cert36118 : SearchTree := .node [(22, .node [(28, .node [])]), (24, .node []), (28, .node [])]
theorem tree36118 : Closed state36118 := by
  apply closeTree state36118 [] cert36118
  · simp
  · decide
def state36128 := stateFrom [30, 16, 12, 14, 7, 5, 0] 11878269492 330259584
def cert36128 : SearchTree := .node [(28, .node [(34, .node [])]), (32, .node []), (34, .node [])]
theorem tree36128 : Closed state36128 := by
  apply closeTree state36128 [] cert36128
  · simp
  · decide
def state36131 := stateFrom [16, 12, 14, 7, 5, 0] 11878269492 296310912
def cert36131 : SearchTree := .node [(4, .node [(6, .node [(13, .node []), (34, .node [])]), (13, .node []), (34, .node [])]), (26, .hole 0), (30, .hole 1)]
theorem tree36131 : Closed state36131 := by
  apply closeTree state36131 [state36118, state36128] cert36131
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree36118
    · exact tree36128
  · decide
def state36141 := stateFrom [12, 14, 7, 5, 0] 9730785828 278941824
def cert36141 : SearchTree := .node [(16, .hole 0)]
theorem tree36141 : Closed state36141 := by
  apply closeTree state36141 [state36131] cert36141
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree36131
  · decide
def state36174 := stateFrom [32, 14, 7, 5, 0] 9764734500 4699734408
def cert36174 : SearchTree := .node []
theorem tree36174 : Closed state36174 := by
  apply closeTree state36174 [] cert36174
  · simp
  · decide
def state36176 := stateFrom [14, 7, 5, 0] 9730785828 270549120
def cert36176 : SearchTree := .node [(1, .node []), (8, .node []), (11, .node []), (12, .hole 0), (16, .node []), (18, .node []), (19, .node []), (23, .node []), (29, .node []), (32, .hole 1)]
theorem tree36176 : Closed state36176 := by
  apply closeTree state36176 [state36141, state36174] cert36176
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree36141
    · exact tree36174
  · decide
def state36231 := stateFrom [17, 15, 7, 5, 0] 9697231908 412520832
def cert36231 : SearchTree := .node []
theorem tree36231 : Closed state36231 := by
  apply closeTree state36231 [] cert36231
  · simp
  · decide
def state36239 := stateFrom [20, 15, 7, 5, 0] 9701434404 403734912
def cert36239 : SearchTree := .node []
theorem tree36239 : Closed state36239 := by
  apply closeTree state36239 [] cert36239
  · simp
  · decide
def state36245 := stateFrom [32, 15, 7, 5, 0] 9697625124 4698702216
def cert36245 : SearchTree := .node []
theorem tree36245 : Closed state36245 := by
  apply closeTree state36245 [] cert36245
  · simp
  · decide
end E34C.Sorted35
