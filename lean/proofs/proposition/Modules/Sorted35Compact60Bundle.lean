import Sorted35Compact58Bundle

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state34078 := stateFrom [33, 27, 28, 4, 5, 0] 18798874722 11161053588
def cert34078 : SearchTree := .node [(1, .node []), (12, .node [(18, .node []), (24, .node [])]), (18, .node [(24, .node [])]), (30, .node [(24, .node [])])]
theorem tree34078 : Closed state34078 := by
  apply closeTree state34078 [] cert34078
  · simp
  · decide
def state34079 := stateFrom [27, 28, 4, 5, 0] 18262003746 2571118992
def cert34079 : SearchTree := .node [(33, .hole 0)]
theorem tree34079 : Closed state34079 := by
  apply closeTree state34079 [state34078] cert34079
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree34078
  · decide
def state34081 := stateFrom [29, 28, 4, 5, 0] 18295559202 2969569488
def cert34081 : SearchTree := .node []
theorem tree34081 : Closed state34081 := by
  apply closeTree state34081 [] cert34081
  · simp
  · decide
def state34083 := stateFrom [33, 28, 4, 5, 0] 18798874722 11022633108
def cert34083 : SearchTree := .node []
theorem tree34083 : Closed state34083 := by
  apply closeTree state34083 [] cert34083
  · simp
  · decide
def state34084 := stateFrom [28, 4, 5, 0] 18262003746 2432698512
def cert34084 : SearchTree := .node [(3, .node []), (9, .node []), (16, .node [(33, .node [(12, .node [(24, .node [])]), (18, .node [(24, .node [])])])]), (27, .hole 0), (29, .hole 1), (33, .hole 2)]
theorem tree34084 : Closed state34084 := by
  apply closeTree state34084 [state34079, state34081, state34083] cert34084
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree34079
    · exact tree34081
    · exact tree34083
  · decide
def state34117 := stateFrom [29, 4, 5, 0] 18270390306 2717910096
def cert34117 : SearchTree := .node [(3, .node []), (9, .node []), (15, .node []), (20, .node []), (28, .node [])]
theorem tree34117 : Closed state34117 := by
  apply closeTree state34117 [] cert34117
  · simp
  · decide
def state34156 := stateFrom [31, 4, 5, 0] 18320720418 2281701648
def cert34156 : SearchTree := .node [(3, .node []), (13, .node []), (17, .node []), (21, .node []), (32, .node [])]
theorem tree34156 : Closed state34156 := by
  apply closeTree state34156 [] cert34156
  · simp
  · decide
def state34216 := stateFrom [12, 32, 4, 5, 0] 18388910370 6719279256
def cert34216 : SearchTree := .node []
theorem tree34216 : Closed state34216 := by
  apply closeTree state34216 [] cert34216
  · simp
  · decide
def state34227 := stateFrom [24, 32, 4, 5, 0] 18388910370 6728255640
def cert34227 : SearchTree := .node []
theorem tree34227 : Closed state34227 := by
  apply closeTree state34227 [] cert34227
  · simp
  · decide
def state34229 := stateFrom [31, 32, 4, 5, 0] 18387829026 6777995928
def cert34229 : SearchTree := .node []
theorem tree34229 : Closed state34229 := by
  apply closeTree state34229 [] cert34229
  · simp
  · decide
def state34230 := stateFrom [33, 32, 4, 5, 0] 18924700002 15300821148
def cert34230 : SearchTree := .node []
theorem tree34230 : Closed state34230 := by
  apply closeTree state34230 [] cert34230
  · simp
  · decide
def state34231 := stateFrom [32, 4, 5, 0] 18387829026 6710886552
def cert34231 : SearchTree := .node [(3, .node [(33, .node [(1, .node [(7, .node [])]), (29, .node [(21, .node []), (23, .node [])])])]), (9, .node []), (12, .hole 0), (24, .hole 1), (31, .hole 2), (33, .hole 3)]
theorem tree34231 : Closed state34231 := by
  apply closeTree state34231 [state34216, state34227, state34229, state34230] cert34231
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree34216
    · exact tree34227
    · exact tree34229
    · exact tree34230
  · decide
def state34290 := stateFrom [33, 4, 5, 0] 18522046626 11274289236
def cert34290 : SearchTree := .node [(3, .node []), (9, .node []), (11, .node []), (16, .node [(21, .node [])]), (21, .node []), (26, .node []), (32, .node [])]
theorem tree34290 : Closed state34290 := by
  apply closeTree state34290 [] cert34290
  · simp
  · decide
def state34291 := stateFrom [4, 5, 0] 18253611042 2147483664
def cert34291 : SearchTree := .node [(6, .hole 0), (7, .node [(9, .node []), (12, .node []), (13, .node []), (23, .node [])]), (8, .hole 1), (10, .hole 2), (11, .hole 3), (12, .hole 4), (13, .hole 5), (14, .hole 6), (15, .hole 7), (16, .hole 8), (17, .hole 9), (18, .hole 10), (19, .hole 11), (21, .hole 12), (23, .hole 13), (24, .hole 14), (25, .hole 15), (26, .hole 16), (27, .hole 17), (28, .hole 18), (29, .hole 19), (31, .hole 20), (32, .hole 21), (33, .hole 22)]
theorem tree34291 : Closed state34291 := by
  apply closeTree state34291 [state32948, state33084, state33272, state33329, state33383, state33438, state33469, state33546, state33582, state33623, state33691, state33718, state33745, state33781, state33812, state33887, state33940, state34004, state34084, state34117, state34156, state34231, state34290] cert34291
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree32948
    · exact tree33084
    · exact tree33272
    · exact tree33329
    · exact tree33383
    · exact tree33438
    · exact tree33469
    · exact tree33546
    · exact tree33582
    · exact tree33623
    · exact tree33691
    · exact tree33718
    · exact tree33745
    · exact tree33781
    · exact tree33812
    · exact tree33887
    · exact tree33940
    · exact tree34004
    · exact tree34084
    · exact tree34117
    · exact tree34156
    · exact tree34231
    · exact tree34290
  · decide
def state34310 := stateFrom [29, 30, 11, 7, 8, 6, 5, 0] 24696062010 9595485636
def cert34310 : SearchTree := .node []
theorem tree34310 : Closed state34310 := by
  apply closeTree state34310 [] cert34310
  · simp
  · decide
def state34311 := stateFrom [33, 30, 11, 7, 8, 6, 5, 0] 24696062010 9660088260
def cert34311 : SearchTree := .node []
theorem tree34311 : Closed state34311 := by
  apply closeTree state34311 [] cert34311
  · simp
  · decide
def state34312 := stateFrom [30, 11, 7, 8, 6, 5, 0] 24696062010 9592978884
def cert34312 : SearchTree := .node [(25, .node []), (26, .node [(33, .node [])]), (27, .node [(29, .node [(28, .node [])]), (33, .node [(28, .node [])])]), (29, .hole 0), (33, .hole 1)]
theorem tree34312 : Closed state34312 := by
  apply closeTree state34312 [state34310, state34311] cert34312
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree34310
    · exact tree34311
  · decide
def state34328 := stateFrom [32, 11, 7, 8, 6, 5, 0] 24696062010 9649016772
def cert34328 : SearchTree := .node [(27, .node [(29, .node []), (33, .node [])]), (28, .node []), (29, .node []), (33, .node [])]
theorem tree34328 : Closed state34328 := by
  apply closeTree state34328 [] cert34328
  · simp
  · decide
def state34335 := stateFrom [11, 7, 8, 6, 5, 0] 24696062010 9546238404
def cert34335 : SearchTree := .node [(30, .hole 0), (31, .node [(26, .node []), (27, .node []), (28, .node [])]), (32, .hole 1), (34, .node [(29, .node []), (33, .node [])])]
theorem tree34335 : Closed state34335 := by
  apply closeTree state34335 [state34312, state34328] cert34335
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree34312
    · exact tree34328
  · decide
def state34347 := stateFrom [7, 8, 6, 5, 0] 22548578346 9529459140
def cert34347 : SearchTree := .node [(11, .hole 0)]
theorem tree34347 : Closed state34347 := by
  apply closeTree state34347 [state34335] cert34347
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree34335
  · decide
def state34391 := stateFrom [8, 6, 5, 0] 22548578346 9261023556
def cert34391 : SearchTree := .node [(7, .hole 0), (9, .node []), (11, .node []), (13, .node [])]
theorem tree34391 : Closed state34391 := by
  apply closeTree state34391 [state34347] cert34391
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree34347
  · decide
def state34466 := stateFrom [9, 6, 5, 0] 20401094706 4898947656
def cert34466 : SearchTree := .node [(2, .node []), (8, .node [(13, .node [])]), (11, .node [(13, .node [])]), (13, .node []), (14, .node []), (25, .node [])]
theorem tree34466 : Closed state34466 := by
  apply closeTree state34466 [] cert34466
  · simp
  · decide
def state34518 := stateFrom [32, 11, 9, 10, 6, 5, 0] 31138512942 2950725456
def cert34518 : SearchTree := .node [(27, .node [(31, .node [(28, .node [])])]), (29, .node []), (31, .node [])]
theorem tree34518 : Closed state34518 := by
  apply closeTree state34518 [] cert34518
  · simp
  · decide
def state34523 := stateFrom [33, 11, 9, 10, 6, 5, 0] 31138512942 3217047504
def cert34523 : SearchTree := .node [(28, .node []), (31, .node [])]
theorem tree34523 : Closed state34523 := by
  apply closeTree state34523 [] cert34523
  · simp
  · decide
def state34530 := stateFrom [34, 11, 9, 10, 6, 5, 0] 31138512942 3078627024
def cert34530 : SearchTree := .node [(29, .node []), (31, .node [])]
theorem tree34530 : Closed state34530 := by
  apply closeTree state34530 [] cert34530
  · simp
  · decide
def state34531 := stateFrom [11, 9, 10, 6, 5, 0] 31138512942 2801798736
def cert34531 : SearchTree := .node [(30, .node [(25, .node []), (27, .node [(31, .node [])]), (28, .node []), (29, .node []), (31, .node [])]), (32, .hole 0), (33, .hole 1), (34, .hole 2)]
theorem tree34531 : Closed state34531 := by
  apply closeTree state34531 [state34518, state34523, state34530] cert34531
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree34518
    · exact tree34523
    · exact tree34530
  · decide
def state34540 := stateFrom [9, 10, 6, 5, 0] 22548578346 2785019472
def cert34540 : SearchTree := .node [(11, .hole 0)]
theorem tree34540 : Closed state34540 := by
  apply closeTree state34540 [state34531] cert34540
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree34531
  · decide
def state34602 := stateFrom [28, 11, 10, 6, 5, 0] 18258206754 3011517648
def cert34602 : SearchTree := .node [(17, .node []), (30, .node [(31, .node [])]), (34, .node [(21, .node [])])]
theorem tree34602 : Closed state34602 := by
  apply closeTree state34602 [] cert34602
  · simp
  · decide
end E34C.Sorted35

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state34606 := stateFrom [11, 10, 6, 5, 0] 18253611042 2734689360
def cert34606 : SearchTree := .node [(13, .node [(32, .node [])]), (26, .node [(19, .node [(14, .node [])]), (34, .node [(14, .node [])])]), (28, .hole 0)]
theorem tree34606 : Closed state34606 := by
  apply closeTree state34606 [state34602] cert34606
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree34602
  · decide
def state34642 := stateFrom [19, 10, 6, 5, 0] 18324922914 2720613456
def cert34642 : SearchTree := .node [(32, .node [(13, .node []), (22, .node [])])]
theorem tree34642 : Closed state34642 := by
  apply closeTree state34642 [] cert34642
  · simp
  · decide
def state34653 := stateFrom [28, 10, 6, 5, 0] 18258206754 2994738384
def cert34653 : SearchTree := .node []
theorem tree34653 : Closed state34653 := by
  apply closeTree state34653 [] cert34653
  · simp
  · decide
def state34654 := stateFrom [29, 10, 6, 5, 0] 18262593570 2734689360
def cert34654 : SearchTree := .node []
theorem tree34654 : Closed state34654 := by
  apply closeTree state34654 [] cert34654
  · simp
  · decide
def state34655 := stateFrom [32, 10, 6, 5, 0] 18324922914 7147095384
def cert34655 : SearchTree := .node []
theorem tree34655 : Closed state34655 := by
  apply closeTree state34655 [] cert34655
  · simp
  · decide
def state34657 := stateFrom [10, 6, 5, 0] 18253611042 2717910096
def cert34657 : SearchTree := .node [(7, .node []), (8, .node []), (9, .hole 0), (11, .hole 1), (13, .node []), (15, .node []), (17, .node []), (19, .hole 2), (21, .node []), (26, .node []), (27, .node []), (28, .hole 3), (29, .hole 4), (32, .hole 5)]
theorem tree34657 : Closed state34657 := by
  apply closeTree state34657 [state34540, state34606, state34642, state34653, state34654, state34655] cert34657
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree34540
    · exact tree34606
    · exact tree34642
    · exact tree34653
    · exact tree34654
    · exact tree34655
  · decide
def state34724 := stateFrom [11, 12, 6, 5, 0] 18522046626 562042944
def cert34724 : SearchTree := .node [(13, .node [(2, .node [(32, .node [])])])]
theorem tree34724 : Closed state34724 := by
  apply closeTree state34724 [] cert34724
  · simp
  · decide
def state34749 := stateFrom [17, 12, 6, 5, 0] 18538825890 545656896
def cert34749 : SearchTree := .node []
theorem tree34749 : Closed state34749 := by
  apply closeTree state34749 [] cert34749
  · simp
  · decide
def state34752 := stateFrom [19, 12, 6, 5, 0] 18526249122 547967040
def cert34752 : SearchTree := .node []
theorem tree34752 : Closed state34752 := by
  apply closeTree state34752 [] cert34752
  · simp
  · decide
def state34756 := stateFrom [20, 12, 6, 5, 0] 18658378146 546345024
def cert34756 : SearchTree := .node []
theorem tree34756 : Closed state34756 := by
  apply closeTree state34756 [] cert34756
  · simp
  · decide
def state34761 := stateFrom [27, 12, 6, 5, 0] 18525241506 683684160
def cert34761 : SearchTree := .node []
theorem tree34761 : Closed state34761 := by
  apply closeTree state34761 [] cert34761
  · simp
  · decide
def state34764 := stateFrom [12, 6, 5, 0] 18522046626 545263680
def cert34764 : SearchTree := .node [(2, .node []), (8, .node [(13, .node [])]), (9, .node [(11, .node [(32, .node [])])]), (11, .hole 0), (13, .node [(27, .node [])]), (17, .hole 1), (19, .hole 2), (20, .hole 3), (27, .hole 4)]
theorem tree34764 : Closed state34764 := by
  apply closeTree state34764 [state34724, state34749, state34752, state34756, state34761] cert34764
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree34724
    · exact tree34749
    · exact tree34752
    · exact tree34756
    · exact tree34761
  · decide
def state34847 := stateFrom [24, 14, 6, 5, 0] 18354669090 690571584
def cert34847 : SearchTree := .node []
theorem tree34847 : Closed state34847 := by
  apply closeTree state34847 [] cert34847
  · simp
  · decide
def state34850 := stateFrom [32, 14, 6, 5, 0] 18321113634 4968169800
def cert34850 : SearchTree := .node []
theorem tree34850 : Closed state34850 := by
  apply closeTree state34850 [] cert34850
  · simp
  · decide
def state34851 := stateFrom [14, 6, 5, 0] 18320720418 673202496
def cert34851 : SearchTree := .node [(11, .node []), (13, .node []), (15, .node [(19, .node [(22, .node [(17, .node [])])])]), (18, .node []), (19, .node []), (24, .hole 0), (32, .hole 1)]
theorem tree34851 : Closed state34851 := by
  apply closeTree state34851 [state34847, state34850] cert34851
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree34847
    · exact tree34850
  · decide
def state34898 := stateFrom [11, 15, 6, 5, 0] 20434650162 621840960
def cert34898 : SearchTree := .node [(16, .node [(34, .node [(3, .node [(29, .node [])]), (24, .node []), (29, .node [])])])]
theorem tree34898 : Closed state34898 := by
  apply closeTree state34898 [] cert34898
  · simp
  · decide
def state34938 := stateFrom [15, 6, 5, 0] 18287166498 605061696
def cert34938 : SearchTree := .node [(7, .node []), (8, .node []), (11, .hole 0), (13, .node []), (14, .node []), (16, .node []), (20, .node []), (28, .node []), (31, .node [])]
theorem tree34938 : Closed state34938 := by
  apply closeTree state34938 [state34898] cert34938
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree34898
  · decide
def state34964 := stateFrom [16, 6, 5, 0] 18270390306 571016256
def cert34964 : SearchTree := .node [(15, .node []), (17, .node []), (20, .node []), (21, .node []), (27, .node [])]
theorem tree34964 : Closed state34964 := by
  apply closeTree state34964 [] cert34964
  · simp
  · decide
def state35010 := stateFrom [17, 6, 5, 0] 18262003746 554043456
def cert35010 : SearchTree := .node [(7, .node []), (16, .node []), (18, .node []), (22, .node []), (29, .node [])]
theorem tree35010 : Closed state35010 := by
  apply closeTree state35010 [] cert35010
  · simp
  · decide
def state35065 := stateFrom [18, 6, 5, 0] 18257813538 545656896
def cert35065 : SearchTree := .node [(7, .node []), (11, .node []), (14, .node []), (17, .node []), (19, .node []), (28, .node []), (31, .node [])]
theorem tree35065 : Closed state35065 := by
  apply closeTree state35065 [] cert35065
  · simp
  · decide
def state35101 := stateFrom [19, 6, 5, 0] 18255724578 541663296
def cert35101 : SearchTree := .node [(7, .node []), (11, .node []), (18, .node []), (20, .node []), (24, .node []), (33, .node [])]
theorem tree35101 : Closed state35101 := by
  apply closeTree state35101 [] cert35101
  · simp
  · decide
def state35132 := stateFrom [21, 6, 5, 0] 18254200866 540065856
def cert35132 : SearchTree := .node [(2, .node []), (11, .node []), (22, .node []), (25, .node []), (31, .node [])]
theorem tree35132 : Closed state35132 := by
  apply closeTree state35132 [] cert35132
  · simp
  · decide
def state35171 := stateFrom [29, 22, 6, 5, 0] 18530832546 558442560
def cert35171 : SearchTree := .node []
theorem tree35171 : Closed state35171 := by
  apply closeTree state35171 [] cert35171
  · simp
  · decide
def state35174 := stateFrom [22, 6, 5, 0] 18254004258 541663296
def cert35174 : SearchTree := .node [(7, .node []), (14, .node []), (20, .node []), (21, .node [(26, .node [])]), (24, .node []), (26, .node []), (27, .node []), (29, .hole 0)]
theorem tree35174 : Closed state35174 := by
  apply closeTree state35174 [state35171] cert35174
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree35171
  · decide
def state35218 := stateFrom [24, 6, 5, 0] 18254200866 554043456
def cert35218 : SearchTree := .node [(8, .node []), (11, .node []), (15, .node []), (22, .node []), (25, .node []), (29, .node [])]
theorem tree35218 : Closed state35218 := by
  apply closeTree state35218 [] cert35218
  · simp
  · decide
def state35287 := stateFrom [21, 25, 6, 5, 0] 20402176050 573129792
def cert35287 : SearchTree := .node [(26, .node [(15, .node [(14, .node []), (19, .node [])]), (34, .node [(3, .node []), (14, .node []), (19, .node [])])])]
theorem tree35287 : Closed state35287 := by
  apply closeTree state35287 [] cert35287
  · simp
  · decide
end E34C.Sorted35
