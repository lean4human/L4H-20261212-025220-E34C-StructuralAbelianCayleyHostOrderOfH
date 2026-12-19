import Sorted31Compact6Bundle

namespace E34C.Sorted31
set_option maxRecDepth 10000
def state5581 := stateFrom [26, 14, 1, 0] 1107566658 67784736
def cert5581 : SearchTree := .node [(8, .node []), (20, .node [(27, .node [(6, .node [(12, .node [])]), (18, .node [(12, .node [])]), (24, .node [])])]), (27, .hole 0)]
theorem tree5581 : Closed state5581 := by
  apply closeTree state5581 [state5580] cert5581
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5580
  · decide
def state5619 := stateFrom [28, 14, 1, 0] 1208229906 268582920
def cert5619 : SearchTree := .node [(6, .node []), (10, .node [(15, .node [])]), (15, .node []), (29, .node [])]
theorem tree5619 : Closed state5619 := by
  apply closeTree state5619 [] cert5619
  · simp
  · decide
def state5639 := stateFrom [29, 14, 1, 0] 1342447626 537116676
def cert5639 : SearchTree := .node [(11, .node []), (17, .node [])]
theorem tree5639 : Closed state5639 := by
  apply closeTree state5639 [] cert5639
  · simp
  · decide
def state5640 := stateFrom [14, 1, 0] 1074012162 147456
def cert5640 : SearchTree := .node [(17, .node [(29, .node [])]), (19, .hole 0), (20, .node [(21, .node []), (27, .node [])]), (21, .node [(3, .node [])]), (22, .hole 1), (24, .hole 2), (25, .hole 3), (26, .hole 4), (28, .hole 5), (29, .hole 6)]
theorem tree5640 : Closed state5640 := by
  apply closeTree state5640 [state5454, state5507, state5527, state5542, state5581, state5619, state5639] cert5640
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree5454
    · exact tree5507
    · exact tree5527
    · exact tree5542
    · exact tree5581
    · exact tree5619
    · exact tree5639
  · decide
def state5696 := stateFrom [19, 15, 1, 0] 1074159618 134844432
def cert5696 : SearchTree := .node [(6, .node []), (16, .node []), (28, .node [])]
theorem tree5696 : Closed state5696 := by
  apply closeTree state5696 [] cert5696
  · simp
  · decide
def state5731 := stateFrom [21, 15, 1, 0] 1074939906 35750976
def cert5731 : SearchTree := .node [(4, .node [])]
theorem tree5731 : Closed state5731 := by
  apply closeTree state5731 [] cert5731
  · simp
  · decide
def state5746 := stateFrom [22, 15, 1, 0] 1075987458 21070464
def cert5746 : SearchTree := .node [(5, .node [])]
theorem tree5746 : Closed state5746 := by
  apply closeTree state5746 [] cert5746
  · simp
  · decide
def state5781 := stateFrom [23, 15, 1, 0] 1078084098 8487168
def cert5781 : SearchTree := .node [(6, .node []), (16, .node []), (19, .node []), (24, .node [])]
theorem tree5781 : Closed state5781 := by
  apply closeTree state5781 [] cert5781
  · simp
  · decide
def state5809 := stateFrom [24, 15, 1, 0] 1082278146 21070464
def cert5809 : SearchTree := .node [(7, .node []), (16, .node [])]
theorem tree5809 : Closed state5809 := by
  apply closeTree state5809 [] cert5809
  · simp
  · decide
def state5820 := stateFrom [25, 15, 1, 0] 1090666626 35750976
def cert5820 : SearchTree := .node []
theorem tree5820 : Closed state5820 := by
  apply closeTree state5820 [] cert5820
  · simp
  · decide
def state5837 := stateFrom [26, 15, 1, 0] 1107443778 68257824
def cert5837 : SearchTree := .node [(9, .node [])]
theorem tree5837 : Closed state5837 := by
  apply closeTree state5837 [] cert5837
  · simp
  · decide
def state5853 := stateFrom [27, 15, 1, 0] 1140998178 134844432
def cert5853 : SearchTree := .node [(10, .node []), (28, .node [])]
theorem tree5853 : Closed state5853 := by
  apply closeTree state5853 [] cert5853
  · simp
  · decide
def state5875 := stateFrom [28, 15, 1, 0] 1208107026 268804104
def cert5875 : SearchTree := .node [(11, .node []), (19, .node []), (29, .node [])]
theorem tree5875 : Closed state5875 := by
  apply closeTree state5875 [] cert5875
  · simp
  · decide
def state5876 := stateFrom [15, 1, 0] 1073889282 98304
def cert5876 : SearchTree := .node [(18, .node [(4, .node []), (11, .node []), (16, .node []), (19, .node []), (29, .node [])]), (19, .hole 0), (20, .node [(3, .node [])]), (21, .hole 1), (22, .hole 2), (23, .hole 3), (24, .hole 4), (25, .hole 5), (26, .hole 6), (27, .hole 7), (28, .hole 8)]
theorem tree5876 : Closed state5876 := by
  apply closeTree state5876 [state5696, state5731, state5746, state5781, state5809, state5820, state5837, state5853, state5875] cert5876
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree5696
    · exact tree5731
    · exact tree5746
    · exact tree5781
    · exact tree5809
    · exact tree5820
    · exact tree5837
    · exact tree5853
    · exact tree5875
  · decide
def state5941 := stateFrom [21, 17, 1, 0] 1074890754 136463376
def cert5941 : SearchTree := .node [(6, .node []), (19, .node []), (22, .node [])]
theorem tree5941 : Closed state5941 := by
  apply closeTree state5941 [] cert5941
  · simp
  · decide
def state5970 := stateFrom [7, 22, 17, 1, 0] 1075938306 121783008
def cert5970 : SearchTree := .node []
theorem tree5970 : Closed state5970 := by
  apply closeTree state5970 [] cert5970
  · simp
  · decide
def state5979 := stateFrom [22, 17, 1, 0] 1075938306 71451168
def cert5979 : SearchTree := .node [(6, .node [(7, .node [(10, .node [(9, .node [])]), (15, .node [(25, .node [])]), (20, .node [(19, .node [])])])]), (7, .hole 0)]
theorem tree5979 : Closed state5979 := by
  apply closeTree state5979 [state5970] cert5979
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5970
  · decide
def state5998 := stateFrom [23, 17, 1, 0] 1078034946 42090816
def cert5998 : SearchTree := .node [(8, .node [])]
theorem tree5998 : Closed state5998 := by
  apply closeTree state5998 [] cert5998
  · simp
  · decide
def state6029 := stateFrom [24, 17, 1, 0] 1082228994 16924800
def cert6029 : SearchTree := .node [(5, .node []), (18, .node []), (25, .node [])]
theorem tree6029 : Closed state6029 := by
  apply closeTree state6029 [] cert6029
  · simp
  · decide
def state6053 := stateFrom [25, 17, 1, 0] 1090617474 42090816
def cert6053 : SearchTree := .node [(10, .node []), (18, .node []), (26, .node [])]
theorem tree6053 : Closed state6053 := by
  apply closeTree state6053 [] cert6053
  · simp
  · decide
def state6077 := stateFrom [26, 17, 1, 0] 1107394626 71451168
def cert6077 : SearchTree := .node [(10, .node []), (11, .node []), (18, .node []), (27, .node [])]
theorem tree6077 : Closed state6077 := by
  apply closeTree state6077 [] cert6077
  · simp
  · decide
def state6110 := stateFrom [27, 17, 1, 0] 1140949026 136463376
def cert6110 : SearchTree := .node [(11, .node [(12, .node [(15, .node [])])]), (12, .node []), (18, .node []), (22, .node []), (28, .node [])]
theorem tree6110 : Closed state6110 := by
  apply closeTree state6110 [] cert6110
  · simp
  · decide
def state6126 := stateFrom [28, 17, 1, 0] 1208057874 269633544
def cert6126 : SearchTree := .node [(13, .node []), (29, .node [])]
theorem tree6126 : Closed state6126 := by
  apply closeTree state6126 [] cert6126
  · simp
  · decide
def state6150 := stateFrom [29, 17, 1, 0] 1342275594 537546756
def cert6150 : SearchTree := .node [(13, .node []), (14, .node [])]
theorem tree6150 : Closed state6150 := by
  apply closeTree state6150 [] cert6150
  · simp
  · decide
def state6151 := stateFrom [17, 1, 0] 1073840130 147456
def cert6151 : SearchTree := .node [(19, .node [(4, .node []), (20, .node [])]), (20, .node [(4, .node []), (5, .node []), (18, .node [])]), (21, .hole 0), (22, .hole 1), (23, .hole 2), (24, .hole 3), (25, .hole 4), (26, .hole 5), (27, .hole 6), (28, .hole 7), (29, .hole 8)]
theorem tree6151 : Closed state6151 := by
  apply closeTree state6151 [state5941, state5979, state5998, state6029, state6053, state6077, state6110, state6126, state6150] cert6151
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree5941
    · exact tree5979
    · exact tree5998
    · exact tree6029
    · exact tree6053
    · exact tree6077
    · exact tree6110
    · exact tree6126
    · exact tree6150
  · decide
def state6209 := stateFrom [21, 18, 1, 0] 1074939906 270803976
def cert6209 : SearchTree := .node [(4, .node []), (7, .node []), (19, .node [])]
theorem tree6209 : Closed state6209 := by
  apply closeTree state6209 [] cert6209
  · simp
  · decide
def state6226 := stateFrom [22, 18, 1, 0] 1075987458 138682896
def cert6226 : SearchTree := .node [(8, .node [])]
theorem tree6226 : Closed state6226 := by
  apply closeTree state6226 [] cert6226
  · simp
  · decide
def state6242 := stateFrom [23, 18, 1, 0] 1078084098 75768096
def cert6242 : SearchTree := .node [(19, .node [])]
theorem tree6242 : Closed state6242 := by
  apply closeTree state6242 [] cert6242
  · simp
  · decide
def state6260 := stateFrom [24, 18, 1, 0] 1082278146 50602176
def cert6260 : SearchTree := .node [(10, .node [])]
theorem tree6260 : Closed state6260 := by
  apply closeTree state6260 [] cert6260
  · simp
  · decide
def state6278 := stateFrom [26, 18, 1, 0] 1107443778 75768096
def cert6278 : SearchTree := .node [(12, .node []), (19, .node [])]
theorem tree6278 : Closed state6278 := by
  apply closeTree state6278 [] cert6278
  · simp
  · decide
def state6303 := stateFrom [27, 18, 1, 0] 1140998178 138682896
def cert6303 : SearchTree := .node [(10, .node []), (13, .node [])]
theorem tree6303 : Closed state6303 := by
  apply closeTree state6303 [] cert6303
  · simp
  · decide
end E34C.Sorted31

namespace E34C.Sorted31
set_option maxRecDepth 10000
def state6322 := stateFrom [28, 18, 1, 0] 1208107026 270803976
def cert6322 : SearchTree := .node [(19, .node []), (23, .node [])]
theorem tree6322 : Closed state6322 := by
  apply closeTree state6322 [] cert6322
  · simp
  · decide
def state6335 := stateFrom [18, 1, 0] 1073889282 270336
def cert6335 : SearchTree := .node [(20, .node [(3, .node [(4, .node [(14, .node [(29, .node [])])])]), (4, .node []), (6, .node [])]), (21, .hole 0), (22, .hole 1), (23, .hole 2), (24, .hole 3), (26, .hole 4), (27, .hole 5), (28, .hole 6), (29, .node [])]
theorem tree6335 : Closed state6335 := by
  apply closeTree state6335 [state6209, state6226, state6242, state6260, state6278, state6303, state6322] cert6335
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree6209
    · exact tree6226
    · exact tree6242
    · exact tree6260
    · exact tree6278
    · exact tree6303
    · exact tree6322
  · decide
def state6410 := stateFrom [23, 19, 1, 0] 1078206978 143134992
def cert6410 : SearchTree := .node [(5, .node [(6, .node [(13, .node [(26, .node [])])])]), (6, .node []), (24, .node []), (28, .node [])]
theorem tree6410 : Closed state6410 := by
  apply closeTree state6410 [] cert6410
  · simp
  · decide
def state6460 := stateFrom [25, 19, 1, 0] 1090789506 34082880
def cert6460 : SearchTree := .node [(12, .node []), (20, .node []), (26, .node [])]
theorem tree6460 : Closed state6460 := by
  apply closeTree state6460 [] cert6460
  · simp
  · decide
def state6484 := stateFrom [26, 19, 1, 0] 1107566658 84414624
def cert6484 : SearchTree := .node [(8, .node []), (20, .node []), (27, .node [])]
theorem tree6484 : Closed state6484 := by
  apply closeTree state6484 [] cert6484
  · simp
  · decide
def state6495 := stateFrom [27, 19, 1, 0] 1141121058 143134992
def cert6495 : SearchTree := .node [(28, .node [])]
theorem tree6495 : Closed state6495 := by
  apply closeTree state6495 [] cert6495
  · simp
  · decide
def state6525 := stateFrom [28, 19, 1, 0] 1208229906 273158664
def cert6525 : SearchTree := .node [(15, .node []), (23, .node [(24, .node [(26, .node [])])]), (24, .node [])]
theorem tree6525 : Closed state6525 := by
  apply closeTree state6525 [] cert6525
  · simp
  · decide
def state6539 := stateFrom [29, 19, 1, 0] 1342447626 539497476
def cert6539 : SearchTree := .node [(16, .node [])]
theorem tree6539 : Closed state6539 := by
  apply closeTree state6539 [] cert6539
  · simp
  · decide
def state6540 := stateFrom [19, 1, 0] 1074012162 528384
def cert6540 : SearchTree := .node [(21, .node [(3, .node []), (8, .node [])]), (22, .node [(9, .node [])]), (23, .hole 0), (24, .node [(6, .node []), (11, .node [])]), (25, .hole 1), (26, .hole 2), (27, .hole 3), (28, .hole 4), (29, .hole 5)]
theorem tree6540 : Closed state6540 := by
  apply closeTree state6540 [state6410, state6460, state6484, state6495, state6525, state6539] cert6540
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree6410
    · exact tree6460
    · exact tree6484
    · exact tree6495
    · exact tree6525
    · exact tree6539
  · decide
def state6628 := stateFrom [27, 20, 1, 0] 1141379106 152045712
def cert6628 : SearchTree := .node [(8, .node []), (15, .node []), (21, .node []), (25, .node [])]
theorem tree6628 : Closed state6628 := by
  apply closeTree state6628 [] cert6628
  · simp
  · decide
def state6646 := stateFrom [28, 20, 1, 0] 1208487954 277874952
def cert6646 : SearchTree := .node [(16, .node []), (21, .node []), (24, .node [])]
theorem tree6646 : Closed state6646 := by
  apply closeTree state6646 [] cert6646
  · simp
  · decide
def state6660 := stateFrom [29, 20, 1, 0] 1342705674 542116356
def cert6660 : SearchTree := .node [(17, .node [])]
theorem tree6660 : Closed state6660 := by
  apply closeTree state6660 [] cert6660
  · simp
  · decide
def state6661 := stateFrom [20, 1, 0] 1074270210 1050624
def cert6661 : SearchTree := .node [(22, .node [(23, .node [])]), (23, .node [(11, .node [])]), (24, .node [(5, .node [])]), (25, .node [(27, .node [])]), (27, .hole 0), (28, .hole 1), (29, .hole 2)]
theorem tree6661 : Closed state6661 := by
  apply closeTree state6661 [state6628, state6646, state6660] cert6661
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree6628
    · exact tree6646
    · exact tree6660
  · decide
def state6741 := stateFrom [26, 21, 1, 0] 1108346946 69207072
def cert6741 : SearchTree := .node [(10, .node []), (15, .node []), (27, .node [])]
theorem tree6741 : Closed state6741 := by
  apply closeTree state6741 [] cert6741
  · simp
  · decide
def state6759 := stateFrom [27, 21, 1, 0] 1141901346 169870416
def cert6759 : SearchTree := .node [(16, .node []), (22, .node [])]
theorem tree6759 : Closed state6759 := by
  apply closeTree state6759 [] cert6759
  · simp
  · decide
def state6781 := stateFrom [28, 21, 1, 0] 1209010194 287310984
def cert6781 : SearchTree := .node [(9, .node []), (17, .node [])]
theorem tree6781 : Closed state6781 := by
  apply closeTree state6781 [] cert6781
  · simp
  · decide
def state6807 := stateFrom [29, 21, 1, 0] 1343227914 547357956
def cert6807 : SearchTree := .node [(9, .node []), (10, .node []), (18, .node []), (25, .node [])]
theorem tree6807 : Closed state6807 := by
  apply closeTree state6807 [] cert6807
  · simp
  · decide
def state6808 := stateFrom [21, 1, 0] 1074792450 2098176
def cert6808 : SearchTree := .node [(23, .node [(3, .node []), (14, .node [])]), (24, .node [(13, .node [])]), (25, .node [(14, .node [])]), (26, .hole 0), (27, .hole 1), (28, .hole 2), (29, .hole 3)]
theorem tree6808 : Closed state6808 := by
  apply closeTree state6808 [state6741, state6759, state6781, state6807] cert6808
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree6741
    · exact tree6759
    · exact tree6781
    · exact tree6807
  · decide
def state6875 := stateFrom [28, 22, 1, 0] 1210057746 306184776
def cert6875 : SearchTree := .node [(18, .node []), (23, .node []), (24, .node []), (26, .node [])]
theorem tree6875 : Closed state6875 := by
  apply closeTree state6875 [] cert6875
  · simp
  · decide
def state6890 := stateFrom [29, 22, 1, 0] 1344275466 557843076
def cert6890 : SearchTree := .node [(19, .node []), (25, .node []), (26, .node [])]
theorem tree6890 : Closed state6890 := by
  apply closeTree state6890 [] cert6890
  · simp
  · decide
def state6891 := stateFrom [22, 1, 0] 1075840002 4194816
def cert6891 : SearchTree := .node [(24, .node [(14, .node [])]), (25, .node [(15, .node []), (29, .node [])]), (26, .node [(16, .node []), (28, .node [])]), (28, .hole 0), (29, .hole 1)]
theorem tree6891 : Closed state6891 := by
  apply closeTree state6891 [state6875, state6890] cert6891
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree6875
    · exact tree6890
  · decide
def state6954 := stateFrom [28, 23, 1, 0] 1212154386 343933224
def cert6954 : SearchTree := .node [(6, .node []), (19, .node []), (24, .node [])]
theorem tree6954 : Closed state6954 := by
  apply closeTree state6954 [] cert6954
  · simp
  · decide
def state6974 := stateFrom [29, 23, 1, 0] 1346372106 578814276
def cert6974 : SearchTree := .node [(7, .node []), (20, .node []), (26, .node [])]
theorem tree6974 : Closed state6974 := by
  apply closeTree state6974 [] cert6974
  · simp
  · decide
def state6975 := stateFrom [23, 1, 0] 1077936642 8388864
def cert6975 : SearchTree := .node [(25, .node [(16, .node [])]), (26, .node [(17, .node [])]), (27, .node [(18, .node []), (25, .node []), (28, .node [])]), (28, .hole 0), (29, .hole 1)]
theorem tree6975 : Closed state6975 := by
  apply closeTree state6975 [state6954, state6974] cert6975
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree6954
    · exact tree6974
  · decide
def state7013 := stateFrom [29, 24, 1, 0] 1350566154 620757156
def cert7013 : SearchTree := .node [(21, .node []), (25, .node [])]
theorem tree7013 : Closed state7013 := by
  apply closeTree state7013 [] cert7013
  · simp
  · decide
end E34C.Sorted31
