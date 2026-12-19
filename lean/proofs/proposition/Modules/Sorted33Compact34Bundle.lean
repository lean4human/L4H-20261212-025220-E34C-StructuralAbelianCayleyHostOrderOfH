import Sorted33Compact32Bundle

namespace E34C.Sorted33
set_option maxRecDepth 10000
def state21027 := stateFrom [11, 9, 3, 0] 1241514312 2168457732
def cert21027 : SearchTree := .node [(5, .node []), (10, .node []), (12, .node []), (14, .node [(17, .node [])]), (15, .node []), (17, .node [])]
theorem tree21027 : Closed state21027 := by
  apply closeTree state21027 [] cert21027
  · simp
  · decide
def state21073 := stateFrom [17, 14, 9, 3, 0] 1245710664 285950496
def cert21073 : SearchTree := .node [(20, .node [(27, .node [(5, .node [(19, .node [])]), (16, .node []), (19, .node [])])])]
theorem tree21073 : Closed state21073 := by
  apply closeTree state21073 [] cert21073
  · simp
  · decide
def state21082 := stateFrom [14, 9, 3, 0] 1212155976 285753888
def cert21082 : SearchTree := .node [(8, .node []), (12, .node []), (17, .hole 0), (20, .node []), (31, .node [])]
theorem tree21082 : Closed state21082 := by
  apply closeTree state21082 [state21073] cert21082
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree21073
  · decide
def state21148 := stateFrom [31, 20, 17, 9, 3, 0] 1212696648 2467504932
def cert21148 : SearchTree := .node [(19, .node [(5, .node []), (8, .node [(16, .node [])]), (16, .node [])]), (27, .node [(8, .node [])])]
theorem tree21148 : Closed state21148 := by
  apply closeTree state21148 [] cert21148
  · simp
  · decide
def state21150 := stateFrom [20, 17, 9, 3, 0] 1212696648 51585792
def cert21150 : SearchTree := .node [(23, .node [(19, .node [(8, .node [(16, .node [])]), (16, .node [])])]), (31, .hole 0)]
theorem tree21150 : Closed state21150 := by
  apply closeTree state21150 [state21148] cert21150
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree21148
  · decide
def state21186 := stateFrom [27, 31, 28, 17, 9, 3, 0] 1212696648 7306970934
def cert21186 : SearchTree := .node [(5, .node []), (8, .node [(16, .node [])]), (16, .node []), (24, .node [])]
theorem tree21186 : Closed state21186 := by
  apply closeTree state21186 [] cert21186
  · simp
  · decide
def state21188 := stateFrom [31, 28, 17, 9, 3, 0] 1212696648 2466448164
def cert21188 : SearchTree := .node [(19, .node [(5, .node []), (8, .node [(16, .node [])]), (16, .node [])]), (27, .hole 0)]
theorem tree21188 : Closed state21188 := by
  apply closeTree state21188 [state21186] cert21188
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree21186
  · decide
def state21189 := stateFrom [28, 17, 9, 3, 0] 1212696648 318964512
def cert21189 : SearchTree := .node [(31, .hole 0)]
theorem tree21189 : Closed state21189 := by
  apply closeTree state21189 [state21188] cert21189
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree21188
  · decide
def state21193 := stateFrom [17, 9, 3, 0] 1208500296 50529024
def cert21193 : SearchTree := .node [(11, .node []), (12, .node []), (15, .node []), (20, .hole 0), (23, .node []), (28, .hole 1), (31, .node [])]
theorem tree21193 : Closed state21193 := by
  apply closeTree state21193 [state21150, state21189] cert21193
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree21150
    · exact tree21189
  · decide
def state21238 := stateFrom [25, 20, 9, 3, 0] 1476591720 55585536
def cert21238 : SearchTree := .node []
theorem tree21238 : Closed state21238 := by
  apply closeTree state21238 [] cert21238
  · simp
  · decide
def state21239 := stateFrom [26, 20, 9, 3, 0] 1208156232 97529472
def cert21239 : SearchTree := .node []
theorem tree21239 : Closed state21239 := by
  apply closeTree state21239 [] cert21239
  · simp
  · decide
def state21241 := stateFrom [20, 9, 3, 0] 1208156232 22030848
def cert21241 : SearchTree := .node [(1, .node []), (12, .node []), (14, .node []), (15, .node []), (23, .node [(26, .node [(16, .node [(13, .node [])])])]), (25, .hole 0), (26, .hole 1)]
theorem tree21241 : Closed state21241 := by
  apply closeTree state21241 [state21238, state21239] cert21241
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree21238
    · exact tree21239
  · decide
def state21254 := stateFrom [21, 9, 3, 0] 1208254536 18878976
def cert21254 : SearchTree := .node [(24, .node [])]
theorem tree21254 : Closed state21254 := by
  apply closeTree state21254 [] cert21254
  · simp
  · decide
def state21266 := stateFrom [24, 9, 3, 0] 1210060872 17072640
def cert21266 : SearchTree := .node []
theorem tree21266 : Closed state21266 := by
  apply closeTree state21266 [] cert21266
  · simp
  · decide
def state21267 := stateFrom [9, 3, 0] 1207959624 16777728
def cert21267 : SearchTree := .node [(10, .node [(2, .node []), (4, .node []), (12, .node []), (13, .node [(16, .node [(26, .node [])])]), (16, .node [])]), (11, .hole 0), (14, .hole 1), (17, .hole 2), (20, .hole 3), (21, .hole 4), (24, .hole 5)]
theorem tree21267 : Closed state21267 := by
  apply closeTree state21267 [state21027, state21082, state21193, state21241, state21254, state21266] cert21267
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree21027
    · exact tree21082
    · exact tree21193
    · exact tree21241
    · exact tree21254
    · exact tree21266
  · decide
def state21320 := stateFrom [12, 10, 3, 0] 1157628552 2157974532
def cert21320 : SearchTree := .node [(15, .node []), (17, .node []), (19, .node [])]
theorem tree21320 : Closed state21320 := by
  apply closeTree state21320 [] cert21320
  · simp
  · decide
def state21360 := stateFrom [26, 32, 17, 14, 10, 3, 0] 1145342088 4994061906
def cert21360 : SearchTree := .node [(4, .node [(8, .node [])]), (8, .node [])]
theorem tree21360 : Closed state21360 := by
  apply closeTree state21360 [] cert21360
  · simp
  · decide
def state21364 := stateFrom [32, 17, 14, 10, 3, 0] 1145342088 4840965138
def cert21364 : SearchTree := .node [(15, .node [(4, .node [])]), (22, .node [(4, .node []), (19, .node [])]), (26, .hole 0)]
theorem tree21364 : Closed state21364 := by
  apply closeTree state21364 [state21360] cert21364
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree21360
  · decide
def state21365 := stateFrom [17, 14, 10, 3, 0] 1145047176 545997840
def cert21365 : SearchTree := .node [(32, .hole 0)]
theorem tree21365 : Closed state21365 := by
  apply closeTree state21365 [state21364] cert21365
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree21364
  · decide
def state21371 := stateFrom [14, 10, 3, 0] 1145047176 545801232
def cert21371 : SearchTree := .node [(13, .node []), (17, .hole 0), (21, .node []), (32, .node [])]
theorem tree21371 : Closed state21371 := by
  apply closeTree state21371 [state21365] cert21371
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree21365
  · decide
def state21397 := stateFrom [15, 10, 3, 0] 1142952072 277120032
def cert21397 : SearchTree := .node [(8, .node []), (17, .node []), (22, .node []), (27, .node [])]
theorem tree21397 : Closed state21397 := by
  apply closeTree state21397 [] cert21397
  · simp
  · decide
def state21427 := stateFrom [16, 10, 3, 0] 1141907592 142804032
def cert21427 : SearchTree := .node [(9, .node []), (17, .node []), (19, .node [])]
theorem tree21427 : Closed state21427 := by
  apply closeTree state21427 [] cert21427
  · simp
  · decide
def state21459 := stateFrom [19, 10, 3, 0] 1141047432 25708032
def cert21459 : SearchTree := .node [(2, .node []), (13, .node []), (22, .node []), (27, .node []), (31, .node [])]
theorem tree21459 : Closed state21459 := by
  apply closeTree state21459 [] cert21459
  · simp
  · decide
def state21511 := stateFrom [20, 10, 3, 0] 1141047432 9446400
def cert21511 : SearchTree := .node [(4, .node []), (13, .node [(27, .node [(14, .node [])])]), (27, .node [])]
theorem tree21511 : Closed state21511 := by
  apply closeTree state21511 [] cert21511
  · simp
  · decide
def state21551 := stateFrom [30, 17, 14, 21, 10, 3, 0] 1678016664 167476800
def cert21551 : SearchTree := .node [(27, .node [])]
theorem tree21551 : Closed state21551 := by
  apply closeTree state21551 [] cert21551
  · simp
  · decide
def state21553 := stateFrom [17, 14, 21, 10, 3, 0] 1678016664 15424512
def cert21553 : SearchTree := .node [(4, .node [(22, .node [])]), (15, .node [(22, .node [])]), (26, .node [(22, .node []), (23, .node [])]), (30, .hole 0)]
theorem tree21553 : Closed state21553 := by
  apply closeTree state21553 [state21551] cert21553
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree21551
  · decide
def state21555 := stateFrom [14, 21, 10, 3, 0] 1678016664 15227904
def cert21555 : SearchTree := .node [(17, .hole 0)]
theorem tree21555 : Closed state21555 := by
  apply closeTree state21555 [state21553] cert21555
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree21553
  · decide
end E34C.Sorted33

namespace E34C.Sorted33
set_option maxRecDepth 10000
def state21601 := stateFrom [30, 28, 25, 21, 10, 3, 0] 1678016664 2616213348
def cert21601 : SearchTree := .node [(27, .node [])]
theorem tree21601 : Closed state21601 := by
  apply closeTree state21601 [] cert21601
  · simp
  · decide
def state21602 := stateFrom [28, 25, 21, 10, 3, 0] 1678016664 316677408
def cert21602 : SearchTree := .node [(4, .node [(1, .node []), (11, .node [])]), (15, .node [(11, .node [])]), (26, .node [(11, .node [])]), (30, .hole 0)]
theorem tree21602 : Closed state21602 := by
  apply closeTree state21602 [state21601] cert21602
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree21601
  · decide
def state21603 := stateFrom [25, 21, 10, 3, 0] 1678016664 48241920
def cert21603 : SearchTree := .node [(28, .hole 0)]
theorem tree21603 : Closed state21603 := by
  apply closeTree state21603 [state21602] cert21603
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree21602
  · decide
def state21605 := stateFrom [21, 10, 3, 0] 1141145736 14687232
def cert21605 : SearchTree := .node [(13, .node []), (14, .hole 0), (17, .node []), (24, .node []), (25, .hole 1), (28, .node [])]
theorem tree21605 : Closed state21605 := by
  apply closeTree state21605 [state21555, state21603] cert21605
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree21555
    · exact tree21603
  · decide
def state21632 := stateFrom [22, 10, 3, 0] 1141391496 14687232
def cert21632 : SearchTree := .node [(8, .node []), (15, .node []), (16, .node []), (24, .node []), (25, .node [])]
theorem tree21632 : Closed state21632 := by
  apply closeTree state21632 [] cert21632
  · simp
  · decide
def state21663 := stateFrom [24, 10, 3, 0] 1142952072 25708032
def cert21663 : SearchTree := .node [(13, .node []), (17, .node []), (22, .node []), (27, .node []), (31, .node [])]
theorem tree21663 : Closed state21663 := by
  apply closeTree state21663 [] cert21663
  · simp
  · decide
def state21709 := stateFrom [27, 10, 3, 0] 1157628552 142804032
def cert21709 : SearchTree := .node [(1, .node []), (2, .node []), (13, .node []), (19, .node [])]
theorem tree21709 : Closed state21709 := by
  apply closeTree state21709 [] cert21709
  · simp
  · decide
def state21739 := stateFrom [28, 10, 3, 0] 1174405512 277120032
def cert21739 : SearchTree := .node [(2, .node []), (17, .node [(21, .node [(22, .node [])])]), (21, .node [])]
theorem tree21739 : Closed state21739 := by
  apply closeTree state21739 [] cert21739
  · simp
  · decide
def state21789 := stateFrom [21, 29, 10, 3, 0] 1178601864 548197392
def cert21789 : SearchTree := .node [(32, .node [(30, .node [(19, .node [])])])]
theorem tree21789 : Closed state21789 := by
  apply closeTree state21789 [] cert21789
  · simp
  · decide
def state21795 := stateFrom [27, 29, 10, 3, 0] 3288531084 696796752
def cert21795 : SearchTree := .node []
theorem tree21795 : Closed state21795 := by
  apply closeTree state21795 [] cert21795
  · simp
  · decide
def state21796 := stateFrom [28, 29, 10, 3, 0] 5436113034 847791408
def cert21796 : SearchTree := .node []
theorem tree21796 : Closed state21796 := by
  apply closeTree state21796 [] cert21796
  · simp
  · decide
def state21797 := stateFrom [32, 29, 10, 3, 0] 1145047176 4840768530
def cert21797 : SearchTree := .node []
theorem tree21797 : Closed state21797 := by
  apply closeTree state21797 [] cert21797
  · simp
  · decide
def state21798 := stateFrom [29, 10, 3, 0] 1140850824 545801232
def cert21798 : SearchTree := .node [(8, .node []), (9, .node []), (11, .node []), (13, .node []), (17, .node []), (18, .node [(21, .node [])]), (21, .hole 0), (22, .node []), (27, .hole 1), (28, .hole 2), (32, .hole 3)]
theorem tree21798 : Closed state21798 := by
  apply closeTree state21798 [state21789, state21795, state21796, state21797] cert21798
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree21789
    · exact tree21795
    · exact tree21796
    · exact tree21797
  · decide
def state21828 := stateFrom [31, 10, 3, 0] 1409286312 2157974532
def cert21828 : SearchTree := .node [(1, .node []), (4, .node []), (13, .node []), (24, .node [])]
theorem tree21828 : Closed state21828 := by
  apply closeTree state21828 [] cert21828
  · simp
  · decide
def state21873 := stateFrom [30, 17, 14, 32, 10, 3, 0] 1678016664 6591048774
def cert21873 : SearchTree := .node [(27, .node [])]
theorem tree21873 : Closed state21873 := by
  apply closeTree state21873 [] cert21873
  · simp
  · decide
def state21875 := stateFrom [17, 14, 32, 10, 3, 0] 1678016664 4308290562
def cert21875 : SearchTree := .node [(4, .node [(22, .node [])]), (15, .node [(22, .node [])]), (26, .node [(22, .node []), (23, .node [])]), (30, .hole 0)]
theorem tree21875 : Closed state21875 := by
  apply closeTree state21875 [state21873] cert21875
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree21873
  · decide
def state21878 := stateFrom [14, 32, 10, 3, 0] 1678016664 4308093954
def cert21878 : SearchTree := .node [(17, .hole 0)]
theorem tree21878 : Closed state21878 := by
  apply closeTree state21878 [state21875] cert21878
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree21875
  · decide
def state21924 := stateFrom [30, 28, 25, 32, 10, 3, 0] 1678016664 6892301670
def cert21924 : SearchTree := .node [(27, .node [])]
theorem tree21924 : Closed state21924 := by
  apply closeTree state21924 [] cert21924
  · simp
  · decide
def state21925 := stateFrom [28, 25, 32, 10, 3, 0] 1678016664 4609543458
def cert21925 : SearchTree := .node [(4, .node [(1, .node []), (11, .node [])]), (15, .node [(11, .node [])]), (26, .node [(11, .node [])]), (30, .hole 0)]
theorem tree21925 : Closed state21925 := by
  apply closeTree state21925 [state21924] cert21925
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree21924
  · decide
def state21926 := stateFrom [25, 32, 10, 3, 0] 1678016664 4341107970
def cert21926 : SearchTree := .node [(28, .hole 0)]
theorem tree21926 : Closed state21926 := by
  apply closeTree state21926 [state21925] cert21926
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree21925
  · decide
def state21929 := stateFrom [32, 10, 3, 0] 1677721752 4307553282
def cert21929 : SearchTree := .node [(2, .node []), (13, .node []), (14, .hole 0), (17, .node []), (18, .node []), (25, .hole 1), (28, .node [])]
theorem tree21929 : Closed state21929 := by
  apply closeTree state21929 [state21878, state21926] cert21929
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree21878
    · exact tree21926
  · decide
def state21930 := stateFrom [10, 3, 0] 1140850824 8389632
def cert21930 : SearchTree := .node [(11, .node [(14, .node [(18, .node [])]), (18, .node []), (27, .node [])]), (12, .hole 0), (14, .hole 1), (15, .hole 2), (16, .hole 3), (19, .hole 4), (20, .hole 5), (21, .hole 6), (22, .hole 7), (24, .hole 8), (25, .node [(21, .node []), (32, .node [])]), (27, .hole 9), (28, .hole 10), (29, .hole 11), (31, .hole 12), (32, .hole 13)]
theorem tree21930 : Closed state21930 := by
  apply closeTree state21930 [state21320, state21371, state21397, state21427, state21459, state21511, state21605, state21632, state21663, state21709, state21739, state21798, state21828, state21929] cert21930
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree21320
    · exact tree21371
    · exact tree21397
    · exact tree21427
    · exact tree21459
    · exact tree21511
    · exact tree21605
    · exact tree21632
    · exact tree21663
    · exact tree21709
    · exact tree21739
    · exact tree21798
    · exact tree21828
    · exact tree21929
  · decide
def state21987 := stateFrom [13, 11, 3, 0] 1115686152 2152736772
def cert21987 : SearchTree := .node [(5, .node []), (16, .node [(21, .node [])]), (18, .node []), (21, .node [])]
theorem tree21987 : Closed state21987 := by
  apply closeTree state21987 [] cert21987
  · simp
  · decide
def state22036 := stateFrom [16, 11, 3, 0] 1108353288 272828448
def cert22036 : SearchTree := .node [(1, .node [(31, .node [(10, .node [])])]), (19, .node []), (24, .node []), (29, .node []), (31, .node [])]
theorem tree22036 : Closed state22036 := by
  apply closeTree state22036 [] cert22036
  · simp
  · decide
def state22061 := stateFrom [17, 11, 3, 0] 1107837192 138610752
def cert22061 : SearchTree := .node [(9, .node []), (20, .node []), (31, .node [])]
theorem tree22061 : Closed state22061 := by
  apply closeTree state22061 [] cert22061
  · simp
  · decide
def state22087 := stateFrom [20, 11, 3, 0] 1107493128 22030848
def cert22087 : SearchTree := .node [(4, .node []), (14, .node []), (23, .node []), (32, .node [])]
theorem tree22087 : Closed state22087 := by
  apply closeTree state22087 [] cert22087
  · simp
  · decide
def state22131 := stateFrom [29, 21, 11, 3, 0] 1107591432 618667152
def cert22131 : SearchTree := .node []
theorem tree22131 : Closed state22131 := by
  apply closeTree state22131 [] cert22131
  · simp
  · decide
end E34C.Sorted33
