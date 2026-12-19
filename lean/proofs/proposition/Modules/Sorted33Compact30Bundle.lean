import Sorted33Compact28Bundle

namespace E34C.Sorted33
set_option maxRecDepth 10000
def state18388 := stateFrom [22, 21, 20, 5, 3, 0] 7516389390 276625440
def cert18388 : SearchTree := .node [(16, .node [(13, .node []), (14, .node []), (15, .node [])]), (30, .node [(29, .node [])]), (31, .node [(15, .node [])]), (32, .hole 0)]
theorem tree18388 : Closed state18388 := by
  apply closeTree state18388 [state18387] cert18388
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree18387
  · decide
def state18391 := stateFrom [21, 20, 5, 3, 0] 7516389390 271888416
def cert18391 : SearchTree := .node [(22, .hole 0)]
theorem tree18391 : Closed state18391 := by
  apply closeTree state18391 [state18388] cert18391
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree18388
  · decide
def state18400 := stateFrom [20, 5, 3, 0] 3221422092 269787168
def cert18400 : SearchTree := .node [(21, .hole 0), (22, .node [])]
theorem tree18400 : Closed state18400 := by
  apply closeTree state18400 [state18391] cert18400
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree18391
  · decide
def state18443 := stateFrom [23, 20, 21, 5, 3, 0] 7516487694 280179744
def cert18443 : SearchTree := .node [(15, .node [(14, .node []), (16, .node [])]), (31, .node [(16, .node []), (28, .node [])]), (32, .node [(29, .node [])])]
theorem tree18443 : Closed state18443 := by
  apply closeTree state18443 [] cert18443
  · simp
  · decide
def state18446 := stateFrom [20, 21, 5, 3, 0] 7516487694 271790112
def cert18446 : SearchTree := .node [(23, .hole 0)]
theorem tree18446 : Closed state18446 := by
  apply closeTree state18446 [state18443] cert18446
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree18443
  · decide
def state18459 := stateFrom [21, 5, 3, 0] 3221520396 270733344
def cert18459 : SearchTree := .node [(7, .node []), (8, .node []), (13, .node []), (20, .hole 0), (23, .node []), (24, .node [])]
theorem tree18459 : Closed state18459 := by
  apply closeTree state18459 [state18446] cert18459
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree18446
  · decide
def state18507 := stateFrom [22, 5, 3, 0] 3221766156 272828448
def cert18507 : SearchTree := .node [(7, .node []), (8, .node []), (20, .node [(23, .node [(32, .node [])])]), (23, .node []), (24, .node [])]
theorem tree18507 : Closed state18507 := by
  apply closeTree state18507 [] cert18507
  · simp
  · decide
def state18529 := stateFrom [23, 5, 3, 0] 3222282252 277120032
def cert18529 : SearchTree := .node [(21, .node []), (25, .node [])]
theorem tree18529 : Closed state18529 := by
  apply closeTree state18529 [] cert18529
  · simp
  · decide
def state18567 := stateFrom [24, 5, 3, 0] 3223326732 285753888
def cert18567 : SearchTree := .node [(8, .node []), (17, .node []), (22, .node []), (26, .node []), (27, .node [])]
theorem tree18567 : Closed state18567 := by
  apply closeTree state18567 [] cert18567
  · simp
  · decide
def state18594 := stateFrom [25, 5, 3, 0] 3225421836 303046944
def cert18594 : SearchTree := .node [(8, .node []), (16, .node []), (23, .node []), (27, .node []), (28, .node [])]
theorem tree18594 : Closed state18594 := by
  apply closeTree state18594 [] cert18594
  · simp
  · decide
def state18618 := stateFrom [26, 5, 3, 0] 3229615116 337645728
def cert18618 : SearchTree := .node [(8, .node []), (28, .node []), (32, .node [])]
theorem tree18618 : Closed state18618 := by
  apply closeTree state18618 [] cert18618
  · simp
  · decide
def state18652 := stateFrom [27, 5, 3, 0] 3238003212 406849632
def cert18652 : SearchTree := .node [(7, .node []), (8, .node []), (14, .node []), (18, .node []), (25, .node []), (29, .node [])]
theorem tree18652 : Closed state18652 := by
  apply closeTree state18652 [] cert18652
  · simp
  · decide
def state18677 := stateFrom [28, 5, 3, 0] 3254780172 276825120
def cert18677 : SearchTree := .node [(13, .node []), (20, .node [])]
theorem tree18677 : Closed state18677 := by
  apply closeTree state18677 [] cert18677
  · simp
  · decide
def state18702 := stateFrom [29, 5, 3, 0] 3288334476 822084144
def cert18702 : SearchTree := .node [(8, .node []), (17, .node []), (27, .node []), (32, .node [])]
theorem tree18702 : Closed state18702 := by
  apply closeTree state18702 [] cert18702
  · simp
  · decide
def state18733 := stateFrom [32, 5, 3, 0] 3758096412 4697620578
def cert18733 : SearchTree := .node [(8, .node []), (9, .node []), (28, .node [])]
theorem tree18733 : Closed state18733 := by
  apply closeTree state18733 [] cert18733
  · simp
  · decide
def state18734 := stateFrom [5, 3, 0] 3221225484 268435488
def cert18734 : SearchTree := .node [(6, .node [(8, .node []), (9, .node []), (20, .node []), (22, .node []), (23, .node [])]), (9, .hole 0), (10, .hole 1), (11, .hole 2), (12, .hole 3), (13, .hole 4), (14, .hole 5), (15, .hole 6), (16, .hole 7), (17, .hole 8), (19, .hole 9), (20, .hole 10), (21, .hole 11), (22, .hole 12), (23, .hole 13), (24, .hole 14), (25, .hole 15), (26, .hole 16), (27, .hole 17), (28, .hole 18), (29, .hole 19), (32, .hole 20)]
theorem tree18734 : Closed state18734 := by
  apply closeTree state18734 [state18004, state18084, state18105, state18134, state18178, state18199, state18220, state18244, state18275, state18354, state18400, state18459, state18507, state18529, state18567, state18594, state18618, state18652, state18677, state18702, state18733] cert18734
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree18004
    · exact tree18084
    · exact tree18105
    · exact tree18134
    · exact tree18178
    · exact tree18199
    · exact tree18220
    · exact tree18244
    · exact tree18275
    · exact tree18354
    · exact tree18400
    · exact tree18459
    · exact tree18507
    · exact tree18529
    · exact tree18567
    · exact tree18594
    · exact tree18618
    · exact tree18652
    · exact tree18677
    · exact tree18702
    · exact tree18733
  · decide
def state18797 := stateFrom [9, 7, 6, 3, 0] 3758096412 4513071810
def cert18797 : SearchTree := .node [(11, .node [(28, .node [(26, .node [])]), (29, .node [(27, .node [])]), (30, .node [(27, .node [])])])]
theorem tree18797 : Closed state18797 := by
  apply closeTree state18797 [] cert18797
  · simp
  · decide
def state18826 := stateFrom [15, 7, 6, 3, 0] 1660945176 4498690242
def cert18826 : SearchTree := .node []
theorem tree18826 : Closed state18826 := by
  apply closeTree state18826 [] cert18826
  · simp
  · decide
def state18831 := stateFrom [16, 7, 6, 3, 0] 1635780120 4497547458
def cert18831 : SearchTree := .node []
theorem tree18831 : Closed state18831 := by
  apply closeTree state18831 [] cert18831
  · simp
  · decide
def state18835 := stateFrom [17, 7, 6, 3, 0] 1623198744 4497031362
def cert18835 : SearchTree := .node []
theorem tree18835 : Closed state18835 := by
  apply closeTree state18835 [] cert18835
  · simp
  · decide
def state18840 := stateFrom [18, 7, 6, 3, 0] 1616910360 4496588994
def cert18840 : SearchTree := .node []
theorem tree18840 : Closed state18840 := by
  apply closeTree state18840 [] cert18840
  · simp
  · decide
def state18845 := stateFrom [22, 7, 6, 3, 0] 1611104280 4501031106
def cert18845 : SearchTree := .node []
theorem tree18845 : Closed state18845 := by
  apply closeTree state18845 [] cert18845
  · simp
  · decide
def state18848 := stateFrom [23, 7, 6, 3, 0] 1610809368 4505740482
def cert18848 : SearchTree := .node []
theorem tree18848 : Closed state18848 := by
  apply closeTree state18848 [] cert18848
  · simp
  · decide
def state18851 := stateFrom [25, 7, 6, 3, 0] 1611448344 4534045122
def cert18851 : SearchTree := .node []
theorem tree18851 : Closed state18851 := by
  apply closeTree state18851 [] cert18851
  · simp
  · decide
def state18855 := stateFrom [31, 7, 6, 3, 0] 1660945176 6912213222
def cert18855 : SearchTree := .node []
theorem tree18855 : Closed state18855 := by
  apply closeTree state18855 [] cert18855
  · simp
  · decide
def state18856 := stateFrom [7, 6, 3, 0] 1610612760 4496294082
def cert18856 : SearchTree := .node [(2, .node [(10, .node []), (11, .node [(29, .node [(25, .node [])])])]), (9, .hole 0), (10, .node [(25, .node [])]), (11, .node []), (15, .hole 1), (16, .hole 2), (17, .hole 3), (18, .hole 4), (22, .hole 5), (23, .hole 6), (25, .hole 7), (31, .hole 8)]
theorem tree18856 : Closed state18856 := by
  apply closeTree state18856 [state18797, state18826, state18831, state18835, state18840, state18845, state18848, state18851, state18855] cert18856
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree18797
    · exact tree18826
    · exact tree18831
    · exact tree18835
    · exact tree18840
    · exact tree18845
    · exact tree18848
    · exact tree18851
    · exact tree18855
  · decide
def state18920 := stateFrom [11, 8, 6, 3, 0] 1342177320 2319452484
def cert18920 : SearchTree := .node [(25, .node []), (26, .node [(15, .node [(10, .node [])]), (20, .node [])])]
theorem tree18920 : Closed state18920 := by
  apply closeTree state18920 [] cert18920
  · simp
  · decide
def state18949 := stateFrom [23, 8, 6, 3, 0] 1342668840 2324702532
def cert18949 : SearchTree := .node []
theorem tree18949 : Closed state18949 := by
  apply closeTree state18949 [] cert18949
  · simp
  · decide
def state18953 := stateFrom [25, 8, 6, 3, 0] 1342914600 2319452484
def cert18953 : SearchTree := .node []
theorem tree18953 : Closed state18953 := by
  apply closeTree state18953 [] cert18953
  · simp
  · decide
def state18955 := stateFrom [26, 8, 6, 3, 0] 1343529000 2390754756
def cert18955 : SearchTree := .node []
theorem tree18955 : Closed state18955 := by
  apply closeTree state18955 [] cert18955
  · simp
  · decide
def state18959 := stateFrom [8, 6, 3, 0] 1342177320 2315256132
def cert18959 : SearchTree := .node [(1, .node []), (7, .node []), (9, .node []), (11, .hole 0), (13, .node []), (15, .node []), (17, .node []), (18, .node []), (19, .node []), (23, .hole 1), (25, .hole 2), (26, .hole 3)]
theorem tree18959 : Closed state18959 := by
  apply closeTree state18959 [state18920, state18949, state18953, state18955] cert18959
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree18920
    · exact tree18949
    · exact tree18953
    · exact tree18955
  · decide
def state19004 := stateFrom [9, 10, 6, 3, 0] 5435818122 696256080
def cert19004 : SearchTree := .node [(11, .node [])]
theorem tree19004 : Closed state19004 := by
  apply closeTree state19004 [] cert19004
  · simp
  · decide
def state19009 := stateFrom [11, 10, 6, 3, 0] 5704253610 717229392
def cert19009 : SearchTree := .node []
theorem tree19009 : Closed state19009 := by
  apply closeTree state19009 [] cert19009
  · simp
  · decide
end E34C.Sorted33

namespace E34C.Sorted33
set_option maxRecDepth 10000
def state19043 := stateFrom [13, 10, 6, 3, 0] 1140850824 680535120
def cert19043 : SearchTree := .node [(28, .node [(11, .node []), (22, .node [(4, .node [])])]), (32, .node [(11, .node [])])]
theorem tree19043 : Closed state19043 := by
  apply closeTree state19043 [] cert19043
  · simp
  · decide
def state19093 := stateFrom [26, 32, 17, 10, 6, 3, 0] 1145342088 4993017426
def cert19093 : SearchTree := .node [(4, .node []), (8, .node [])]
theorem tree19093 : Closed state19093 := by
  apply closeTree state19093 [] cert19093
  · simp
  · decide
def state19096 := stateFrom [32, 17, 10, 6, 3, 0] 1145342088 4975182930
def cert19096 : SearchTree := .node [(11, .node [(4, .node [])]), (15, .node [(4, .node [])]), (22, .node [(4, .node [])]), (26, .hole 0)]
theorem tree19096 : Closed state19096 := by
  apply closeTree state19096 [state19093] cert19096
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree19093
  · decide
def state19097 := stateFrom [17, 10, 6, 3, 0] 1145047176 680215632
def cert19097 : SearchTree := .node [(28, .node [(11, .node [(4, .node [])]), (15, .node []), (22, .node [(4, .node [])])]), (32, .hole 0)]
theorem tree19097 : Closed state19097 := by
  apply closeTree state19097 [state19096] cert19097
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree19096
  · decide
def state19102 := stateFrom [19, 10, 6, 3, 0] 1158685320 680215632
def cert19102 : SearchTree := .node []
theorem tree19102 : Closed state19102 := by
  apply closeTree state19102 [] cert19102
  · simp
  · decide
def state19106 := stateFrom [24, 10, 6, 3, 0] 1141686408 698357328
def cert19106 : SearchTree := .node []
theorem tree19106 : Closed state19106 := by
  apply closeTree state19106 [] cert19106
  · simp
  · decide
def state19108 := stateFrom [25, 10, 6, 3, 0] 1141686408 717229392
def cert19108 : SearchTree := .node []
theorem tree19108 : Closed state19108 := by
  apply closeTree state19108 [] cert19108
  · simp
  · decide
def state19110 := stateFrom [28, 10, 6, 3, 0] 1145342088 981468528
def cert19110 : SearchTree := .node []
theorem tree19110 : Closed state19110 := by
  apply closeTree state19110 [] cert19110
  · simp
  · decide
def state19112 := stateFrom [32, 10, 6, 3, 0] 1145047176 4974445650
def cert19112 : SearchTree := .node []
theorem tree19112 : Closed state19112 := by
  apply closeTree state19112 [] cert19112
  · simp
  · decide
def state19113 := stateFrom [10, 6, 3, 0] 1140850824 679478352
def cert19113 : SearchTree := .node [(1, .node []), (8, .node [(9, .node [(30, .node [(27, .node []), (28, .node [])]), (31, .node [(28, .node [])])])]), (9, .hole 0), (11, .hole 1), (13, .hole 2), (17, .hole 3), (19, .hole 4), (24, .hole 5), (25, .hole 6), (28, .hole 7), (32, .hole 8)]
theorem tree19113 : Closed state19113 := by
  apply closeTree state19113 [state19004, state19009, state19043, state19097, state19102, state19106, state19108, state19110, state19112] cert19113
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree19004
    · exact tree19009
    · exact tree19043
    · exact tree19097
    · exact tree19102
    · exact tree19106
    · exact tree19108
    · exact tree19110
    · exact tree19112
  · decide
def state19180 := stateFrom [14, 11, 6, 3, 0] 1107296520 407390304
def cert19180 : SearchTree := .node [(31, .node [(25, .node [(5, .node []), (12, .node [])])])]
theorem tree19180 : Closed state19180 := by
  apply closeTree state19180 [] cert19180
  · simp
  · decide
def state19195 := stateFrom [24, 11, 6, 3, 0] 1108648200 425728608
def cert19195 : SearchTree := .node []
theorem tree19195 : Closed state19195 := by
  apply closeTree state19195 [] cert19195
  · simp
  · decide
def state19197 := stateFrom [26, 11, 6, 3, 0] 1108648200 482348256
def cert19197 : SearchTree := .node []
theorem tree19197 : Closed state19197 := by
  apply closeTree state19197 [] cert19197
  · simp
  · decide
def state19199 := stateFrom [29, 11, 6, 3, 0] 1115981064 1010829552
def cert19199 : SearchTree := .node []
theorem tree19199 : Closed state19199 := by
  apply closeTree state19199 [] cert19199
  · simp
  · decide
def state19200 := stateFrom [31, 11, 6, 3, 0] 1108353288 2554333284
def cert19200 : SearchTree := .node []
theorem tree19200 : Closed state19200 := by
  apply closeTree state19200 [] cert19200
  · simp
  · decide
def state19202 := stateFrom [11, 6, 3, 0] 1107296520 406849632
def cert19202 : SearchTree := .node [(2, .node []), (4, .node []), (9, .node [(10, .node [])]), (10, .node []), (14, .hole 0), (15, .node []), (19, .node []), (20, .node []), (24, .hole 1), (26, .hole 2), (29, .hole 3), (31, .hole 4)]
theorem tree19202 : Closed state19202 := by
  apply closeTree state19202 [state19180, state19195, state19197, state19199, state19200] cert19202
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree19180
    · exact tree19195
    · exact tree19197
    · exact tree19199
    · exact tree19200
  · decide
def state19264 := stateFrom [20, 12, 6, 3, 0] 1124614920 137572416
def cert19264 : SearchTree := .node []
theorem tree19264 : Closed state19264 := by
  apply closeTree state19264 [] cert19264
  · simp
  · decide
def state19265 := stateFrom [12, 6, 3, 0] 1090519560 136319040
def cert19265 : SearchTree := .node [(1, .node []), (4, .node []), (5, .node []), (7, .node []), (8, .node []), (10, .node []), (15, .node []), (17, .node []), (20, .hole 0)]
theorem tree19265 : Closed state19265 := by
  apply closeTree state19265 [state19264] cert19265
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree19264
  · decide
def state19320 := stateFrom [17, 14, 6, 3, 0] 1077938184 168509760
def cert19320 : SearchTree := .node [(32, .node [(15, .node [(4, .node [])]), (22, .node [(4, .node [])]), (26, .node [(4, .node []), (8, .node [])])])]
theorem tree19320 : Closed state19320 := by
  apply closeTree state19320 [] cert19320
  · simp
  · decide
def state19335 := stateFrom [14, 6, 3, 0] 1077938184 168313152
def cert19335 : SearchTree := .node [(9, .node []), (10, .node []), (17, .hole 0), (18, .node []), (19, .node []), (23, .node []), (29, .node []), (32, .node [])]
theorem tree19335 : Closed state19335 := by
  apply closeTree state19335 [state19320] cert19335
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree19320
  · decide
def state19395 := stateFrom [17, 6, 3, 0] 1074282504 138610752
def cert19395 : SearchTree := .node [(2, .node []), (8, .node []), (9, .node []), (13, .node []), (20, .node []), (24, .node []), (31, .node []), (32, .node [])]
theorem tree19395 : Closed state19395 := by
  apply closeTree state19395 [] cert19395
  · simp
  · decide
def state19429 := stateFrom [4, 20, 6, 3, 0] 3221422092 4967653458
def cert19429 : SearchTree := .node [(22, .node [(15, .node [(32, .node [])]), (16, .node [(14, .node []), (32, .node [])]), (31, .node [])])]
theorem tree19429 : Closed state19429 := by
  apply closeTree state19429 [] cert19429
  · simp
  · decide
def state19456 := stateFrom [32, 23, 5, 20, 6, 3, 0] 5369200650 3182982900
def cert19456 : SearchTree := .node [(14, .node []), (31, .node [])]
theorem tree19456 : Closed state19456 := by
  apply closeTree state19456 [] cert19456
  · simp
  · decide
def state19457 := stateFrom [23, 5, 20, 6, 3, 0] 5369200650 2560124004
def cert19457 : SearchTree := .node [(1, .node [(31, .node [])]), (15, .node [(14, .node []), (31, .node [])]), (16, .node [(31, .node [])]), (32, .hole 0)]
theorem tree19457 : Closed state19457 := by
  apply closeTree state19457 [state19456] cert19457
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree19456
  · decide
def state19461 := stateFrom [5, 20, 6, 3, 0] 5369200650 2551734372
def cert19461 : SearchTree := .node [(23, .hole 0)]
theorem tree19461 : Closed state19461 := by
  apply closeTree state19461 [state19457] cert19461
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree19457
  · decide
def state19484 := stateFrom [9, 20, 6, 3, 0] 1078134792 152592960
def cert19484 : SearchTree := .node [(31, .node [(8, .node [(5, .node [])]), (16, .node []), (30, .node [(5, .node []), (27, .node [])])])]
theorem tree19484 : Closed state19484 := by
  apply closeTree state19484 [] cert19484
  · simp
  · decide
def state19531 := stateFrom [23, 20, 6, 3, 0] 1073938440 144204864
def cert19531 : SearchTree := .node [(31, .node [(8, .node []), (30, .node [(5, .node [])])])]
theorem tree19531 : Closed state19531 := by
  apply closeTree state19531 [] cert19531
  · simp
  · decide
def state19533 := stateFrom [24, 20, 6, 3, 0] 1611104280 154694208
def cert19533 : SearchTree := .node []
theorem tree19533 : Closed state19533 := by
  apply closeTree state19533 [] cert19533
  · simp
  · decide
def state19535 := stateFrom [29, 20, 6, 3, 0] 1099105800 739795152
def cert19535 : SearchTree := .node []
theorem tree19535 : Closed state19535 := by
  apply closeTree state19535 [] cert19535
  · simp
  · decide
def state19536 := stateFrom [31, 20, 6, 3, 0] 1111689480 2551734372
def cert19536 : SearchTree := .node []
theorem tree19536 : Closed state19536 := by
  apply closeTree state19536 [] cert19536
  · simp
  · decide
end E34C.Sorted33
