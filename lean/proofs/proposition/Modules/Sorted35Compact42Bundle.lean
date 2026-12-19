import Sorted35Compact40Bundle

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state23796 := stateFrom [29, 14, 13, 31, 19, 1, 0] 18790875234 11055789204
def cert23796 : SearchTree := .node [(11, .node [(23, .node [])]), (23, .node []), (28, .node [])]
theorem tree23796 : Closed state23796 := by
  apply closeTree state23796 [] cert23796
  · simp
  · decide
def state23804 := stateFrom [34, 14, 13, 31, 19, 1, 0] 18790875234 15048765468
def cert23804 : SearchTree := .node [(33, .node [])]
theorem tree23804 : Closed state23804 := by
  apply closeTree state23804 [] cert23804
  · simp
  · decide
def state23805 := stateFrom [14, 13, 31, 19, 1, 0] 18790875234 2162782224
def cert23805 : SearchTree := .node [(5, .node [(23, .node [])]), (17, .node [(11, .node [(23, .node [])]), (16, .node []), (23, .node [])]), (29, .hole 0), (34, .hole 1)]
theorem tree23805 : Closed state23805 := by
  apply closeTree state23805 [state23796, state23804] cert23805
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree23796
    · exact tree23804
  · decide
def state23810 := stateFrom [13, 31, 19, 1, 0] 18790875234 2160668688
def cert23810 : SearchTree := .node [(14, .hole 0)]
theorem tree23810 : Closed state23810 := by
  apply closeTree state23810 [state23805] cert23810
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree23805
  · decide
def state23850 := stateFrom [32, 31, 19, 1, 0] 18258206754 6451433496
def cert23850 : SearchTree := .node []
theorem tree23850 : Closed state23850 := by
  apply closeTree state23850 [] cert23850
  · simp
  · decide
def state23851 := stateFrom [31, 19, 1, 0] 18254004258 2156466192
def cert23851 : SearchTree := .node [(13, .hole 0), (14, .node [(20, .node [(29, .node [(23, .node [])])])]), (20, .node []), (24, .node [(25, .node [])]), (25, .node []), (32, .hole 1)]
theorem tree23851 : Closed state23851 := by
  apply closeTree state23851 [state23810, state23850] cert23851
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree23810
    · exact tree23850
  · decide
def state23906 := stateFrom [14, 32, 19, 1, 0] 20401487922 4301873160
def cert23906 : SearchTree := .node [(15, .node [(17, .node [(22, .node [])]), (34, .node [(29, .node [])])]), (23, .node [(4, .node []), (26, .node [])])]
theorem tree23906 : Closed state23906 := by
  apply closeTree state23906 [] cert23906
  · simp
  · decide
def state23944 := stateFrom [28, 32, 19, 1, 0] 19394855442 4702413192
def cert23944 : SearchTree := .node []
theorem tree23944 : Closed state23944 := by
  apply closeTree state23944 [] cert23944
  · simp
  · decide
def state23946 := stateFrom [33, 32, 19, 1, 0] 19329859602 12889694220
def cert23946 : SearchTree := .node []
theorem tree23946 : Closed state23946 := by
  apply closeTree state23946 [] cert23946
  · simp
  · decide
def state23947 := stateFrom [32, 19, 1, 0] 19327746066 4299759624
def cert23947 : SearchTree := .node [(8, .node []), (14, .hole 0), (15, .node []), (20, .node []), (21, .node []), (23, .node [(28, .node [(9, .node [(13, .node [])])])]), (28, .hole 1), (33, .hole 2)]
theorem tree23947 : Closed state23947 := by
  apply closeTree state23947 [state23906, state23944, state23946] cert23947
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree23906
    · exact tree23944
    · exact tree23946
  · decide
def state23982 := stateFrom [31, 16, 15, 33, 19, 1, 0] 23622713370 9675853860
def cert23982 : SearchTree := .node [(27, .node []), (28, .node [])]
theorem tree23982 : Closed state23982 := by
  apply closeTree state23982 [] cert23982
  · simp
  · decide
def state23983 := stateFrom [16, 15, 33, 19, 1, 0] 23622713370 8593719300
def cert23983 : SearchTree := .node [(3, .node [(6, .node [(21, .node [])]), (7, .node [(21, .node [])]), (21, .node [])]), (31, .hole 0)]
theorem tree23983 : Closed state23983 := by
  apply closeTree state23983 [state23982] cert23983
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree23982
  · decide
def state23990 := stateFrom [15, 33, 19, 1, 0] 23622713370 8593719300
def cert23990 : SearchTree := .node [(16, .hole 0)]
theorem tree23990 : Closed state23990 := by
  apply closeTree state23990 [state23983] cert23990
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree23983
  · decide
def state24018 := stateFrom [33, 19, 1, 0] 21475229706 8592637956
def cert24018 : SearchTree := .node [(15, .hole 0), (16, .node []), (20, .node []), (22, .node []), (26, .node []), (30, .node [])]
theorem tree24018 : Closed state24018 := by
  apply closeTree state24018 [state23990] cert24018
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree23990
  · decide
def state24019 := stateFrom [19, 1, 0] 17180262402 589824
def cert24019 : SearchTree := .node [(21, .node [(4, .node []), (6, .node []), (22, .node [])]), (22, .hole 0), (23, .hole 1), (24, .hole 2), (25, .hole 3), (26, .hole 4), (27, .hole 5), (28, .hole 6), (29, .hole 7), (30, .hole 8), (31, .hole 9), (32, .hole 10), (33, .hole 11)]
theorem tree24019 : Closed state24019 := by
  apply closeTree state24019 [state23112, state23222, state23307, state23395, state23476, state23567, state23611, state23704, state23760, state23851, state23947, state24018] cert24019
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree23112
    · exact tree23222
    · exact tree23307
    · exact tree23395
    · exact tree23476
    · exact tree23567
    · exact tree23611
    · exact tree23704
    · exact tree23760
    · exact tree23851
    · exact tree23947
    · exact tree24018
  · decide
def state24047 := stateFrom [16, 4, 3, 22, 20, 1, 0] 17182965762 15582933084
def cert24047 : SearchTree := .node [(30, .node [(32, .node []), (33, .node [])]), (32, .node []), (33, .node [])]
theorem tree24047 : Closed state24047 := by
  apply closeTree state24047 [] cert24047
  · simp
  · decide
def state24053 := stateFrom [4, 3, 22, 20, 1, 0] 17182965762 15037669404
def cert24053 : SearchTree := .node [(14, .node [(13, .node [(33, .node [])]), (31, .node [(33, .node [])]), (32, .node []), (33, .node [])]), (16, .hole 0)]
theorem tree24053 : Closed state24053 := by
  apply closeTree state24053 [state24047] cert24053
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree24047
  · decide
def state24062 := stateFrom [3, 22, 20, 1, 0] 17182965762 12890185740
def cert24062 : SearchTree := .node [(4, .hole 0)]
theorem tree24062 : Closed state24062 := by
  apply closeTree state24062 [state24053] cert24062
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree24053
  · decide
def state24101 := stateFrom [22, 20, 1, 0] 17182572546 8595218436
def cert24101 : SearchTree := .node [(3, .hole 0), (4, .node []), (6, .node [(23, .node [(16, .node [])])]), (8, .node []), (23, .node [])]
theorem tree24101 : Closed state24101 := by
  apply closeTree state24101 [state24062] cert24101
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree24062
  · decide
def state24148 := stateFrom [24, 23, 20, 1, 0] 19332145170 4321220616
def cert24148 : SearchTree := .node []
theorem tree24148 : Closed state24148 := by
  apply closeTree state24148 [] cert24148
  · simp
  · decide
def state24153 := stateFrom [33, 23, 20, 1, 0] 17218216962 12894375948
def cert24153 : SearchTree := .node []
theorem tree24153 : Closed state24153 := by
  apply closeTree state24153 [] cert24153
  · simp
  · decide
def state24154 := stateFrom [23, 20, 1, 0] 17184661506 4304441352
def cert24154 : SearchTree := .node [(4, .node [(21, .node [(16, .node [(15, .node []), (32, .node [])])])]), (6, .node []), (7, .node []), (21, .node []), (24, .hole 0), (33, .hole 1)]
theorem tree24154 : Closed state24154 := by
  apply closeTree state24154 [state24148, state24153] cert24154
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree24148
    · exact tree24153
  · decide
def state24259 := stateFrom [31, 25, 20, 1, 0] 17734109250 3255862320
def cert24259 : SearchTree := .node []
theorem tree24259 : Closed state24259 := by
  apply closeTree state24259 [] cert24259
  · simp
  · decide
def state24262 := stateFrom [25, 20, 1, 0] 17197238274 1108378656
def cert24262 : SearchTree := .node [(4, .node []), (6, .node []), (8, .node []), (9, .node []), (14, .node []), (21, .node []), (22, .node []), (26, .node []), (31, .hole 0)]
theorem tree24262 : Closed state24262 := by
  apply closeTree state24262 [state24259] cert24262
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree24259
  · decide
def state24307 := stateFrom [33, 26, 20, 1, 0] 17486652546 13489963596
def cert24307 : SearchTree := .node []
theorem tree24307 : Closed state24307 := by
  apply closeTree state24307 [] cert24307
  · simp
  · decide
def state24308 := stateFrom [26, 20, 1, 0] 17214014466 605061696
def cert24308 : SearchTree := .node [(4, .node []), (7, .node []), (15, .node []), (18, .node []), (21, .node []), (23, .node []), (27, .node []), (30, .node []), (33, .hole 0)]
theorem tree24308 : Closed state24308 := by
  apply closeTree state24308 [state24307] cert24308
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree24307
  · decide
def state24357 := stateFrom [27, 20, 1, 0] 17247568386 403734912
def cert24357 : SearchTree := .node [(3, .node []), (8, .node []), (11, .node [(29, .node [])]), (18, .node []), (29, .node [])]
theorem tree24357 : Closed state24357 := by
  apply closeTree state24357 [] cert24357
  · simp
  · decide
end E34C.Sorted35

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state24397 := stateFrom [16, 21, 13, 29, 20, 1, 0] 17583112578 8135963256
def cert24397 : SearchTree := .node [(15, .node [(24, .node [])]), (23, .node []), (24, .node [])]
theorem tree24397 : Closed state24397 := by
  apply closeTree state24397 [] cert24397
  · simp
  · decide
def state24412 := stateFrom [34, 21, 13, 29, 20, 1, 0] 17583112578 10283446884
def cert24412 : SearchTree := .node [(18, .node [(33, .node [])]), (26, .node []), (33, .node [])]
theorem tree24412 : Closed state24412 := by
  apply closeTree state24412 [] cert24412
  · simp
  · decide
def state24413 := stateFrom [21, 13, 29, 20, 1, 0] 17583112578 619770432
def cert24413 : SearchTree := .node [(7, .node [(15, .node []), (23, .node []), (26, .node [])]), (16, .hole 0), (34, .hole 1)]
theorem tree24413 : Closed state24413 := by
  apply closeTree state24413 [state24397, state24412] cert24413
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree24397
    · exact tree24412
  · decide
def state24417 := stateFrom [13, 29, 20, 1, 0] 17448894594 617656896
def cert24417 : SearchTree := .node [(21, .hole 0)]
theorem tree24417 : Closed state24417 := by
  apply closeTree state24417 [state24413] cert24417
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree24413
  · decide
def state24438 := stateFrom [29, 20, 1, 0] 17448894594 605061696
def cert24438 : SearchTree := .node [(4, .node []), (12, .node []), (13, .hole 0), (21, .node []), (22, .node []), (27, .node []), (30, .node [])]
theorem tree24438 : Closed state24438 := by
  apply closeTree state24438 [state24417] cert24438
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree24417
  · decide
def state24485 := stateFrom [30, 20, 1, 0] 17717329986 1108378656
def cert24485 : SearchTree := .node [(4, .node []), (11, .node []), (14, .node []), (21, .node []), (24, .node []), (26, .node []), (27, .node []), (31, .node [])]
theorem tree24485 : Closed state24485 := by
  apply closeTree state24485 [] cert24485
  · simp
  · decide
def state24568 := stateFrom [29, 26, 25, 31, 20, 1, 0] 18791071842 15419346588
def cert24568 : SearchTree := .node [(13, .node []), (23, .node []), (28, .node [])]
theorem tree24568 : Closed state24568 := by
  apply closeTree state24568 [] cert24568
  · simp
  · decide
def state24577 := stateFrom [34, 26, 25, 31, 20, 1, 0] 18791071842 15287242524
def cert24577 : SearchTree := .node [(18, .node []), (28, .node []), (33, .node [])]
theorem tree24577 : Closed state24577 := by
  apply closeTree state24577 [] cert24577
  · simp
  · decide
def state24578 := stateFrom [26, 25, 31, 20, 1, 0] 18791071842 2266009104
def cert24578 : SearchTree := .node [(5, .node [(11, .node [])]), (16, .node [(11, .node [(22, .node [])]), (22, .node [])]), (29, .hole 0), (34, .hole 1)]
theorem tree24578 : Closed state24578 := by
  apply closeTree state24578 [state24568, state24577] cert24578
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree24568
    · exact tree24577
  · decide
def state24580 := stateFrom [25, 31, 20, 1, 0] 18791071842 2198899728
def cert24580 : SearchTree := .node [(26, .hole 0)]
theorem tree24580 : Closed state24580 := by
  apply closeTree state24580 [state24578] cert24580
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree24578
  · decide
def state24585 := stateFrom [31, 20, 1, 0] 18254200866 2165344272
def cert24585 : SearchTree := .node [(4, .node []), (8, .node []), (12, .node []), (15, .node []), (21, .node []), (25, .hole 0), (26, .node []), (32, .node [])]
theorem tree24585 : Closed state24585 := by
  apply closeTree state24585 [state24580] cert24585
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree24580
  · decide
def state24619 := stateFrom [32, 20, 1, 0] 19327942674 4304441352
def cert24619 : SearchTree := .node [(13, .node []), (18, .node []), (21, .node []), (24, .node []), (33, .node [])]
theorem tree24619 : Closed state24619 := by
  apply closeTree state24619 [] cert24619
  · simp
  · decide
def state24663 := stateFrom [30, 33, 20, 1, 0] 21508981770 10205831268
def cert24663 : SearchTree := .node []
theorem tree24663 : Closed state24663 := by
  apply closeTree state24663 [] cert24663
  · simp
  · decide
def state24664 := stateFrom [33, 20, 1, 0] 21475426314 8595218436
def cert24664 : SearchTree := .node [(6, .node []), (9, .node []), (14, .node []), (15, .node []), (21, .node []), (23, .node []), (26, .node []), (27, .node []), (30, .hole 0)]
theorem tree24664 : Closed state24664 := by
  apply closeTree state24664 [state24663] cert24664
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree24663
  · decide
def state24665 := stateFrom [20, 1, 0] 17180459010 1081344
def cert24665 : SearchTree := .node [(22, .hole 0), (23, .hole 1), (24, .node [(3, .node []), (8, .node []), (21, .node []), (22, .node []), (25, .node []), (32, .node [])]), (25, .hole 2), (26, .hole 3), (27, .hole 4), (29, .hole 5), (30, .hole 6), (31, .hole 7), (32, .hole 8), (33, .hole 9)]
theorem tree24665 : Closed state24665 := by
  apply closeTree state24665 [state24101, state24154, state24262, state24308, state24357, state24438, state24485, state24585, state24619, state24664] cert24665
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree24101
    · exact tree24154
    · exact tree24262
    · exact tree24308
    · exact tree24357
    · exact tree24438
    · exact tree24485
    · exact tree24585
    · exact tree24619
    · exact tree24664
  · decide
def state24719 := stateFrom [10, 23, 21, 1, 0] 17201932290 8701105668
def cert24719 : SearchTree := .node []
theorem tree24719 : Closed state24719 := by
  apply closeTree state24719 [] cert24719
  · simp
  · decide
def state24724 := stateFrom [24, 23, 21, 1, 0] 21480120330 8617220100
def cert24724 : SearchTree := .node []
theorem tree24724 : Closed state24724 := by
  apply closeTree state24724 [] cert24724
  · simp
  · decide
def state24730 := stateFrom [23, 21, 1, 0] 17185153026 8600440836
def cert24730 : SearchTree := .node [(3, .node [(4, .node [])]), (4, .node [(5, .node [])]), (5, .node [(6, .node [])]), (6, .node []), (8, .node []), (10, .hole 0), (24, .hole 1)]
theorem tree24730 : Closed state24730 := by
  apply closeTree state24730 [state24719, state24724] cert24730
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree24719
    · exact tree24724
  · decide
def state24784 := stateFrom [33, 24, 21, 1, 0] 17256452610 12903794700
def cert24784 : SearchTree := .node []
theorem tree24784 : Closed state24784 := by
  apply closeTree state24784 [] cert24784
  · simp
  · decide
def state24785 := stateFrom [24, 21, 1, 0] 17189343234 4313860104
def cert24785 : SearchTree := .node [(4, .node [(5, .node []), (22, .node [])]), (5, .node []), (6, .node []), (9, .node []), (22, .node []), (25, .node []), (33, .hole 0)]
theorem tree24785 : Closed state24785 := by
  apply closeTree state24785 [state24784] cert24785
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree24784
  · decide
def state24817 := stateFrom [19, 6, 5, 25, 21, 1, 0] 17198319618 12388295796
def cert24817 : SearchTree := .node [(3, .node []), (18, .node [])]
theorem tree24817 : Closed state24817 := by
  apply closeTree state24817 [] cert24817
  · simp
  · decide
def state24829 := stateFrom [34, 6, 5, 25, 21, 1, 0] 17198319618 12723447540
def cert24829 : SearchTree := .node [(18, .node [(23, .node [])]), (23, .node []), (33, .node [])]
theorem tree24829 : Closed state24829 := by
  apply closeTree state24829 [] cert24829
  · simp
  · decide
def state24830 := stateFrom [6, 5, 25, 21, 1, 0] 17198319618 3793765488
def cert24830 : SearchTree := .node [(11, .node [(27, .node [(31, .node [])]), (31, .node [])]), (15, .node [(31, .node [])]), (19, .hole 0), (34, .hole 1)]
theorem tree24830 : Closed state24830 := by
  apply closeTree state24830 [state24817, state24829] cert24830
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree24817
    · exact tree24829
  · decide
def state24839 := stateFrom [5, 25, 21, 1, 0] 17198319618 3256894512
def cert24839 : SearchTree := .node [(6, .hole 0)]
theorem tree24839 : Closed state24839 := by
  apply closeTree state24839 [state24830] cert24839
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree24830
  · decide
def state24880 := stateFrom [25, 21, 1, 0] 17197729794 2183152656
def cert24880 : SearchTree := .node [(5, .hole 0), (6, .node []), (10, .node []), (14, .node []), (22, .node []), (23, .node []), (26, .node [])]
theorem tree24880 : Closed state24880 := by
  apply closeTree state24880 [state24839] cert24880
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree24839
  · decide
end E34C.Sorted35
