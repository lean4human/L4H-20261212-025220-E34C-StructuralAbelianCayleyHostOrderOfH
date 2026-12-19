import Sorted34Compact70Bundle

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state43629 := stateFrom [30, 23, 2, 0] 4565508164 1216350352
def cert43629 : SearchTree := .node [(9, .node []), (10, .node []), (17, .node []), (24, .node []), (29, .node []), (31, .node [])]
theorem tree43629 : Closed state43629 := by
  apply closeTree state43629 [] cert43629
  · simp
  · decide
def state43663 := stateFrom [31, 23, 2, 0] 4833943588 2222983432
def cert43663 : SearchTree := .node [(10, .node []), (18, .node []), (27, .node []), (33, .node [])]
theorem tree43663 : Closed state43663 := by
  apply closeTree state43663 [] cert43663
  · simp
  · decide
def state43716 := stateFrom [33, 23, 2, 0] 6444556300 8615103490
def cert43716 : SearchTree := .node [(1, .node []), (7, .node []), (11, .node []), (20, .node []), (25, .node []), (28, .node [])]
theorem tree43716 : Closed state43716 := by
  apply closeTree state43716 [] cert43716
  · simp
  · decide
def state43717 := stateFrom [23, 2, 0] 4297072644 8390656
def cert43717 : SearchTree := .node [(24, .node [(3, .node []), (10, .node []), (11, .node []), (26, .node [])]), (26, .hole 0), (27, .hole 1), (28, .hole 2), (29, .hole 3), (30, .hole 4), (31, .hole 5), (33, .hole 6)]
theorem tree43717 : Closed state43717 := by
  apply closeTree state43717 [state43449, state43517, state43541, state43595, state43629, state43663, state43716] cert43717
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree43449
    · exact tree43517
    · exact tree43541
    · exact tree43595
    · exact tree43629
    · exact tree43663
    · exact tree43716
  · decide
def state43785 := stateFrom [27, 24, 2, 0] 4332720644 2298479752
def cert43785 : SearchTree := .node [(5, .node []), (7, .node []), (15, .node [(26, .node [])]), (18, .node []), (26, .node []), (33, .node [])]
theorem tree43785 : Closed state43785 := by
  apply closeTree state43785 [] cert43785
  · simp
  · decide
def state43869 := stateFrom [29, 24, 2, 0] 4433383556 553649184
def cert43869 : SearchTree := .node [(10, .node []), (17, .node [(31, .node [(32, .node [(18, .node []), (25, .node [])])])]), (26, .node []), (31, .node [])]
theorem tree43869 : Closed state43869 := by
  apply closeTree state43869 [] cert43869
  · simp
  · decide
def state43901 := stateFrom [31, 24, 2, 0] 4836036644 2298479752
def cert43901 : SearchTree := .node [(9, .node [(26, .node [])]), (19, .node []), (26, .node []), (33, .node [])]
theorem tree43901 : Closed state43901 := by
  apply closeTree state43901 [] cert43901
  · simp
  · decide
def state43937 := stateFrom [33, 24, 2, 0] 6446649356 8640267778
def cert43937 : SearchTree := .node [(1, .node []), (11, .node []), (21, .node []), (26, .node []), (27, .node [])]
theorem tree43937 : Closed state43937 := by
  apply closeTree state43937 [] cert43937
  · simp
  · decide
def state43938 := stateFrom [24, 2, 0] 4299165700 16778240
def cert43938 : SearchTree := .node [(25, .node [(3, .node []), (27, .node [])]), (27, .hole 0), (28, .node [(6, .node []), (16, .node [])]), (29, .hole 1), (31, .hole 2), (33, .hole 3)]
theorem tree43938 : Closed state43938 := by
  apply closeTree state43938 [state43785, state43869, state43901, state43937] cert43938
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree43785
    · exact tree43869
    · exact tree43901
    · exact tree43937
  · decide
def state43965 := stateFrom [22, 15, 3, 26, 25, 2, 0] 4324334596 12049769370
def cert43965 : SearchTree := .node [(20, .node []), (33, .node [])]
theorem tree43965 : Closed state43965 := by
  apply closeTree state43965 [] cert43965
  · simp
  · decide
def state43974 := stateFrom [32, 15, 3, 26, 25, 2, 0] 4324334596 12854141946
def cert43974 : SearchTree := .node [(20, .node [])]
theorem tree43974 : Closed state43974 := by
  apply closeTree state43974 [] cert43974
  · simp
  · decide
def state43975 := stateFrom [15, 3, 26, 25, 2, 0] 4324334596 10840744714
def cert43975 : SearchTree := .node [(10, .node [(20, .node []), (21, .node []), (33, .node [])]), (11, .node [(9, .node []), (21, .node []), (33, .node [])]), (22, .hole 0), (32, .hole 1)]
theorem tree43975 : Closed state43975 := by
  apply closeTree state43975 [state43965, state43974] cert43975
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree43965
    · exact tree43974
  · decide
def state43979 := stateFrom [3, 26, 25, 2, 0] 4324334596 10838082314
def cert43979 : SearchTree := .node [(15, .hole 0)]
theorem tree43979 : Closed state43979 := by
  apply closeTree state43979 [state43975] cert43979
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree43975
  · decide
def state43997 := stateFrom [26, 25, 2, 0] 4320136196 8690598658
def cert43997 : SearchTree := .node [(3, .hole 0), (15, .node [])]
theorem tree43997 : Closed state43997 := by
  apply closeTree state43997 [state43979] cert43997
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree43979
  · decide
def state44072 := stateFrom [29, 25, 2, 0] 4437575812 1644167728
def cert44072 : SearchTree := .node [(6, .node []), (8, .node []), (10, .node []), (14, .node []), (18, .node []), (22, .node []), (31, .node [])]
theorem tree44072 : Closed state44072 := by
  apply closeTree state44072 [] cert44072
  · simp
  · decide
def state44103 := stateFrom [30, 25, 2, 0] 4571793476 1644167728
def cert44103 : SearchTree := .node [(7, .node []), (14, .node []), (19, .node []), (24, .node []), (27, .node []), (31, .node [])]
theorem tree44103 : Closed state44103 := by
  apply closeTree state44103 [] cert44103
  · simp
  · decide
def state44141 := stateFrom [31, 25, 2, 0] 4840228900 2449474120
def cert44141 : SearchTree := .node [(8, .node []), (14, .node []), (20, .node []), (26, .node []), (27, .node []), (30, .node []), (33, .node [])]
theorem tree44141 : Closed state44141 := by
  apply closeTree state44141 [] cert44141
  · simp
  · decide
def state44204 := stateFrom [28, 33, 25, 2, 0] 6987712556 8959034178
def cert44204 : SearchTree := .node [(30, .node [(3, .node [(6, .node []), (8, .node [])]), (29, .node [(24, .node [])])])]
theorem tree44204 : Closed state44204 := by
  apply closeTree state44204 [] cert44204
  · simp
  · decide
def state44207 := stateFrom [33, 25, 2, 0] 6450841612 8690598658
def cert44207 : SearchTree := .node [(1, .node []), (12, .node []), (19, .node []), (22, .node []), (27, .node []), (28, .hole 0), (29, .node []), (30, .node [])]
theorem tree44207 : Closed state44207 := by
  apply closeTree state44207 [state44204] cert44207
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree44204
  · decide
def state44208 := stateFrom [25, 2, 0] 4303357956 33554944
def cert44208 : SearchTree := .node [(26, .hole 0), (28, .node [(5, .node []), (7, .node []), (17, .node []), (27, .node []), (30, .node []), (33, .node [])]), (29, .hole 1), (30, .hole 2), (31, .hole 3), (33, .hole 4)]
theorem tree44208 : Closed state44208 := by
  apply closeTree state44208 [state43997, state44072, state44103, state44141, state44207] cert44208
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree43997
    · exact tree44072
    · exact tree44103
    · exact tree44141
    · exact tree44207
  · decide
end E34C.Sorted34

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state44278 := stateFrom [29, 26, 2, 0] 4445963396 2751463720
def cert44278 : SearchTree := .node [(5, .node []), (19, .node []), (22, .node []), (28, .node []), (33, .node [])]
theorem tree44278 : Closed state44278 := by
  apply closeTree state44278 [] cert44278
  · simp
  · decide
def state44302 := stateFrom [30, 26, 2, 0] 4580181060 1140850960
def cert44302 : SearchTree := .node [(11, .node []), (20, .node []), (27, .node []), (29, .node [])]
theorem tree44302 : Closed state44302 := by
  apply closeTree state44302 [] cert44302
  · simp
  · decide
def state44365 := stateFrom [32, 28, 23, 33, 26, 2, 0] 6996100140 10177489874
def cert44365 : SearchTree := .node [(22, .node []), (27, .node [])]
theorem tree44365 : Closed state44365 := by
  apply closeTree state44365 [] cert44365
  · simp
  · decide
def state44366 := stateFrom [28, 23, 33, 26, 2, 0] 6996100140 9070193090
def cert44366 : SearchTree := .node [(3, .node [(6, .node []), (8, .node []), (27, .node [])]), (10, .node [(8, .node []), (15, .node [])]), (32, .hole 0)]
theorem tree44366 : Closed state44366 := by
  apply closeTree state44366 [state44365] cert44366
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree44365
  · decide
def state44368 := stateFrom [23, 33, 26, 2, 0] 6459229196 8801757570
def cert44368 : SearchTree := .node [(28, .hole 0)]
theorem tree44368 : Closed state44368 := by
  apply closeTree state44368 [state44366] cert44368
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree44366
  · decide
def state44371 := stateFrom [33, 26, 2, 0] 6459229196 8791261570
def cert44371 : SearchTree := .node [(1, .node []), (9, .node []), (16, .node []), (21, .node []), (23, .hole 0), (28, .node []), (29, .node [])]
theorem tree44371 : Closed state44371 := by
  apply closeTree state44371 [state44368] cert44371
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree44368
  · decide
def state44372 := stateFrom [26, 2, 0] 4311745540 67109120
def cert44372 : SearchTree := .node [(27, .node [(3, .node [(15, .node [(23, .node [])])]), (15, .node []), (16, .node []), (17, .node []), (29, .node [])]), (29, .hole 0), (30, .hole 1), (33, .hole 2)]
theorem tree44372 : Closed state44372 := by
  apply closeTree state44372 [state44278, state44302, state44371] cert44372
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree44278
    · exact tree44302
    · exact tree44371
  · decide
def state44430 := stateFrom [30, 27, 2, 0] 4596957764 3355443352
def cert44430 : SearchTree := .node [(5, .node []), (18, .node []), (21, .node []), (29, .node [])]
theorem tree44430 : Closed state44430 := by
  apply closeTree state44430 [] cert44430
  · simp
  · decide
def state44462 := stateFrom [31, 27, 2, 0] 4865393188 3355443352
def cert44462 : SearchTree := .node [(6, .node []), (13, .node []), (18, .node []), (22, .node []), (26, .node []), (33, .node [])]
theorem tree44462 : Closed state44462 := by
  apply closeTree state44462 [] cert44462
  · simp
  · decide
def state44496 := stateFrom [33, 27, 2, 0] 6476005900 8992587970
def cert44496 : SearchTree := .node [(1, .node []), (18, .node []), (24, .node []), (29, .node []), (30, .node [])]
theorem tree44496 : Closed state44496 := by
  apply closeTree state44496 [] cert44496
  · simp
  · decide
def state44497 := stateFrom [27, 2, 0] 4328522244 134217856
def cert44497 : SearchTree := .node [(28, .node [(3, .node [(19, .node [])]), (18, .node []), (19, .node []), (30, .node [])]), (30, .hole 0), (31, .hole 1), (33, .hole 2)]
theorem tree44497 : Closed state44497 := by
  apply closeTree state44497 [state44430, state44462, state44496] cert44497
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree44430
    · exact tree44462
    · exact tree44496
  · decide
def state44582 := stateFrom [23, 31, 28, 2, 0] 4898947364 2426415176
def cert44582 : SearchTree := .node [(33, .node [(8, .node [(3, .node []), (6, .node [])])])]
theorem tree44582 : Closed state44582 := by
  apply closeTree state44582 [] cert44582
  · simp
  · decide
def state44587 := stateFrom [31, 28, 2, 0] 4898947364 2415919176
def cert44587 : SearchTree := .node [(1, .node [(33, .node [])]), (18, .node []), (20, .node []), (23, .hole 0), (27, .node []), (30, .node []), (33, .node [])]
theorem tree44587 : Closed state44587 := by
  apply closeTree state44587 [state44582] cert44587
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree44582
  · decide
def state44637 := stateFrom [33, 28, 2, 0] 6509560076 9395241058
def cert44637 : SearchTree := .node [(1, .node []), (7, .node [(20, .node [(13, .node [])])]), (20, .node []), (25, .node []), (30, .node [])]
theorem tree44637 : Closed state44637 := by
  apply closeTree state44637 [] cert44637
  · simp
  · decide
def state44638 := stateFrom [28, 2, 0] 4362076420 268435520
def cert44638 : SearchTree := .node [(29, .node [(3, .node []), (11, .node []), (20, .node []), (21, .node [])]), (31, .hole 0), (33, .hole 1)]
theorem tree44638 : Closed state44638 := by
  apply closeTree state44638 [state44587, state44637] cert44638
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree44587
    · exact tree44637
  · decide
def state44709 := stateFrom [29, 2, 0] 4429185156 536870944
def cert44709 : SearchTree := .node [(30, .node [(3, .node []), (22, .node []), (23, .node [])]), (33, .node [(1, .node []), (6, .node []), (26, .node [])])]
theorem tree44709 : Closed state44709 := by
  apply closeTree state44709 [] cert44709
  · simp
  · decide
def state44744 := stateFrom [2, 0] 4294967300 0
def cert44744 : SearchTree := .node [(3, .hole 0), (4, .hole 1), (5, .hole 2), (6, .hole 3), (7, .hole 4), (8, .hole 5), (9, .hole 6), (10, .hole 7), (11, .hole 8), (12, .hole 9), (13, .hole 10), (14, .hole 11), (15, .hole 12), (16, .hole 13), (17, .hole 14), (19, .hole 15), (20, .hole 16), (21, .hole 17), (22, .hole 18), (23, .hole 19), (24, .hole 20), (25, .hole 21), (26, .hole 22), (27, .hole 23), (28, .hole 24), (29, .hole 25), (30, .node [(31, .node [(3, .node []), (24, .node []), (25, .node [])])]), (31, .node []), (33, .node [])]
theorem tree44744 : Closed state44744 := by
  apply closeTree state44744 [state24671, state28616, state29962, state31523, state32753, state33673, state34701, state35552, state36492, state37187, state38164, state39126, state39942, state40475, state41158, state42057, state42564, state43017, state43369, state43717, state43938, state44208, state44372, state44497, state44638, state44709] cert44744
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree24671
    · exact tree28616
    · exact tree29962
    · exact tree31523
    · exact tree32753
    · exact tree33673
    · exact tree34701
    · exact tree35552
    · exact tree36492
    · exact tree37187
    · exact tree38164
    · exact tree39126
    · exact tree39942
    · exact tree40475
    · exact tree41158
    · exact tree42057
    · exact tree42564
    · exact tree43017
    · exact tree43369
    · exact tree43717
    · exact tree43938
    · exact tree44208
    · exact tree44372
    · exact tree44497
    · exact tree44638
    · exact tree44709
  · decide
def state44806 := stateFrom [22, 2, 1, 17, 0] 4186112 13425971238
def cert44806 : SearchTree := .node []
theorem tree44806 : Closed state44806 := by
  apply closeTree state44806 [] cert44806
  · simp
  · decide
def state44812 := stateFrom [27, 2, 1, 17, 0] 101679872 13035897990
def cert44812 : SearchTree := .node []
theorem tree44812 : Closed state44812 := by
  apply closeTree state44812 [] cert44812
  · simp
  · decide
def state44813 := stateFrom [28, 2, 1, 17, 0] 202342784 13161728070
def cert44813 : SearchTree := .node []
theorem tree44813 : Closed state44813 := by
  apply closeTree state44813 [] cert44813
  · simp
  · decide
def state44816 := stateFrom [31, 2, 1, 17, 0] 1611628592 15033450510
def cert44816 : SearchTree := .node []
theorem tree44816 : Closed state44816 := by
  apply closeTree state44816 [] cert44816
  · simp
  · decide
def state44817 := stateFrom [2, 1, 17, 0] 1015808 12884901894
def cert44817 : SearchTree := .node [(5, .node []), (10, .node [(27, .node [])]), (11, .node []), (13, .node []), (14, .node []), (20, .node []), (21, .node []), (22, .hole 0), (27, .hole 1), (28, .hole 2), (31, .hole 3)]
theorem tree44817 : Closed state44817 := by
  apply closeTree state44817 [state44806, state44812, state44813, state44816] cert44817
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree44806
    · exact tree44812
    · exact tree44813
    · exact tree44816
  · decide
end E34C.Sorted34
