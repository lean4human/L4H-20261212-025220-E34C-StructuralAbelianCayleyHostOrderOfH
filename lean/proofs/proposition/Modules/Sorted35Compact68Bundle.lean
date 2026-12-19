import Sorted35Compact66Bundle

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state38592 := stateFrom [13, 1, 7, 0] 805306560 17192464386
def cert38592 : SearchTree := .node [(3, .node []), (5, .node []), (8, .node [(19, .node [(11, .node [(22, .node [])]), (17, .node [(23, .node [])])])]), (9, .hole 0), (15, .hole 1), (16, .hole 2), (17, .hole 3), (19, .hole 4), (20, .hole 5), (21, .hole 6), (22, .hole 7), (27, .hole 8), (30, .hole 9), (31, .hole 10), (32, .hole 11), (33, .hole 12), (34, .hole 13)]
theorem tree38592 : Closed state38592 := by
  apply closeTree state38592 [state38511, state38520, state38527, state38533, state38564, state38569, state38573, state38577, state38581, state38585, state38587, state38589, state38590, state38591] cert38592
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree38511
    · exact tree38520
    · exact tree38527
    · exact tree38533
    · exact tree38564
    · exact tree38569
    · exact tree38573
    · exact tree38577
    · exact tree38581
    · exact tree38585
    · exact tree38587
    · exact tree38589
    · exact tree38590
    · exact tree38591
  · decide
def state38634 := stateFrom [19, 8, 14, 1, 7, 0] 1896220896 17329385730
def cert38634 : SearchTree := .node []
theorem tree38634 : Closed state38634 := by
  apply closeTree state38634 [] cert38634
  · simp
  · decide
def state38663 := stateFrom [16, 20, 8, 14, 1, 7, 0] 814289088 28126012182
def cert38663 : SearchTree := .node [(9, .node [(10, .node [(3, .node [])])]), (10, .node []), (22, .node [])]
theorem tree38663 : Closed state38663 := by
  apply closeTree state38663 [] cert38663
  · simp
  · decide
def state38666 := stateFrom [20, 8, 14, 1, 7, 0] 814289088 17321484546
def cert38666 : SearchTree := .node [(12, .node [(5, .node [(18, .node [(11, .node [])])]), (18, .node [])]), (16, .hole 0)]
theorem tree38666 : Closed state38666 := by
  apply closeTree state38666 [state38663] cert38666
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree38663
  · decide
def state38675 := stateFrom [31, 8, 14, 1, 7, 0] 1887834336 19484666130
def cert38675 : SearchTree := .node []
theorem tree38675 : Closed state38675 := by
  apply closeTree state38675 [] cert38675
  · simp
  · decide
def state38679 := stateFrom [8, 14, 1, 7, 0] 805306560 17320403202
def cert38679 : SearchTree := .node [(11, .node [(3, .node [(31, .node [])]), (25, .node [(22, .node []), (31, .node [])]), (28, .node [(31, .node [])])]), (19, .hole 0), (20, .hole 1), (31, .hole 2)]
theorem tree38679 : Closed state38679 := by
  apply closeTree state38679 [state38634, state38666, state38675] cert38679
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree38634
    · exact tree38666
    · exact tree38675
  · decide
def state38734 := stateFrom [20, 17, 14, 1, 7, 0] 5100863688 17221215234
def cert38734 : SearchTree := .node [(3, .node [(22, .node [])]), (16, .node [(22, .node [])]), (19, .node [(22, .node [])]), (32, .node [(25, .node [])])]
theorem tree38734 : Closed state38734 := by
  apply closeTree state38734 [] cert38734
  · simp
  · decide
def state38760 := stateFrom [17, 14, 1, 7, 0] 5100863688 17220133890
def cert38760 : SearchTree := .node [(20, .hole 0), (33, .node [(3, .node []), (16, .node [(22, .node [])]), (19, .node [(22, .node [])]), (32, .node [])])]
theorem tree38760 : Closed state38760 := by
  apply closeTree state38760 [state38734] cert38760
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree38734
  · decide
def state38790 := stateFrom [24, 14, 1, 7, 0] 847254720 17203357698
def cert38790 : SearchTree := .node []
theorem tree38790 : Closed state38790 := by
  apply closeTree state38790 [] cert38790
  · simp
  · decide
def state38793 := stateFrom [25, 14, 1, 7, 0] 822085824 17220133890
def cert38793 : SearchTree := .node []
theorem tree38793 : Closed state38793 := by
  apply closeTree state38793 [] cert38793
  · simp
  · decide
def state38795 := stateFrom [26, 14, 1, 7, 0] 847254720 17253884418
def cert38795 : SearchTree := .node []
theorem tree38795 : Closed state38795 := by
  apply closeTree state38795 [] cert38795
  · simp
  · decide
def state38812 := stateFrom [30, 14, 1, 7, 0] 805896384 18268319778
def cert38812 : SearchTree := .node [(33, .node [(16, .node []), (32, .node [])])]
theorem tree38812 : Closed state38812 := by
  apply closeTree state38812 [] cert38812
  · simp
  · decide
def state38814 := stateFrom [31, 14, 1, 7, 0] 1879441632 19350448146
def cert38814 : SearchTree := .node []
theorem tree38814 : Closed state38814 := by
  apply closeTree state38814 [] cert38814
  · simp
  · decide
def state38816 := stateFrom [32, 14, 1, 7, 0] 2953183440 21514707978
def cert38816 : SearchTree := .node []
theorem tree38816 : Closed state38816 := by
  apply closeTree state38816 [] cert38816
  · simp
  · decide
def state38817 := stateFrom [33, 14, 1, 7, 0] 5100863688 25843229190
def cert38817 : SearchTree := .node []
theorem tree38817 : Closed state38817 := by
  apply closeTree state38817 [] cert38817
  · simp
  · decide
def state38818 := stateFrom [34, 14, 1, 7, 0] 9396322500 17320403202
def cert38818 : SearchTree := .node []
theorem tree38818 : Closed state38818 := by
  apply closeTree state38818 [] cert38818
  · simp
  · decide
def state38819 := stateFrom [14, 1, 7, 0] 805306560 17186185218
def cert38819 : SearchTree := .node [(8, .hole 0), (9, .node []), (11, .node []), (16, .node []), (17, .hole 1), (19, .node []), (20, .node [(30, .node [(16, .node [])])]), (21, .node []), (24, .hole 2), (25, .hole 3), (26, .hole 4), (30, .hole 5), (31, .hole 6), (32, .hole 7), (33, .hole 8), (34, .hole 9)]
theorem tree38819 : Closed state38819 := by
  apply closeTree state38819 [state38679, state38760, state38790, state38793, state38795, state38812, state38814, state38816, state38817, state38818] cert38819
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree38679
    · exact tree38760
    · exact tree38790
    · exact tree38793
    · exact tree38795
    · exact tree38812
    · exact tree38814
    · exact tree38816
    · exact tree38817
    · exact tree38818
  · decide
def state38844 := stateFrom [15, 1, 7, 0] 939524544 17183064066
def cert38844 : SearchTree := .node [(9, .node []), (23, .node [])]
theorem tree38844 : Closed state38844 := by
  apply closeTree state38844 [] cert38844
  · simp
  · decide
def state38871 := stateFrom [28, 23, 10, 16, 1, 7, 0] 876618432 22728922410
def cert38871 : SearchTree := .node [(15, .node []), (21, .node []), (34, .node [])]
theorem tree38871 : Closed state38871 := by
  apply closeTree state38871 [] cert38871
  · simp
  · decide
def state38873 := stateFrom [23, 10, 16, 1, 7, 0] 876618432 21518455818
def cert38873 : SearchTree := .node [(6, .node [(12, .node []), (15, .node []), (34, .node [])]), (26, .node []), (28, .hole 0)]
theorem tree38873 : Closed state38873 := by
  apply closeTree state38873 [state38871] cert38873
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree38871
  · decide
def state38877 := stateFrom [10, 16, 1, 7, 0] 872415936 21510063114
def cert38877 : SearchTree := .node [(23, .hole 0)]
theorem tree38877 : Closed state38877 := by
  apply closeTree state38877 [state38873] cert38877
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree38873
  · decide
def state38902 := stateFrom [16, 1, 7, 0] 872415936 17181540354
def cert38902 : SearchTree := .node [(10, .hole 0), (22, .node [(30, .node [])]), (23, .node []), (30, .node [])]
theorem tree38902 : Closed state38902 := by
  apply closeTree state38902 [state38877] cert38902
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree38877
  · decide
def state38948 := stateFrom [23, 17, 1, 7, 0] 843064512 17189244930
def cert38948 : SearchTree := .node [(30, .node [(3, .node []), (22, .node [(15, .node []), (19, .node [])])])]
theorem tree38948 : Closed state38948 := by
  apply closeTree state38948 [] cert38948
  · simp
  · decide
def state38956 := stateFrom [17, 1, 7, 0] 838862016 17180852226
def cert38956 : SearchTree := .node [(8, .node []), (9, .node []), (11, .node []), (23, .hole 0), (24, .node []), (27, .node []), (30, .node [])]
theorem tree38956 : Closed state38956 := by
  apply closeTree state38956 [state38948] cert38956
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree38948
  · decide
def state39004 := stateFrom [12, 18, 1, 7, 0] 822085824 18262396962
def cert39004 : SearchTree := .node [(25, .node [(22, .node [(9, .node []), (16, .node [])]), (28, .node [(17, .node [(21, .node [])]), (21, .node [])])])]
theorem tree39004 : Closed state39004 := by
  apply closeTree state39004 [] cert39004
  · simp
  · decide
def state39043 := stateFrom [18, 1, 7, 0] 822085824 17180262402
def cert39043 : SearchTree := .node [(8, .node []), (12, .hole 0), (15, .node []), (22, .node []), (23, .node []), (25, .node [(32, .node [])]), (27, .node []), (32, .node [])]
theorem tree39043 : Closed state39043 := by
  apply closeTree state39043 [state39004] cert39043
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree39004
  · decide
def state39086 := stateFrom [34, 5, 31, 24, 19, 1, 7, 0] 1887441120 32468094750
def cert39086 : SearchTree := .node []
theorem tree39086 : Closed state39086 := by
  apply closeTree state39086 [] cert39086
  · simp
  · decide
end E34C.Sorted35

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state39087 := stateFrom [5, 31, 24, 19, 1, 7, 0] 1887441120 28004272662
def cert39087 : SearchTree := .node [(10, .node [(11, .node []), (34, .node [(22, .node [])])]), (11, .node [(33, .node [])]), (33, .node [(34, .node [])]), (34, .hole 0)]
theorem tree39087 : Closed state39087 := by
  apply closeTree state39087 [state39086] cert39087
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree39086
  · decide
def state39115 := stateFrom [31, 24, 19, 1, 7, 0] 1887441120 19345115154
def cert39115 : SearchTree := .node [(5, .hole 0), (23, .node [(11, .node []), (16, .node [])]), (28, .node [(21, .node []), (22, .node []), (33, .node []), (34, .node [])])]
theorem tree39115 : Closed state39115 := by
  apply closeTree state39115 [state39087] cert39115
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree39087
  · decide
def state39118 := stateFrom [24, 19, 1, 7, 0] 1887441120 17197631490
def cert39118 : SearchTree := .node [(31, .hole 0)]
theorem tree39118 : Closed state39118 := by
  apply closeTree state39118 [state39115] cert39118
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree39115
  · decide
def state39131 := stateFrom [19, 1, 7, 0] 813699264 17180852226
def cert39131 : SearchTree := .node [(8, .node []), (10, .node []), (24, .hole 0), (25, .node []), (26, .node []), (31, .node [])]
theorem tree39131 : Closed state39131 := by
  apply closeTree state39131 [state39118] cert39131
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree39118
  · decide
def state39203 := stateFrom [33, 23, 20, 1, 7, 0] 5138031816 25846977030
def cert39203 : SearchTree := .node [(3, .node []), (22, .node [(19, .node [])])]
theorem tree39203 : Closed state39203 := by
  apply closeTree state39203 [] cert39203
  · simp
  · decide
def state39205 := stateFrom [23, 20, 1, 7, 0] 5104476360 17189933058
def cert39205 : SearchTree := .node [(26, .node [(3, .node []), (6, .node [(9, .node [])]), (22, .node []), (25, .node [])]), (30, .node [(3, .node [])]), (33, .hole 0)]
theorem tree39205 : Closed state39205 := by
  apply closeTree state39205 [state39203] cert39205
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree39203
  · decide
def state39242 := stateFrom [30, 20, 1, 7, 0] 843064512 18263674914
def cert39242 : SearchTree := .node [(33, .node [(3, .node [(16, .node [])])])]
theorem tree39242 : Closed state39242 := by
  apply closeTree state39242 [] cert39242
  · simp
  · decide
def state39245 := stateFrom [34, 20, 1, 7, 0] 9401557188 17315758338
def cert39245 : SearchTree := .node []
theorem tree39245 : Closed state39245 := by
  apply closeTree state39245 [] cert39245
  · simp
  · decide
def state39246 := stateFrom [20, 1, 7, 0] 809509056 17181540354
def cert39246 : SearchTree := .node [(8, .node []), (15, .node []), (23, .hole 0), (26, .node [(33, .node [(3, .node []), (22, .node [])])]), (27, .node []), (30, .hole 1), (33, .node []), (34, .hole 2)]
theorem tree39246 : Closed state39246 := by
  apply closeTree state39246 [state39205, state39242, state39245] cert39246
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree39205
    · exact tree39242
    · exact tree39245
  · decide
def state39267 := stateFrom [22, 1, 7, 0] 806387904 17186185218
def cert39267 : SearchTree := .node [(16, .node []), (30, .node [])]
theorem tree39267 : Closed state39267 := by
  apply closeTree state39267 [] cert39267
  · simp
  · decide
def state39313 := stateFrom [19, 20, 17, 23, 1, 7, 0] 5100863688 27964912662
def cert39313 : SearchTree := .node [(22, .node []), (25, .node [])]
theorem tree39313 : Closed state39313 := by
  apply closeTree state39313 [] cert39313
  · simp
  · decide
def state39321 := stateFrom [20, 17, 23, 1, 7, 0] 5100863688 17227494402
def cert39321 : SearchTree := .node [(3, .node [(22, .node [])]), (6, .node [(9, .node [(22, .node [])]), (22, .node [])]), (19, .hole 0), (32, .node [(25, .node [])])]
theorem tree39321 : Closed state39321 := by
  apply closeTree state39321 [state39313] cert39321
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree39313
  · decide
def state39326 := stateFrom [17, 23, 1, 7, 0] 805896384 17226413058
def cert39326 : SearchTree := .node [(20, .hole 0)]
theorem tree39326 : Closed state39326 := by
  apply closeTree state39326 [state39321] cert39326
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree39321
  · decide
def state39355 := stateFrom [33, 23, 1, 7, 0] 5134419144 25849508358
def cert39355 : SearchTree := .node []
theorem tree39355 : Closed state39355 := by
  apply closeTree state39355 [] cert39355
  · simp
  · decide
def state39357 := stateFrom [23, 1, 7, 0] 805896384 17192464386
def cert39357 : SearchTree := .node [(8, .node []), (9, .node []), (12, .node []), (17, .hole 0), (20, .node [(30, .node [])]), (30, .node [(33, .node [])]), (32, .node []), (33, .hole 1)]
theorem tree39357 : Closed state39357 := by
  apply closeTree state39357 [state39326, state39355] cert39357
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree39326
    · exact tree39355
  · decide
def state39397 := stateFrom [24, 1, 7, 0] 805699776 17205041154
def cert39397 : SearchTree := .node [(8, .node []), (10, .node []), (19, .node []), (30, .node []), (31, .node [])]
theorem tree39397 : Closed state39397 := by
  apply closeTree state39397 [] cert39397
  · simp
  · decide
def state39444 := stateFrom [32, 25, 1, 7, 0] 2953183440 21525171210
def cert39444 : SearchTree := .node []
theorem tree39444 : Closed state39444 := by
  apply closeTree state39444 [] cert39444
  · simp
  · decide
def state39447 := stateFrom [25, 1, 7, 0] 805699776 17230203906
def cert39447 : SearchTree := .node [(8, .node [(31, .node [(17, .node []), (23, .node [(11, .node [])])])]), (19, .node []), (22, .node []), (31, .node []), (32, .hole 0)]
theorem tree39447 : Closed state39447 := by
  apply closeTree state39447 [state39444] cert39447
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree39444
  · decide
def state39473 := stateFrom [26, 1, 7, 0] 805896384 17280534018
def cert39473 : SearchTree := .node [(8, .node []), (20, .node []), (32, .node []), (33, .node [])]
theorem tree39473 : Closed state39473 := by
  apply closeTree state39473 [] cert39473
  · simp
  · decide
def state39503 := stateFrom [27, 1, 7, 0] 806387904 17381196546
def cert39503 : SearchTree := .node [(8, .node []), (21, .node []), (30, .node []), (33, .node []), (34, .node [])]
theorem tree39503 : Closed state39503 := by
  apply closeTree state39503 [] cert39503
  · simp
  · decide
def state39542 := stateFrom [31, 1, 7, 0] 822085824 20401094706
def cert39542 : SearchTree := .node [(3, .node []), (8, .node []), (12, .node []), (25, .node [])]
theorem tree39542 : Closed state39542 := by
  apply closeTree state39542 [] cert39542
  · simp
  · decide
def state39591 := stateFrom [34, 32, 1, 7, 0] 9428796612 23756538138
def cert39591 : SearchTree := .node []
theorem tree39591 : Closed state39591 := by
  apply closeTree state39591 [] cert39591
  · simp
  · decide
def state39592 := stateFrom [32, 1, 7, 0] 838862016 23622320154
def cert39592 : SearchTree := .node [(3, .node []), (11, .node []), (15, .node []), (20, .node []), (22, .node []), (23, .node []), (26, .node []), (30, .node []), (34, .hole 0)]
theorem tree39592 : Closed state39592 := by
  apply closeTree state39592 [state39591] cert39592
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree39591
  · decide
def state39630 := stateFrom [33, 1, 7, 0] 872415936 30064771086
def cert39630 : SearchTree := .node [(5, .node []), (10, .node []), (17, .node []), (21, .node []), (23, .node []), (24, .node []), (27, .node [])]
theorem tree39630 : Closed state39630 := by
  apply closeTree state39630 [] cert39630
  · simp
  · decide
end E34C.Sorted35
