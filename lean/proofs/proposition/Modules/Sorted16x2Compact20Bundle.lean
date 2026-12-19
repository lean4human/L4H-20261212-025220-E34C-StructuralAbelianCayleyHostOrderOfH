import Sorted16x2Compact18Bundle

namespace E34C.Sorted16x2
set_option maxRecDepth 10000
def state12445 := stateFrom [10, 5, 4, 0] 335544402 675284128
def cert12445 : SearchTree := .node [(2, .node []), (3, .node []), (9, .node [(11, .node [])]), (11, .node []), (14, .node []), (21, .node []), (31, .node [])]
theorem tree12445 : Closed state12445 := by
  apply closeTree state12445 [] cert12445
  · simp
  · decide
def state12486 := stateFrom [12, 5, 4, 0] 285212946 571478560
def cert12486 : SearchTree := .node [(13, .node [(29, .node [(24, .node [])])]), (16, .node [(20, .node []), (29, .node [])]), (20, .node []), (29, .node [])]
theorem tree12486 : Closed state12486 := by
  apply closeTree state12486 [] cert12486
  · simp
  · decide
def state12495 := stateFrom [13, 5, 4, 0] 301990418 555753760
def cert12495 : SearchTree := .node [(12, .node []), (17, .node []), (20, .node [])]
theorem tree12495 : Closed state12495 := by
  apply closeTree state12495 [] cert12495
  · simp
  · decide
def state12538 := stateFrom [31, 14, 5, 4, 0] 339870802 2827241640
def cert12538 : SearchTree := .node []
theorem tree12538 : Closed state12538 := by
  apply closeTree state12538 [] cert12538
  · simp
  · decide
def state12539 := stateFrom [14, 5, 4, 0] 272630802 545540128
def cert12539 : SearchTree := .node [(9, .node []), (15, .node []), (18, .node []), (20, .node []), (21, .node []), (24, .node []), (27, .node []), (30, .node []), (31, .hole 0)]
theorem tree12539 : Closed state12539 := by
  apply closeTree state12539 [state12538] cert12539
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree12538
  · decide
def state12544 := stateFrom [16, 5, 4, 0] 269488146 539041824
def cert12544 : SearchTree := .node [(17, .node [])]
theorem tree12544 : Closed state12544 := by
  apply closeTree state12544 [] cert12544
  · simp
  · decide
def state12559 := stateFrom [17, 5, 4, 0] 270540818 538054688
def cert12559 : SearchTree := .node [(9, .node []), (10, .node []), (16, .node []), (24, .node [])]
theorem tree12559 : Closed state12559 := by
  apply closeTree state12559 [] cert12559
  · simp
  · decide
def state12592 := stateFrom [24, 20, 5, 4, 0] 270606354 554832160
def cert12592 : SearchTree := .node []
theorem tree12592 : Closed state12592 := by
  apply closeTree state12592 [] cert12592
  · simp
  · decide
def state12593 := stateFrom [20, 5, 4, 0] 268501010 538054688
def cert12593 : SearchTree := .node [(2, .node [(6, .node [(14, .node [(17, .node [])])])]), (6, .node []), (9, .node []), (14, .node []), (21, .node []), (24, .hole 0)]
theorem tree12593 : Closed state12593 := by
  apply closeTree state12593 [state12592] cert12593
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree12592
  · decide
def state12673 := stateFrom [12, 21, 5, 4, 0] 302121490 556871968
def cert12673 : SearchTree := .node []
theorem tree12673 : Closed state12673 := by
  apply closeTree state12673 [] cert12673
  · simp
  · decide
def state12688 := stateFrom [13, 21, 5, 4, 0] 285344018 572596768
def cert12688 : SearchTree := .node [(25, .node [])]
theorem tree12688 : Closed state12688 := by
  apply closeTree state12688 [] cert12688
  · simp
  · decide
def state12695 := stateFrom [14, 21, 5, 4, 0] 411175058 543515680
def cert12695 : SearchTree := .node []
theorem tree12695 : Closed state12695 := by
  apply closeTree state12695 [] cert12695
  · simp
  · decide
def state12696 := stateFrom [20, 21, 5, 4, 0] 268566546 540094496
def cert12696 : SearchTree := .node []
theorem tree12696 : Closed state12696 := by
  apply closeTree state12696 [] cert12696
  · simp
  · decide
def state12710 := stateFrom [25, 21, 5, 4, 0] 269619218 572596768
def cert12710 : SearchTree := .node [(29, .node [])]
theorem tree12710 : Closed state12710 := by
  apply closeTree state12710 [] cert12710
  · simp
  · decide
def state12711 := stateFrom [29, 21, 5, 4, 0] 285344018 572596768
def cert12711 : SearchTree := .node []
theorem tree12711 : Closed state12711 := by
  apply closeTree state12711 [] cert12711
  · simp
  · decide
def state12712 := stateFrom [21, 5, 4, 0] 268566546 539041824
def cert12712 : SearchTree := .node [(2, .node [(6, .node [])]), (6, .node []), (9, .node [(13, .node []), (29, .node [])]), (10, .node [(14, .node [])]), (12, .hole 0), (13, .hole 1), (14, .hole 2), (20, .hole 3), (25, .hole 4), (29, .hole 5)]
theorem tree12712 : Closed state12712 := by
  apply closeTree state12712 [state12673, state12688, state12695, state12696, state12710, state12711] cert12712
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree12673
    · exact tree12688
    · exact tree12695
    · exact tree12696
    · exact tree12710
    · exact tree12711
  · decide
def state12733 := stateFrom [24, 5, 4, 0] 269488146 555753760
def cert12733 : SearchTree := .node [(9, .node [(25, .node [])]), (17, .node []), (25, .node [])]
theorem tree12733 : Closed state12733 := by
  apply closeTree state12733 [] cert12733
  · simp
  · decide
def state12756 := stateFrom [25, 5, 4, 0] 270540818 571478560
def cert12756 : SearchTree := .node [(9, .node [(24, .node [])]), (24, .node []), (29, .node [])]
theorem tree12756 : Closed state12756 := by
  apply closeTree state12756 [] cert12756
  · simp
  · decide
def state12784 := stateFrom [29, 5, 4, 0] 301990418 553648416
def cert12784 : SearchTree := .node [(12, .node [(16, .node [])]), (16, .node [(20, .node [])]), (17, .node []), (20, .node [])]
theorem tree12784 : Closed state12784 := by
  apply closeTree state12784 [] cert12784
  · simp
  · decide
def state12785 := stateFrom [5, 4, 0] 268435474 536870944
def cert12785 : SearchTree := .node [(6, .node [(7, .node []), (10, .node []), (20, .node []), (21, .node []), (22, .node []), (23, .node [])]), (8, .hole 0), (10, .hole 1), (12, .hole 2), (13, .hole 3), (14, .hole 4), (16, .hole 5), (17, .hole 6), (20, .hole 7), (21, .hole 8), (24, .hole 9), (25, .hole 10), (29, .hole 11)]
theorem tree12785 : Closed state12785 := by
  apply closeTree state12785 [state12373, state12445, state12486, state12495, state12539, state12544, state12559, state12593, state12712, state12733, state12756, state12784] cert12785
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree12373
    · exact tree12445
    · exact tree12486
    · exact tree12495
    · exact tree12539
    · exact tree12544
    · exact tree12559
    · exact tree12593
    · exact tree12712
    · exact tree12733
    · exact tree12756
    · exact tree12784
  · decide
def state12801 := stateFrom [18, 17, 9, 5, 7, 6, 4, 0] 3489792028 805109730
def cert12801 : SearchTree := .node [(19, .node [(16, .node [])])]
theorem tree12801 : Closed state12801 := by
  apply closeTree state12801 [] cert12801
  · simp
  · decide
def state12802 := stateFrom [19, 17, 9, 5, 7, 6, 4, 0] 3489792028 805109730
def cert12802 : SearchTree := .node []
theorem tree12802 : Closed state12802 := by
  apply closeTree state12802 [] cert12802
  · simp
  · decide
def state12803 := stateFrom [17, 9, 5, 7, 6, 4, 0] 3489792028 804274146
def cert12803 : SearchTree := .node [(14, .node [(15, .node [(16, .node [])]), (19, .node [(16, .node [])])]), (15, .node [(18, .node [(16, .node [])])]), (18, .hole 0), (19, .hole 1)]
theorem tree12803 : Closed state12803 := by
  apply closeTree state12803 [state12801, state12802] cert12803
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree12801
    · exact tree12802
  · decide
def state12831 := stateFrom [30, 9, 5, 7, 6, 4, 0] 3489660956 796920802
def cert12831 : SearchTree := .node [(14, .node []), (15, .node []), (26, .node []), (29, .node [])]
theorem tree12831 : Closed state12831 := by
  apply closeTree state12831 [] cert12831
  · simp
  · decide
def state12845 := stateFrom [31, 9, 5, 7, 6, 4, 0] 3489660956 792725474
def cert12845 : SearchTree := .node [(14, .node []), (15, .node []), (27, .node []), (29, .node [])]
theorem tree12845 : Closed state12845 := by
  apply closeTree state12845 [] cert12845
  · simp
  · decide
def state12846 := stateFrom [9, 5, 7, 6, 4, 0] 3489660956 771752674
def cert12846 : SearchTree := .node [(17, .hole 0), (28, .node [(24, .node []), (26, .node [(27, .node [(25, .node [(29, .node [])]), (29, .node [])])]), (27, .node [])]), (30, .hole 1), (31, .hole 2)]
theorem tree12846 : Closed state12846 := by
  apply closeTree state12846 [state12803, state12831, state12845] cert12846
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree12803
    · exact tree12831
    · exact tree12845
  · decide
def state12862 := stateFrom [5, 7, 6, 4, 0] 3489660956 738197730
def cert12862 : SearchTree := .node [(9, .hole 0)]
theorem tree12862 : Closed state12862 := by
  apply closeTree state12862 [state12846] cert12862
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree12846
  · decide
end E34C.Sorted16x2

namespace E34C.Sorted16x2
set_option maxRecDepth 10000
def state12919 := stateFrom [7, 6, 4, 0] 3489660956 201326786
def cert12919 : SearchTree := .node [(5, .hole 0), (9, .node []), (10, .node []), (11, .node []), (22, .node []), (23, .node [])]
theorem tree12919 : Closed state12919 := by
  apply closeTree state12919 [state12862] cert12919
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree12862
  · decide
def state12941 := stateFrom [29, 11, 7, 9, 6, 4, 0] 1879048246 2396282568
def cert12941 : SearchTree := .node [(24, .node [(31, .node [])]), (25, .node [(31, .node [])]), (27, .node []), (31, .node [])]
theorem tree12941 : Closed state12941 := by
  apply closeTree state12941 [] cert12941
  · simp
  · decide
def state12949 := stateFrom [11, 7, 9, 6, 4, 0] 1879048246 2390756040
def cert12949 : SearchTree := .node [(28, .node [(24, .node []), (25, .node []), (26, .node [])]), (29, .hole 0), (30, .node [(26, .node []), (27, .node []), (31, .node [])])]
theorem tree12949 : Closed state12949 := by
  apply closeTree state12949 [state12941] cert12949
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree12941
  · decide
def state12961 := stateFrom [7, 9, 6, 4, 0] 1879048246 2382365384
def cert12961 : SearchTree := .node [(11, .hole 0)]
theorem tree12961 : Closed state12961 := by
  apply closeTree state12961 [state12949] cert12961
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree12949
  · decide
def state12991 := stateFrom [9, 6, 4, 0] 1879048244 2248147528
def cert12991 : SearchTree := .node [(7, .hole 0), (11, .node []), (13, .node [])]
theorem tree12991 : Closed state12991 := by
  apply closeTree state12991 [state12961] cert12991
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree12961
  · decide
def state13038 := stateFrom [10, 11, 6, 4, 0] 1476395158 616565856
def cert13038 : SearchTree := .node [(13, .node [(30, .node [(29, .node [])])])]
theorem tree13038 : Closed state13038 := by
  apply closeTree state13038 [] cert13038
  · simp
  · decide
def state13049 := stateFrom [15, 11, 6, 4, 0] 1509950100 612927584
def cert13049 : SearchTree := .node []
theorem tree13049 : Closed state13049 := by
  apply closeTree state13049 [] cert13049
  · simp
  · decide
def state13059 := stateFrom [11, 6, 4, 0] 1476395156 612370528
def cert13059 : SearchTree := .node [(9, .node [(10, .node [(30, .node [(29, .node [])])]), (13, .node [(30, .node [(29, .node [])])])]), (10, .hole 0), (13, .node []), (15, .hole 1)]
theorem tree13059 : Closed state13059 := by
  apply closeTree state13059 [state13038, state13049] cert13059
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree13038
    · exact tree13049
  · decide
def state13082 := stateFrom [5, 14, 10, 12, 6, 4, 0] 1895825716 2396282570
def cert13082 : SearchTree := .node [(13, .node [])]
theorem tree13082 : Closed state13082 := by
  apply closeTree state13082 [] cert13082
  · simp
  · decide
def state13098 := stateFrom [17, 14, 10, 12, 6, 4, 0] 1359085844 2901703912
def cert13098 : SearchTree := .node [(13, .node [(19, .node [])]), (15, .node []), (19, .node [(25, .node [])]), (25, .node [])]
theorem tree13098 : Closed state13098 := by
  apply closeTree state13098 [] cert13098
  · simp
  · decide
def state13101 := stateFrom [21, 14, 10, 12, 6, 4, 0] 1361060116 249487040
def cert13101 : SearchTree := .node [(29, .node [])]
theorem tree13101 : Closed state13101 := by
  apply closeTree state13101 [] cert13101
  · simp
  · decide
def state13114 := stateFrom [24, 14, 10, 12, 6, 4, 0] 1358954772 72635456
def cert13114 : SearchTree := .node [(26, .node [])]
theorem tree13114 : Closed state13114 := by
  apply closeTree state13114 [] cert13114
  · simp
  · decide
def state13119 := stateFrom [14, 10, 12, 6, 4, 0] 1358954772 72635456
def cert13119 : SearchTree := .node [(1, .node [(3, .node [(9, .node []), (29, .node [])]), (9, .node []), (29, .node []), (31, .node [])]), (5, .hole 0), (17, .hole 1), (21, .hole 2), (24, .hole 3)]
theorem tree13119 : Closed state13119 := by
  apply closeTree state13119 [state13082, state13098, state13101, state13114] cert13119
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree13082
    · exact tree13098
    · exact tree13101
    · exact tree13114
  · decide
def state13121 := stateFrom [10, 12, 6, 4, 0] 1358954772 72356928
def cert13121 : SearchTree := .node [(14, .hole 0)]
theorem tree13121 : Closed state13121 := by
  apply closeTree state13121 [state13119] cert13121
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree13119
  · decide
def state13138 := stateFrom [12, 6, 4, 0] 1358954772 68161600
def cert13138 : SearchTree := .node [(10, .hole 0), (14, .node []), (16, .node [(20, .node [])]), (20, .node [])]
theorem tree13138 : Closed state13138 := by
  apply closeTree state13138 [state13121] cert13138
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree13121
  · decide
def state13186 := stateFrom [14, 6, 4, 0] 1346372628 84164928
def cert13186 : SearchTree := .node [(16, .node []), (18, .node [])]
theorem tree13186 : Closed state13186 := by
  apply closeTree state13186 [] cert13186
  · simp
  · decide
def state13213 := stateFrom [15, 6, 4, 0] 1350567956 101220928
def cert13213 : SearchTree := .node [(13, .node []), (17, .node []), (19, .node []), (24, .node []), (29, .node [])]
theorem tree13213 : Closed state13213 := by
  apply closeTree state13213 [] cert13213
  · simp
  · decide
def state13236 := stateFrom [16, 6, 4, 0] 1343229972 71369792
def cert13236 : SearchTree := .node [(14, .node [(18, .node [])]), (18, .node [])]
theorem tree13236 : Closed state13236 := by
  apply closeTree state13236 [] cert13236
  · simp
  · decide
def state13250 := stateFrom [20, 6, 4, 0] 1342242836 68440128
def cert13250 : SearchTree := .node [(5, .node []), (7, .node []), (22, .node [])]
theorem tree13250 : Closed state13250 := by
  apply closeTree state13250 [] cert13250
  · simp
  · decide
def state13314 := stateFrom [14, 24, 20, 22, 6, 4, 0] 1342455828 89199936
def cert13314 : SearchTree := .node [(12, .node []), (15, .node []), (31, .node [])]
theorem tree13314 : Closed state13314 := by
  apply closeTree state13314 [] cert13314
  · simp
  · decide
def state13327 := stateFrom [17, 24, 20, 22, 6, 4, 0] 1342586900 804339680
def cert13327 : SearchTree := .node [(3, .node [(19, .node [(1, .node [])])]), (13, .node []), (19, .node [])]
theorem tree13327 : Closed state13327 := by
  apply closeTree state13327 [] cert13327
  · simp
  · decide
def state13353 := stateFrom [30, 24, 20, 22, 6, 4, 0] 1342455828 89199936
def cert13353 : SearchTree := .node [(12, .node []), (15, .node []), (31, .node [])]
theorem tree13353 : Closed state13353 := by
  apply closeTree state13353 [] cert13353
  · simp
  · decide
def state13355 := stateFrom [24, 20, 22, 6, 4, 0] 1342455828 89199936
def cert13355 : SearchTree := .node [(1, .node [(3, .node [(19, .node [(17, .node [])])]), (19, .node []), (29, .node [])]), (14, .hole 0), (17, .hole 1), (30, .hole 2)]
theorem tree13355 : Closed state13355 := by
  apply closeTree state13355 [state13314, state13327, state13353] cert13355
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree13314
    · exact tree13327
    · exact tree13353
  · decide
def state13356 := stateFrom [20, 22, 6, 4, 0] 1342455828 72422464
def cert13356 : SearchTree := .node [(24, .hole 0)]
theorem tree13356 : Closed state13356 := by
  apply closeTree state13356 [state13355] cert13356
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree13355
  · decide
def state13359 := stateFrom [22, 6, 4, 0] 1342455828 71369792
def cert13359 : SearchTree := .node [(7, .node []), (10, .node []), (15, .node []), (20, .hole 0), (24, .node []), (26, .node [])]
theorem tree13359 : Closed state13359 := by
  apply closeTree state13359 [state13356] cert13359
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree13356
  · decide
def state13381 := stateFrom [24, 6, 4, 0] 1343229972 84164928
def cert13381 : SearchTree := .node [(22, .node [(26, .node [])]), (26, .node [])]
theorem tree13381 : Closed state13381 := by
  apply closeTree state13381 [] cert13381
  · simp
  · decide
def state13401 := stateFrom [26, 6, 4, 0] 1346372628 68161600
def cert13401 : SearchTree := .node [(1, .node []), (16, .node []), (24, .node [])]
theorem tree13401 : Closed state13401 := by
  apply closeTree state13401 [] cert13401
  · simp
  · decide
def state13402 := stateFrom [6, 4, 0] 1342177300 67108928
def cert13402 : SearchTree := .node [(7, .hole 0), (9, .hole 1), (11, .hole 2), (12, .hole 3), (13, .node [(10, .node []), (11, .node []), (15, .node []), (17, .node []), (20, .node []), (31, .node [])]), (14, .hole 4), (15, .hole 5), (16, .hole 6), (20, .hole 7), (22, .hole 8), (24, .hole 9), (26, .hole 10)]
theorem tree13402 : Closed state13402 := by
  apply closeTree state13402 [state12919, state12991, state13059, state13138, state13186, state13213, state13236, state13250, state13359, state13381, state13401] cert13402
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree12919
    · exact tree12991
    · exact tree13059
    · exact tree13138
    · exact tree13186
    · exact tree13213
    · exact tree13236
    · exact tree13250
    · exact tree13359
    · exact tree13381
    · exact tree13401
  · decide
end E34C.Sorted16x2
