import Sorted8x2x2Compact2Bundle

namespace E34C.Sorted8x2x2
set_option maxRecDepth 10000
def state2784 := stateFrom [12, 5, 4, 0] 285212946 571478560
def cert2784 : SearchTree := .node [(6, .node []), (13, .node [(29, .node [(24, .node [])])]), (16, .node [(20, .node []), (29, .node [])]), (20, .node []), (29, .hole 0)]
theorem tree2784 : Closed state2784 := by
  apply closeTree state2784 [state2783] cert2784
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2783
  · decide
def state2852 := stateFrom [15, 14, 5, 4, 0] 335545362 683722784
def cert2852 : SearchTree := .node [(31, .node [(16, .node [(12, .node [])]), (17, .node [(13, .node [])]), (26, .node [(22, .node [])])])]
theorem tree2852 : Closed state2852 := by
  apply closeTree state2852 [] cert2852
  · simp
  · decide
def state2871 := stateFrom [14, 5, 4, 0] 335545362 675301408
def cert2871 : SearchTree := .node [(6, .node []), (9, .node []), (15, .hole 0), (18, .node []), (20, .node []), (22, .node []), (23, .node []), (31, .node [])]
theorem tree2871 : Closed state2871 := by
  apply closeTree state2871 [state2852] cert2871
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree2852
  · decide
def state2886 := stateFrom [17, 5, 4, 0] 270540818 538054688
def cert2886 : SearchTree := .node [(9, .node []), (16, .node []), (24, .node [])]
theorem tree2886 : Closed state2886 := by
  apply closeTree state2886 [] cert2886
  · simp
  · decide
def state2921 := stateFrom [21, 20, 5, 4, 0] 268501010 540160032
def cert2921 : SearchTree := .node []
theorem tree2921 : Closed state2921 := by
  apply closeTree state2921 [] cert2921
  · simp
  · decide
def state2922 := stateFrom [24, 20, 5, 4, 0] 270606354 554832160
def cert2922 : SearchTree := .node []
theorem tree2922 : Closed state2922 := by
  apply closeTree state2922 [] cert2922
  · simp
  · decide
def state2923 := stateFrom [20, 5, 4, 0] 268501010 538054688
def cert2923 : SearchTree := .node [(6, .node [(21, .node [(3, .node [(31, .node [])]), (18, .node [(14, .node [])]), (19, .node [])])]), (9, .node []), (21, .hole 0), (24, .hole 1)]
theorem tree2923 : Closed state2923 := by
  apply closeTree state2923 [state2921, state2922] cert2923
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree2921
    · exact tree2922
  · decide
def state2999 := stateFrom [9, 21, 5, 4, 0] 269619218 572596768
def cert2999 : SearchTree := .node [(13, .node []), (29, .node [])]
theorem tree2999 : Closed state2999 := by
  apply closeTree state2999 [] cert2999
  · simp
  · decide
def state3002 := stateFrom [12, 21, 5, 4, 0] 302121490 556871968
def cert3002 : SearchTree := .node []
theorem tree3002 : Closed state3002 := by
  apply closeTree state3002 [] cert3002
  · simp
  · decide
def state3021 := stateFrom [13, 21, 5, 4, 0] 285344018 572596768
def cert3021 : SearchTree := .node [(25, .node [])]
theorem tree3021 : Closed state3021 := by
  apply closeTree state3021 [] cert3021
  · simp
  · decide
def state3028 := stateFrom [14, 21, 5, 4, 0] 402786322 610362400
def cert3028 : SearchTree := .node []
theorem tree3028 : Closed state3028 := by
  apply closeTree state3028 [] cert3028
  · simp
  · decide
def state3029 := stateFrom [20, 21, 5, 4, 0] 268566546 540094496
def cert3029 : SearchTree := .node []
theorem tree3029 : Closed state3029 := by
  apply closeTree state3029 [] cert3029
  · simp
  · decide
def state3047 := stateFrom [25, 21, 5, 4, 0] 269619218 572596768
def cert3047 : SearchTree := .node [(29, .node [])]
theorem tree3047 : Closed state3047 := by
  apply closeTree state3047 [] cert3047
  · simp
  · decide
def state3048 := stateFrom [29, 21, 5, 4, 0] 285344018 572596768
def cert3048 : SearchTree := .node []
theorem tree3048 : Closed state3048 := by
  apply closeTree state3048 [] cert3048
  · simp
  · decide
def state3049 := stateFrom [21, 5, 4, 0] 268566546 539041824
def cert3049 : SearchTree := .node [(6, .node [(20, .node [(3, .node [(31, .node [])]), (18, .node [(14, .node [])]), (19, .node [(15, .node [])])])]), (9, .hole 0), (12, .hole 1), (13, .hole 2), (14, .hole 3), (20, .hole 4), (25, .hole 5), (29, .hole 6)]
theorem tree3049 : Closed state3049 := by
  apply closeTree state3049 [state2999, state3002, state3021, state3028, state3029, state3047, state3048] cert3049
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2999
    · exact tree3002
    · exact tree3021
    · exact tree3028
    · exact tree3029
    · exact tree3047
    · exact tree3048
  · decide
def state3075 := stateFrom [24, 5, 4, 0] 269488146 555753760
def cert3075 : SearchTree := .node [(6, .node []), (9, .node [(25, .node [])]), (17, .node []), (25, .node [])]
theorem tree3075 : Closed state3075 := by
  apply closeTree state3075 [] cert3075
  · simp
  · decide
def state3098 := stateFrom [25, 5, 4, 0] 270540818 571478560
def cert3098 : SearchTree := .node [(9, .node [(24, .node [])]), (24, .node []), (29, .node [])]
theorem tree3098 : Closed state3098 := by
  apply closeTree state3098 [] cert3098
  · simp
  · decide
def state3156 := stateFrom [29, 5, 4, 0] 301990418 553648416
def cert3156 : SearchTree := .node [(2, .node []), (6, .node []), (12, .node [(16, .node [])]), (16, .node [(20, .node [])]), (17, .node []), (20, .node [])]
theorem tree3156 : Closed state3156 := by
  apply closeTree state3156 [] cert3156
  · simp
  · decide
def state3157 := stateFrom [5, 4, 0] 268435474 536870944
def cert3157 : SearchTree := .node [(6, .hole 0), (8, .hole 1), (10, .hole 2), (12, .hole 3), (13, .node [(10, .node []), (12, .node []), (17, .node []), (20, .node [])]), (14, .hole 4), (16, .node [(17, .node [])]), (17, .hole 5), (20, .hole 6), (21, .hole 7), (24, .hole 8), (25, .hole 9), (29, .hole 10)]
theorem tree3157 : Closed state3157 := by
  apply closeTree state3157 [state2509, state2603, state2712, state2784, state2871, state2886, state2923, state3049, state3075, state3098, state3156] cert3157
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree2509
    · exact tree2603
    · exact tree2712
    · exact tree2784
    · exact tree2871
    · exact tree2886
    · exact tree2923
    · exact tree3049
    · exact tree3075
    · exact tree3098
    · exact tree3156
  · decide
def state3188 := stateFrom [10, 9, 8, 4, 0] 805306428 1191184194
def cert3188 : SearchTree := .node [(13, .node [(2, .node [(30, .node [])]), (28, .node [(30, .node [])]), (29, .node [(30, .node [])]), (31, .node [])])]
theorem tree3188 : Closed state3188 := by
  apply closeTree state3188 [] cert3188
  · simp
  · decide
def state3222 := stateFrom [9, 8, 4, 0] 805306416 50332418
def cert3222 : SearchTree := .node [(10, .hole 0), (12, .node [(14, .node [])]), (13, .node [(14, .node []), (25, .node [])]), (14, .node []), (24, .node []), (25, .node [])]
theorem tree3222 : Closed state3222 := by
  apply closeTree state3222 [state3188] cert3222
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3188
  · decide
def state3260 := stateFrom [16, 8, 4, 0] 269488144 16843008
def cert3260 : SearchTree := .node [(1, .node []), (13, .node [])]
theorem tree3260 : Closed state3260 := by
  apply closeTree state3260 [] cert3260
  · simp
  · decide
def state3285 := stateFrom [20, 8, 4, 0] 268501008 17830144
def cert3285 : SearchTree := .node [(1, .node [(24, .node [])]), (9, .node [(24, .node [])]), (24, .node [])]
theorem tree3285 : Closed state3285 := by
  apply closeTree state3285 [] cert3285
  · simp
  · decide
def state3291 := stateFrom [24, 8, 4, 0] 269488144 16843008
def cert3291 : SearchTree := .node [(1, .node []), (9, .node [])]
theorem tree3291 : Closed state3291 := by
  apply closeTree state3291 [] cert3291
  · simp
  · decide
def state3292 := stateFrom [8, 4, 0] 268435472 16777472
def cert3292 : SearchTree := .node [(9, .hole 0), (13, .node [(1, .node [(17, .node [])]), (10, .node []), (12, .node []), (14, .node []), (17, .node [])]), (16, .hole 1), (20, .hole 2), (24, .hole 3)]
theorem tree3292 : Closed state3292 := by
  apply closeTree state3292 [state3222, state3260, state3285, state3291] cert3292
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree3222
    · exact tree3260
    · exact tree3285
    · exact tree3291
  · decide
end E34C.Sorted8x2x2

namespace E34C.Sorted8x2x2
set_option maxRecDepth 10000
def state3316 := stateFrom [29, 11, 7, 10, 9, 4, 0] 1879048310 2396053128
def cert3316 : SearchTree := .node [(24, .node [(31, .node [])]), (25, .node []), (27, .node []), (31, .node [])]
theorem tree3316 : Closed state3316 := by
  apply closeTree state3316 [] cert3316
  · simp
  · decide
def state3326 := stateFrom [30, 11, 7, 10, 9, 4, 0] 1879048310 2393947784
def cert3326 : SearchTree := .node [(24, .node [(31, .node [])]), (26, .node []), (27, .node []), (31, .node [])]
theorem tree3326 : Closed state3326 := by
  apply closeTree state3326 [] cert3326
  · simp
  · decide
def state3327 := stateFrom [11, 7, 10, 9, 4, 0] 1879048310 2382368392
def cert3327 : SearchTree := .node [(28, .node [(24, .node []), (25, .node []), (26, .node [])]), (29, .hole 0), (30, .hole 1)]
theorem tree3327 : Closed state3327 := by
  apply closeTree state3327 [state3316, state3326] cert3327
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree3316
    · exact tree3326
  · decide
def state3341 := stateFrom [7, 10, 9, 4, 0] 1879048304 2248148616
def cert3341 : SearchTree := .node [(11, .hole 0)]
theorem tree3341 : Closed state3341 := by
  apply closeTree state3341 [state3327] cert3341
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3327
  · decide
def state3375 := stateFrom [15, 11, 10, 9, 4, 0] 1879048310 2390789768
def cert3375 : SearchTree := .node [(28, .node [(24, .node [])]), (29, .node [(3, .node []), (31, .node [])]), (30, .node [(3, .node []), (31, .node [])])]
theorem tree3375 : Closed state3375 := by
  apply closeTree state3375 [] cert3375
  · simp
  · decide
def state3385 := stateFrom [11, 10, 9, 4, 0] 1879048310 2382368392
def cert3385 : SearchTree := .node [(15, .hole 0)]
theorem tree3385 : Closed state3385 := by
  apply closeTree state3385 [state3375] cert3385
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3375
  · decide
def state3451 := stateFrom [24, 10, 9, 4, 0] 1879441520 118494984
def cert3451 : SearchTree := .node []
theorem tree3451 : Closed state3451 := by
  apply closeTree state3451 [] cert3451
  · simp
  · decide
def state3456 := stateFrom [10, 9, 4, 0] 1879048304 100664840
def cert3456 : SearchTree := .node [(7, .hole 0), (11, .hole 1), (12, .node [(13, .node []), (14, .node [])]), (13, .node [(15, .node [])]), (14, .node [(15, .node [])]), (15, .node []), (24, .hole 2)]
theorem tree3456 : Closed state3456 := by
  apply closeTree state3456 [state3341, state3385, state3451] cert3456
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree3341
    · exact tree3385
    · exact tree3451
  · decide
def state3534 := stateFrom [16, 9, 4, 0] 806359088 33620480
def cert3534 : SearchTree := .node [(13, .node [(17, .node []), (21, .node [])]), (17, .node [(21, .node [])]), (21, .node [])]
theorem tree3534 : Closed state3534 := by
  apply closeTree state3534 [] cert3534
  · simp
  · decide
def state3579 := stateFrom [20, 9, 4, 0] 805371952 36712960
def cert3579 : SearchTree := .node [(17, .node [(25, .node [])]), (24, .node [(25, .node [])]), (25, .node [])]
theorem tree3579 : Closed state3579 := by
  apply closeTree state3579 [] cert3579
  · simp
  · decide
def state3601 := stateFrom [21, 9, 4, 0] 805437488 36712960
def cert3601 : SearchTree := .node [(13, .node []), (24, .node [(25, .node [])]), (25, .node [])]
theorem tree3601 : Closed state3601 := by
  apply closeTree state3601 [] cert3601
  · simp
  · decide
def state3625 := stateFrom [24, 9, 4, 0] 806359088 50463488
def cert3625 : SearchTree := .node [(10, .node []), (21, .node [(25, .node [])]), (25, .node [])]
theorem tree3625 : Closed state3625 := by
  apply closeTree state3625 [] cert3625
  · simp
  · decide
def state3666 := stateFrom [25, 9, 4, 0] 807411760 33620480
def cert3666 : SearchTree := .node [(2, .node []), (10, .node []), (12, .node []), (20, .node [(24, .node [])]), (24, .node [])]
theorem tree3666 : Closed state3666 := by
  apply closeTree state3666 [] cert3666
  · simp
  · decide
def state3667 := stateFrom [9, 4, 0] 805306416 33554944
def cert3667 : SearchTree := .node [(10, .hole 0), (14, .node [(11, .node []), (12, .node []), (13, .node []), (19, .node [])]), (16, .hole 1), (17, .node [(12, .node []), (20, .node [])]), (20, .hole 2), (21, .hole 3), (24, .hole 4), (25, .hole 5)]
theorem tree3667 : Closed state3667 := by
  apply closeTree state3667 [state3456, state3534, state3579, state3601, state3625, state3666] cert3667
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3456
    · exact tree3534
    · exact tree3579
    · exact tree3601
    · exact tree3625
    · exact tree3666
  · decide
def state3799 := stateFrom [17, 13, 12, 4, 0] 855638832 3289090
def cert3799 : SearchTree := .node [(20, .node []), (21, .node [])]
theorem tree3799 : Closed state3799 := by
  apply closeTree state3799 [] cert3799
  · simp
  · decide
def state3800 := stateFrom [20, 13, 12, 4, 0] 318767888 3223554
def cert3800 : SearchTree := .node []
theorem tree3800 : Closed state3800 := by
  apply closeTree state3800 [] cert3800
  · simp
  · decide
def state3801 := stateFrom [21, 13, 12, 4, 0] 318767888 3289090
def cert3801 : SearchTree := .node []
theorem tree3801 : Closed state3801 := by
  apply closeTree state3801 [] cert3801
  · simp
  · decide
def state3802 := stateFrom [13, 12, 4, 0] 318767888 3158018
def cert3802 : SearchTree := .node [(5, .node [(20, .node [(25, .node [])]), (21, .node [(24, .node [])])]), (16, .node [(20, .node []), (21, .node [])]), (17, .hole 0), (20, .hole 1), (21, .hole 2)]
theorem tree3802 : Closed state3802 := by
  apply closeTree state3802 [state3799, state3800, state3801] cert3802
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree3799
    · exact tree3800
    · exact tree3801
  · decide
def state3803 := stateFrom [12, 4, 0] 285212944 1052672
def cert3803 : SearchTree := .node [(13, .hole 0)]
theorem tree3803 : Closed state3803 := by
  apply closeTree state3803 [state3802] cert3803
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3802
  · decide
def state3865 := stateFrom [23, 7, 14, 13, 4, 0] 369165840 2162745480
def cert3865 : SearchTree := .node [(16, .node [(12, .node [])]), (25, .node [(21, .node [])]), (26, .node [(22, .node [])])]
theorem tree3865 : Closed state3865 := by
  apply closeTree state3865 [] cert3865
  · simp
  · decide
def state3867 := stateFrom [7, 14, 13, 4, 0] 369100304 2153799816
def cert3867 : SearchTree := .node [(20, .node [(19, .node [(15, .node [])]), (25, .node [(21, .node [])]), (26, .node [(22, .node [])])]), (23, .hole 0)]
theorem tree3867 : Closed state3867 := by
  apply closeTree state3867 [state3865] cert3867
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3865
  · decide
def state3893 := stateFrom [14, 13, 4, 0] 369100304 6316040
def cert3893 : SearchTree := .node [(7, .hole 0), (17, .node []), (18, .node []), (20, .node []), (23, .node []), (31, .node [])]
theorem tree3893 : Closed state3893 := by
  apply closeTree state3893 [state3867] cert3893
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree3867
  · decide
def state3961 := stateFrom [21, 13, 4, 0] 302121488 18882816
def cert3961 : SearchTree := .node [(1, .node []), (2, .node []), (6, .node []), (12, .node [(16, .node [])]), (16, .node [(20, .node [])]), (20, .node [])]
theorem tree3961 : Closed state3961 := by
  apply closeTree state3961 [] cert3961
  · simp
  · decide
end E34C.Sorted8x2x2
