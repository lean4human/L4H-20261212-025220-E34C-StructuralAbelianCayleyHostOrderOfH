import Sorted35Compact26Bundle

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state15802 := stateFrom [17, 10, 1, 0] 17247568386 302384256
def cert15802 : SearchTree := .node [(8, .node []), (11, .node []), (18, .node []), (25, .node []), (29, .node []), (33, .node [])]
theorem tree15802 : Closed state15802 := by
  apply closeTree state15802 [] cert15802
  · simp
  · decide
def state15885 := stateFrom [34, 29, 11, 20, 10, 1, 0] 17247961602 10530905316
def cert15885 : SearchTree := .node [(7, .node []), (8, .node [(33, .node [])]), (25, .node []), (33, .node [])]
theorem tree15885 : Closed state15885 := by
  apply closeTree state15885 [] cert15885
  · simp
  · decide
def state15886 := stateFrom [29, 11, 20, 10, 1, 0] 17247961602 856722624
def cert15886 : SearchTree := .node [(8, .node [(7, .node []), (25, .node [])]), (16, .node [(25, .node []), (33, .node [])]), (34, .hole 0)]
theorem tree15886 : Closed state15886 := by
  apply closeTree state15886 [state15885] cert15886
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree15885
  · decide
def state15889 := stateFrom [11, 20, 10, 1, 0] 17247568386 51416064
def cert15889 : SearchTree := .node [(12, .node []), (18, .node []), (29, .hole 0)]
theorem tree15889 : Closed state15889 := by
  apply closeTree state15889 [state15886] cert15889
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree15886
  · decide
def state15917 := stateFrom [21, 20, 10, 1, 0] 17264347650 36750336
def cert15917 : SearchTree := .node []
theorem tree15917 : Closed state15917 := by
  apply closeTree state15917 [] cert15917
  · simp
  · decide
def state15922 := stateFrom [29, 20, 10, 1, 0] 17247568386 839943360
def cert15922 : SearchTree := .node []
theorem tree15922 : Closed state15922 := by
  apply closeTree state15922 [] cert15922
  · simp
  · decide
def state15925 := stateFrom [33, 20, 10, 1, 0] 17260163586 12919538700
def cert15925 : SearchTree := .node []
theorem tree15925 : Closed state15925 := by
  apply closeTree state15925 [] cert15925
  · simp
  · decide
def state15926 := stateFrom [20, 10, 1, 0] 17247568386 34636800
def cert15926 : SearchTree := .node [(3, .node [(11, .node [])]), (4, .node []), (7, .node []), (11, .hole 0), (12, .node [(29, .node [])]), (15, .node []), (18, .node []), (21, .hole 1), (29, .hole 2), (33, .hole 3)]
theorem tree15926 : Closed state15926 := by
  apply closeTree state15926 [state15889, state15917, state15922, state15925] cert15926
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree15889
    · exact tree15917
    · exact tree15922
    · exact tree15925
  · decide
def state15965 := stateFrom [21, 10, 1, 0] 17248059906 52448256
def cert15965 : SearchTree := .node [(6, .node []), (12, .node []), (19, .node []), (22, .node []), (25, .node []), (30, .node []), (33, .node [])]
theorem tree15965 : Closed state15965 := by
  apply closeTree state15965 [] cert15965
  · simp
  · decide
def state15996 := stateFrom [22, 10, 1, 0] 17249092098 46150656
def cert15996 : SearchTree := .node [(8, .node []), (13, .node []), (24, .node []), (31, .node [])]
theorem tree15996 : Closed state15996 := by
  apply closeTree state15996 [] cert15996
  · simp
  · decide
def state16053 := stateFrom [33, 24, 10, 1, 0] 17255371266 12937350156
def cert16053 : SearchTree := .node []
theorem tree16053 : Closed state16053 := by
  apply closeTree state16053 [] cert16053
  · simp
  · decide
def state16054 := stateFrom [24, 10, 1, 0] 17255371266 52448256
def cert16054 : SearchTree := .node [(11, .node [(33, .node [(26, .node [(3, .node []), (4, .node [])])])]), (15, .node []), (22, .node []), (25, .node []), (33, .hole 0)]
theorem tree16054 : Closed state16054 := by
  apply closeTree state16054 [state16053] cert16054
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree16053
  · decide
def state16108 := stateFrom [33, 25, 10, 1, 0] 17406368514 12919538700
def cert16108 : SearchTree := .node []
theorem tree16108 : Closed state16108 := by
  apply closeTree state16108 [] cert16108
  · simp
  · decide
def state16109 := stateFrom [25, 10, 1, 0] 17263757826 34636800
def cert16109 : SearchTree := .node [(8, .node []), (14, .node []), (16, .node []), (17, .node []), (18, .node []), (19, .node []), (21, .node []), (22, .node []), (33, .hole 0)]
theorem tree16109 : Closed state16109 := by
  apply closeTree state16109 [state16108] cert16109
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree16108
  · decide
def state16163 := stateFrom [32, 27, 10, 1, 0] 18324922914 6610617624
def cert16163 : SearchTree := .node []
theorem tree16163 : Closed state16163 := by
  apply closeTree state16163 [] cert16163
  · simp
  · decide
def state16164 := stateFrom [33, 27, 10, 1, 0] 17792242242 13053068556
def cert16164 : SearchTree := .node []
theorem tree16164 : Closed state16164 := by
  apply closeTree state16164 [] cert16164
  · simp
  · decide
def state16165 := stateFrom [27, 10, 1, 0] 17246978562 168166656
def cert16165 : SearchTree := .node [(3, .node []), (6, .node []), (8, .node []), (11, .node []), (12, .node []), (22, .node []), (25, .node []), (29, .node []), (32, .hole 0), (33, .hole 1)]
theorem tree16165 : Closed state16165 := by
  apply closeTree state16165 [state16163, state16164] cert16165
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree16163
    · exact tree16164
  · decide
def state16194 := stateFrom [28, 10, 1, 0] 17381196546 302384256
def cert16194 : SearchTree := .node [(12, .node []), (19, .node []), (29, .node [])]
theorem tree16194 : Closed state16194 := by
  apply closeTree state16194 [] cert16194
  · simp
  · decide
def state16238 := stateFrom [18, 29, 10, 1, 0] 17666411394 571409472
def cert16238 : SearchTree := .node []
theorem tree16238 : Closed state16238 := by
  apply closeTree state16238 [] cert16238
  · simp
  · decide
def state16244 := stateFrom [30, 29, 10, 1, 0] 17516495490 1644758112
def cert16244 : SearchTree := .node []
theorem tree16244 : Closed state16244 := by
  apply closeTree state16244 [] cert16244
  · simp
  · decide
def state16247 := stateFrom [29, 10, 1, 0] 17515414146 571016256
def cert16247 : SearchTree := .node [(3, .node [(11, .node [(26, .node [(25, .node [])]), (34, .node [(25, .node [])])])]), (11, .node []), (12, .node []), (18, .hole 0), (30, .hole 1)]
theorem tree16247 : Closed state16247 := by
  apply closeTree state16247 [state16238, state16244] cert16247
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree16238
    · exact tree16244
  · decide
def state16297 := stateFrom [30, 10, 1, 0] 17783849538 1108378656
def cert16297 : SearchTree := .node [(4, .node []), (11, .node []), (16, .node []), (19, .node []), (21, .node []), (24, .node []), (31, .node [])]
theorem tree16297 : Closed state16297 := by
  apply closeTree state16297 [] cert16297
  · simp
  · decide
def state16337 := stateFrom [31, 10, 1, 0] 18320720418 2183152656
def cert16337 : SearchTree := .node [(3, .node []), (11, .node []), (15, .node []), (18, .node []), (22, .node []), (25, .node []), (32, .node [])]
theorem tree16337 : Closed state16337 := by
  apply closeTree state16337 [] cert16337
  · simp
  · decide
def state16389 := stateFrom [33, 32, 10, 1, 0] 19402854930 12922659852
def cert16389 : SearchTree := .node []
theorem tree16389 : Closed state16389 := by
  apply closeTree state16389 [] cert16389
  · simp
  · decide
def state16390 := stateFrom [32, 10, 1, 0] 19394462226 4332725256
def cert16390 : SearchTree := .node [(6, .node [(14, .node [(26, .node [])])]), (14, .node [(15, .node [])]), (15, .node []), (18, .node []), (28, .node []), (33, .hole 0)]
theorem tree16390 : Closed state16390 := by
  apply closeTree state16390 [state16389] cert16390
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree16389
  · decide
def state16425 := stateFrom [33, 10, 1, 0] 21541945866 8631882756
def cert16425 : SearchTree := .node [(7, .node []), (11, .node []), (16, .node []), (24, .node []), (30, .node [])]
theorem tree16425 : Closed state16425 := by
  apply closeTree state16425 [] cert16425
  · simp
  · decide
end E34C.Sorted35

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state16426 := stateFrom [10, 1, 0] 17246978562 33555456
def cert16426 : SearchTree := .node [(12, .node [(3, .node []), (13, .node []), (19, .node []), (21, .node []), (28, .node [(29, .node [])]), (29, .node [])]), (13, .hole 0), (14, .hole 1), (15, .hole 2), (16, .hole 3), (17, .hole 4), (20, .hole 5), (21, .hole 6), (22, .hole 7), (24, .hole 8), (25, .hole 9), (27, .hole 10), (28, .hole 11), (29, .hole 12), (30, .hole 13), (31, .hole 14), (32, .hole 15), (33, .hole 16)]
theorem tree16426 : Closed state16426 := by
  apply closeTree state16426 [state15567, state15611, state15662, state15754, state15802, state15926, state15965, state15996, state16054, state16109, state16165, state16194, state16247, state16297, state16337, state16390, state16425] cert16426
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree15567
    · exact tree15611
    · exact tree15662
    · exact tree15754
    · exact tree15802
    · exact tree15926
    · exact tree15965
    · exact tree15996
    · exact tree16054
    · exact tree16109
    · exact tree16165
    · exact tree16194
    · exact tree16247
    · exact tree16297
    · exact tree16337
    · exact tree16390
    · exact tree16425
  · decide
def state16504 := stateFrom [14, 11, 1, 0] 17217627138 4313860104
def cert16504 : SearchTree := .node [(12, .node []), (15, .node []), (21, .node []), (24, .node []), (27, .node []), (33, .node [])]
theorem tree16504 : Closed state16504 := by
  apply closeTree state16504 [] cert16504
  · simp
  · decide
def state16553 := stateFrom [32, 15, 11, 1, 0] 17215931394 6460311576
def cert16553 : SearchTree := .node []
theorem tree16553 : Closed state16553 := by
  apply closeTree state16553 [] cert16553
  · simp
  · decide
def state16554 := stateFrom [33, 15, 11, 1, 0] 17220133890 15050246172
def cert16554 : SearchTree := .node []
theorem tree16554 : Closed state16554 := by
  apply closeTree state16554 [] cert16554
  · simp
  · decide
def state16555 := stateFrom [15, 11, 1, 0] 17215538178 2165344272
def cert16555 : SearchTree := .node [(5, .node []), (12, .node []), (13, .node []), (16, .node []), (18, .node []), (20, .node []), (24, .node []), (29, .node []), (32, .hole 0), (33, .hole 1)]
theorem tree16555 : Closed state16555 := by
  apply closeTree state16555 [state16553, state16554] cert16555
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree16553
    · exact tree16554
  · decide
def state16595 := stateFrom [16, 11, 1, 0] 17214505986 1091110944
def cert16595 : SearchTree := .node [(7, .node []), (12, .node []), (17, .node [(31, .node [(20, .node [])])]), (31, .node [])]
theorem tree16595 : Closed state16595 := by
  apply closeTree state16595 [] cert16595
  · simp
  · decide
def state16643 := stateFrom [32, 17, 11, 1, 0] 17217209346 6996494424
def cert16643 : SearchTree := .node []
theorem tree16643 : Closed state16643 := by
  apply closeTree state16643 [] cert16643
  · simp
  · decide
def state16644 := stateFrom [33, 17, 11, 1, 0] 17218216962 13438945356
def cert16644 : SearchTree := .node []
theorem tree16644 : Closed state16644 := by
  apply closeTree state16644 [] cert16644
  · simp
  · decide
def state16645 := stateFrom [17, 11, 1, 0] 17214014466 554043456
def cert16645 : SearchTree := .node [(8, .node []), (12, .node []), (14, .node []), (18, .node []), (21, .node []), (27, .node []), (31, .node [(32, .node [])]), (32, .hole 0), (33, .hole 1)]
theorem tree16645 : Closed state16645 := by
  apply closeTree state16645 [state16643, state16644] cert16645
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree16643
    · exact tree16644
  · decide
def state16724 := stateFrom [24, 25, 29, 20, 19, 11, 1, 0] 17280927234 4193909232
def cert16724 : SearchTree := .node []
theorem tree16724 : Closed state16724 := by
  apply closeTree state16724 [] cert16724
  · simp
  · decide
def state16725 := stateFrom [25, 29, 20, 19, 11, 1, 0] 17280927234 4181314032
def cert16725 : SearchTree := .node [(7, .node []), (8, .node [(16, .node [(33, .node [])]), (24, .node [])]), (15, .node []), (16, .node [(24, .node [])]), (24, .hole 0)]
theorem tree16725 : Closed state16725 := by
  apply closeTree state16725 [state16724] cert16725
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree16724
  · decide
def state16742 := stateFrom [34, 29, 20, 19, 11, 1, 0] 17280927234 10632157668
def cert16742 : SearchTree := .node [(8, .node [(16, .node [(7, .node [])]), (24, .node [])]), (16, .node [(24, .node [])]), (24, .node []), (33, .node [])]
theorem tree16742 : Closed state16742 := by
  apply closeTree state16742 [] cert16742
  · simp
  · decide
def state16743 := stateFrom [29, 20, 19, 11, 1, 0] 17280927234 957974976
def cert16743 : SearchTree := .node [(17, .node [(7, .node []), (8, .node [(16, .node [(33, .node [])])]), (16, .node [])]), (25, .hole 0), (34, .hole 1)]
theorem tree16743 : Closed state16743 := by
  apply closeTree state16743 [state16725, state16742] cert16743
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree16725
    · exact tree16742
  · decide
def state16746 := stateFrom [20, 19, 11, 1, 0] 17280927234 152668416
def cert16746 : SearchTree := .node [(21, .node []), (29, .hole 0)]
theorem tree16746 : Closed state16746 := by
  apply closeTree state16746 [state16743] cert16746
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree16743
  · decide
def state16790 := stateFrom [24, 25, 29, 28, 19, 11, 1, 0] 17280927234 8487795192
def cert16790 : SearchTree := .node []
theorem tree16790 : Closed state16790 := by
  apply closeTree state16790 [] cert16790
  · simp
  · decide
def state16791 := stateFrom [25, 29, 28, 19, 11, 1, 0] 17280927234 7401458136
def cert16791 : SearchTree := .node [(7, .node []), (8, .node [(16, .node [(33, .node [])]), (24, .node [])]), (15, .node []), (16, .node [(24, .node [])]), (24, .hole 0)]
theorem tree16791 : Closed state16791 := by
  apply closeTree state16791 [state16790] cert16791
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree16790
  · decide
def state16807 := stateFrom [34, 29, 28, 19, 11, 1, 0] 17280927234 10630044132
def cert16807 : SearchTree := .node [(8, .node [(16, .node [(7, .node [])]), (24, .node [])]), (16, .node [(24, .node [])]), (24, .node []), (33, .node [])]
theorem tree16807 : Closed state16807 := by
  apply closeTree state16807 [] cert16807
  · simp
  · decide
def state16808 := stateFrom [29, 28, 19, 11, 1, 0] 17280927234 956893632
def cert16808 : SearchTree := .node [(17, .node [(7, .node []), (8, .node [(16, .node [(33, .node [])])]), (16, .node [])]), (25, .hole 0), (34, .hole 1)]
theorem tree16808 : Closed state16808 := by
  apply closeTree state16808 [state16791, state16807] cert16808
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree16791
    · exact tree16807
  · decide
def state16811 := stateFrom [28, 19, 11, 1, 0] 17280927234 420022656
def cert16811 : SearchTree := .node [(29, .hole 0)]
theorem tree16811 : Closed state16811 := by
  apply closeTree state16811 [state16808] cert16811
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree16808
  · decide
def state16818 := stateFrom [19, 11, 1, 0] 17213817858 151587072
def cert16818 : SearchTree := .node [(9, .node []), (12, .node []), (15, .node []), (20, .hole 0), (21, .node []), (28, .hole 1), (29, .node [])]
theorem tree16818 : Closed state16818 := by
  apply closeTree state16818 [state16746, state16811] cert16818
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree16746
    · exact tree16811
  · decide
def state16868 := stateFrom [33, 20, 11, 1, 0] 17218216962 12969871884
def cert16868 : SearchTree := .node []
theorem tree16868 : Closed state16868 := by
  apply closeTree state16868 [] cert16868
  · simp
  · decide
def state16869 := stateFrom [20, 11, 1, 0] 17214014466 84969984
def cert16869 : SearchTree := .node [(3, .node [(21, .node [])]), (12, .node []), (15, .node []), (18, .node []), (21, .node []), (27, .node []), (30, .node []), (33, .hole 0)]
theorem tree16869 : Closed state16869 := by
  apply closeTree state16869 [state16868] cert16869
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree16868
  · decide
def state16936 := stateFrom [20, 32, 12, 22, 11, 1, 0] 17216619522 15263677212
def cert16936 : SearchTree := .node [(5, .node []), (6, .node [(30, .node [])]), (30, .node [])]
theorem tree16936 : Closed state16936 := by
  apply closeTree state16936 [] cert16936
  · simp
  · decide
end E34C.Sorted35
