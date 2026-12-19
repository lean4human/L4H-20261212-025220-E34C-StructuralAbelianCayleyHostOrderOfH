import Sorted34Compact36Bundle

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state22875 := stateFrom [17, 7, 5, 6, 3, 2, 0] 13958774806 3117997288
def cert22875 : SearchTree := .node [(13, .node [(16, .node [(12, .node []), (14, .node [])]), (18, .node [(14, .node [])]), (21, .node [])]), (15, .hole 0), (16, .hole 1), (18, .hole 2), (21, .node [])]
theorem tree22875 : Closed state22875 := by
  apply closeTree state22875 [state22863, state22866, state22870] cert22875
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree22863
    · exact tree22866
    · exact tree22870
  · decide
def state22890 := stateFrom [26, 7, 5, 6, 3, 2, 0] 14025752854 3115904232
def cert22890 : SearchTree := .node [(27, .node [])]
theorem tree22890 : Closed state22890 := by
  apply closeTree state22890 [] cert22890
  · simp
  · decide
def state22906 := stateFrom [26, 30, 7, 5, 6, 3, 2, 0] 13958643734 3216568296
def cert22906 : SearchTree := .node [(29, .node [(25, .node [(27, .node [])]), (27, .node [])]), (31, .node [(27, .node [])])]
theorem tree22906 : Closed state22906 := by
  apply closeTree state22906 [] cert22906
  · simp
  · decide
def state22913 := stateFrom [30, 7, 5, 6, 3, 2, 0] 13958643734 3145731816
def cert22913 : SearchTree := .node [(13, .node []), (22, .node []), (26, .hole 0), (28, .node [(31, .node [(27, .node [])])]), (29, .node []), (31, .node [])]
theorem tree22913 : Closed state22913 := by
  apply closeTree state22913 [state22906] cert22913
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree22906
  · decide
def state22914 := stateFrom [7, 5, 6, 3, 2, 0] 13958643734 3087007976
def cert22914 : SearchTree := .node [(16, .node [(14, .node [(17, .node [])]), (15, .node []), (17, .node [])]), (17, .hole 0), (19, .node [(23, .node [])]), (26, .hole 1), (30, .hole 2)]
theorem tree22914 : Closed state22914 := by
  apply closeTree state22914 [state22875, state22890, state22913] cert22914
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree22875
    · exact tree22890
    · exact tree22913
  · decide
def state22935 := stateFrom [5, 6, 3, 2, 0] 13958643734 2952790120
def cert22935 : SearchTree := .node [(7, .hole 0), (22, .node [])]
theorem tree22935 : Closed state22935 := by
  apply closeTree state22935 [state22914] cert22935
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree22914
  · decide
def state23009 := stateFrom [6, 3, 2, 0] 13958643734 2415919176
def cert23009 : SearchTree := .node [(5, .hole 0), (7, .node []), (8, .node [(10, .node [])]), (10, .node []), (11, .node []), (19, .node []), (22, .node []), (23, .node [])]
theorem tree23009 : Closed state23009 := by
  apply closeTree state23009 [state22935] cert23009
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree22935
  · decide
def state23102 := stateFrom [10, 8, 3, 2, 0] 13287555270 2768241960
def cert23102 : SearchTree := .node []
theorem tree23102 : Closed state23102 := by
  apply closeTree state23102 [] cert23102
  · simp
  · decide
def state23115 := stateFrom [31, 8, 3, 2, 0] 13161728070 2751463720
def cert23115 : SearchTree := .node []
theorem tree23115 : Closed state23115 := by
  apply closeTree state23115 [] cert23115
  · simp
  · decide
def state23116 := stateFrom [8, 3, 2, 0] 13153337414 2751463720
def cert23116 : SearchTree := .node [(7, .node [(9, .node [(28, .node [(26, .node [(29, .node [])]), (27, .node []), (29, .node [])])])]), (9, .node []), (10, .hole 0), (31, .hole 1)]
theorem tree23116 : Closed state23116 := by
  apply closeTree state23116 [state23102, state23115] cert23116
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree23102
    · exact tree23115
  · decide
def state23175 := stateFrom [23, 9, 3, 2, 0] 13020184710 2459970120
def cert23175 : SearchTree := .node []
theorem tree23175 : Closed state23175 := by
  apply closeTree state23175 [] cert23175
  · simp
  · decide
def state23179 := stateFrom [30, 9, 3, 2, 0] 13021225094 3523215960
def cert23179 : SearchTree := .node []
theorem tree23179 : Closed state23179 := by
  apply closeTree state23179 [] cert23179
  · simp
  · decide
def state23180 := stateFrom [9, 3, 2, 0] 13019119750 2449474120
def cert23180 : SearchTree := .node [(5, .node []), (8, .node [(10, .node [(33, .node [(28, .node [])])])]), (10, .node []), (11, .node []), (16, .node []), (23, .hole 0), (30, .hole 1)]
theorem tree23180 : Closed state23180 := by
  apply closeTree state23180 [state23175, state23179] cert23180
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree23175
    · exact tree23179
  · decide
def state23216 := stateFrom [11, 10, 3, 2, 0] 12952011014 2340425352
def cert23216 : SearchTree := .node []
theorem tree23216 : Closed state23216 := by
  apply closeTree state23216 [] cert23216
  · simp
  · decide
def state23223 := stateFrom [12, 10, 3, 2, 0] 12985565958 2302678152
def cert23223 : SearchTree := .node []
theorem tree23223 : Closed state23223 := by
  apply closeTree state23223 [] cert23223
  · simp
  · decide
def state23230 := stateFrom [18, 10, 3, 2, 0] 12952568070 2298807432
def cert23230 : SearchTree := .node []
theorem tree23230 : Closed state23230 := by
  apply closeTree state23230 [] cert23230
  · simp
  · decide
def state23234 := stateFrom [19, 10, 3, 2, 0] 12985893638 2299167880
def cert23234 : SearchTree := .node []
theorem tree23234 : Closed state23234 := by
  apply closeTree state23234 [] cert23234
  · simp
  · decide
def state23240 := stateFrom [10, 3, 2, 0] 12952011014 2298479752
def cert23240 : SearchTree := .node [(9, .node [(11, .node [(6, .node [(14, .node [])]), (32, .node []), (33, .node [(25, .node []), (27, .node [])])])]), (11, .hole 0), (12, .hole 1), (18, .hole 2), (19, .hole 3)]
theorem tree23240 : Closed state23240 := by
  apply closeTree state23240 [state23216, state23223, state23230, state23234] cert23240
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree23216
    · exact tree23223
    · exact tree23230
    · exact tree23234
  · decide
def state23299 := stateFrom [12, 11, 3, 2, 0] 12918456838 2243960072
def cert23299 : SearchTree := .node [(28, .node [(17, .node [])])]
theorem tree23299 : Closed state23299 := by
  apply closeTree state23299 [] cert23299
  · simp
  · decide
def state23315 := stateFrom [20, 11, 3, 2, 0] 12918587910 2224376072
def cert23315 : SearchTree := .node []
theorem tree23315 : Closed state23315 := by
  apply closeTree state23315 [] cert23315
  · simp
  · decide
def state23320 := stateFrom [24, 11, 3, 2, 0] 12920562182 2243960072
def cert23320 : SearchTree := .node []
theorem tree23320 : Closed state23320 := by
  apply closeTree state23320 [] cert23320
  · simp
  · decide
def state23322 := stateFrom [28, 11, 3, 2, 0] 12918587910 2491418952
def cert23322 : SearchTree := .node []
theorem tree23322 : Closed state23322 := by
  apply closeTree state23322 [] cert23322
  · simp
  · decide
def state23325 := stateFrom [11, 3, 2, 0] 12918456838 2222983432
def cert23325 : SearchTree := .node [(5, .node []), (7, .node []), (10, .node [(12, .node [(7, .node [(6, .node []), (16, .node [])])])]), (12, .hole 0), (13, .node []), (20, .hole 1), (24, .hole 2), (28, .hole 3)]
theorem tree23325 : Closed state23325 := by
  apply closeTree state23325 [state23299, state23315, state23320, state23322] cert23325
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree23299
    · exact tree23315
    · exact tree23320
    · exact tree23322
  · decide
def state23389 := stateFrom [22, 12, 3, 2, 0] 12902237190 2186301960
def cert23389 : SearchTree := .node []
theorem tree23389 : Closed state23389 := by
  apply closeTree state23389 [] cert23389
  · simp
  · decide
def state23392 := stateFrom [29, 12, 3, 2, 0] 12968920326 2856325800
def cert23392 : SearchTree := .node []
theorem tree23392 : Closed state23392 := by
  apply closeTree state23392 [] cert23392
  · simp
  · decide
def state23395 := stateFrom [12, 3, 2, 0] 12901680134 2185237000
def cert23395 : SearchTree := .node [(5, .node []), (11, .node [(13, .node [(24, .node [(25, .node [])])])]), (13, .node []), (14, .node []), (20, .node []), (22, .hole 0), (29, .hole 1)]
theorem tree23395 : Closed state23395 := by
  apply closeTree state23395 [state23389, state23392] cert23395
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree23389
    · exact tree23392
  · decide
def state23449 := stateFrom [12, 13, 3, 2, 0] 12926847494 2170565640
def cert23449 : SearchTree := .node [(14, .node [(9, .node [(7, .node [])]), (32, .node [(30, .node [])]), (33, .node [(31, .node [])])])]
theorem tree23449 : Closed state23449 := by
  apply closeTree state23449 [] cert23449
  · simp
  · decide
def state23476 := stateFrom [13, 3, 2, 0] 12893292550 2166367240
def cert23476 : SearchTree := .node [(5, .node []), (8, .node []), (12, .hole 0), (14, .node []), (15, .node [])]
theorem tree23476 : Closed state23476 := by
  apply closeTree state23476 [state23449] cert23476
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree23449
  · decide
def state23514 := stateFrom [32, 15, 13, 14, 3, 2, 0] 12905878534 3770673208
def cert23514 : SearchTree := .node [(20, .node [])]
theorem tree23514 : Closed state23514 := by
  apply closeTree state23514 [] cert23514
  · simp
  · decide
def state23521 := stateFrom [33, 15, 13, 14, 3, 2, 0] 12905878534 3233671192
def cert23521 : SearchTree := .node [(9, .node []), (21, .node []), (31, .node [])]
theorem tree23521 : Closed state23521 := by
  apply closeTree state23521 [] cert23521
  · simp
  · decide
end E34C.Sorted34

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state23522 := stateFrom [15, 13, 14, 3, 2, 0] 12905878534 2159601672
def cert23522 : SearchTree := .node [(10, .node [(8, .node []), (9, .node []), (20, .node [])]), (22, .node [(20, .node []), (21, .node [])]), (32, .hole 0), (33, .hole 1)]
theorem tree23522 : Closed state23522 := by
  apply closeTree state23522 [state23514, state23521] cert23522
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree23514
    · exact tree23521
  · decide
def state23530 := stateFrom [13, 14, 3, 2, 0] 12905878534 2159044616
def cert23530 : SearchTree := .node [(15, .hole 0)]
theorem tree23530 : Closed state23530 := by
  apply closeTree state23530 [state23522] cert23530
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree23522
  · decide
def state23551 := stateFrom [14, 3, 2, 0] 12889100294 2156939272
def cert23551 : SearchTree := .node [(5, .node []), (13, .hole 0), (15, .node []), (16, .node []), (27, .node [])]
theorem tree23551 : Closed state23551 := by
  apply closeTree state23551 [state23530] cert23551
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree23530
  · decide
def state23598 := stateFrom [14, 15, 3, 2, 0] 12895397894 2153304072
def cert23598 : SearchTree := .node [(16, .node [(11, .node [(10, .node []), (22, .node [])]), (33, .node [(22, .node []), (31, .node [])])])]
theorem tree23598 : Closed state23598 := by
  apply closeTree state23598 [] cert23598
  · simp
  · decide
def state23628 := stateFrom [15, 3, 2, 0] 12887007238 2152239112
def cert23628 : SearchTree := .node [(5, .node []), (9, .node []), (14, .hole 0), (16, .node []), (17, .node []), (19, .node []), (24, .node [(26, .node [])]), (26, .node [])]
theorem tree23628 : Closed state23628 := by
  apply closeTree state23628 [state23598] cert23628
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree23598
  · decide
def state23678 := stateFrom [18, 16, 3, 2, 0] 12886523910 2149916680
def cert23678 : SearchTree := .node []
theorem tree23678 : Closed state23678 := by
  apply closeTree state23678 [] cert23678
  · simp
  · decide
def state23682 := stateFrom [23, 16, 3, 2, 0] 13020184710 2158307336
def cert23682 : SearchTree := .node []
theorem tree23682 : Closed state23682 := by
  apply closeTree state23682 [] cert23682
  · simp
  · decide
def state23685 := stateFrom [30, 16, 3, 2, 0] 13020184710 3492094040
def cert23685 : SearchTree := .node []
theorem tree23685 : Closed state23685 := by
  apply closeTree state23685 [] cert23685
  · simp
  · decide
def state23687 := stateFrom [16, 3, 2, 0] 12885966854 2149916680
def cert23687 : SearchTree := .node [(5, .node []), (15, .node [(17, .node [(32, .node []), (33, .node [(11, .node []), (21, .node [])])])]), (17, .node []), (18, .hole 0), (23, .hole 1), (30, .hole 2)]
theorem tree23687 : Closed state23687 := by
  apply closeTree state23687 [state23678, state23682, state23685] cert23687
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree23678
    · exact tree23682
    · exact tree23685
  · decide
def state23749 := stateFrom [27, 17, 3, 2, 0] 12902237190 2316452488
def cert23749 : SearchTree := .node []
theorem tree23749 : Closed state23749 := by
  apply closeTree state23749 [] cert23749
  · simp
  · decide
def state23753 := stateFrom [17, 3, 2, 0] 12885458950 2148679688
def cert23753 : SearchTree := .node [(5, .node []), (10, .node []), (16, .node [(18, .node [(13, .node [(11, .node [])])])]), (18, .node []), (22, .node []), (27, .hole 0)]
theorem tree23753 : Closed state23753 := by
  apply closeTree state23753 [state23749] cert23753
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree23749
  · decide
def state23814 := stateFrom [29, 19, 3, 2, 0] 12968920326 2819457192
def cert23814 : SearchTree := .node []
theorem tree23814 : Closed state23814 := by
  apply closeTree state23814 [] cert23814
  · simp
  · decide
def state23817 := stateFrom [19, 3, 2, 0] 12885032966 2148368392
def cert23817 : SearchTree := .node [(5, .node []), (10, .node []), (11, .node []), (12, .node []), (20, .node []), (23, .node []), (27, .node []), (28, .node []), (29, .hole 0)]
theorem tree23817 : Closed state23817 := by
  apply closeTree state23817 [state23814] cert23817
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree23814
  · decide
def state23866 := stateFrom [16, 21, 19, 20, 3, 2, 0] 12885229574 3761954872
def cert23866 : SearchTree := .node [(7, .node []), (14, .node []), (15, .node []), (24, .node []), (27, .node [])]
theorem tree23866 : Closed state23866 := by
  apply closeTree state23866 [] cert23866
  · simp
  · decide
def state23879 := stateFrom [26, 21, 19, 20, 3, 2, 0] 12952338694 3116035304
def cert23879 : SearchTree := .node [(24, .node []), (25, .node [])]
theorem tree23879 : Closed state23879 := by
  apply closeTree state23879 [] cert23879
  · simp
  · decide
def state23896 := stateFrom [32, 21, 19, 20, 3, 2, 0] 12885229574 3774543928
def cert23896 : SearchTree := .node [(14, .node [(31, .node [(13, .node [(15, .node [])]), (15, .node [])])]), (30, .node []), (31, .node [])]
theorem tree23896 : Closed state23896 := by
  apply closeTree state23896 [] cert23896
  · simp
  · decide
def state23906 := stateFrom [33, 21, 19, 20, 3, 2, 0] 12885229574 3229282328
def cert23906 : SearchTree := .node [(15, .node []), (31, .node [])]
theorem tree23906 : Closed state23906 := by
  apply closeTree state23906 [] cert23906
  · simp
  · decide
def state23907 := stateFrom [21, 19, 20, 3, 2, 0] 12885229574 2151342088
def cert23907 : SearchTree := .node [(9, .node [(7, .node []), (8, .node [])]), (16, .hole 0), (25, .node [(7, .node [(26, .node [])]), (26, .node [])]), (26, .hole 1), (32, .hole 2), (33, .hole 3)]
theorem tree23907 : Closed state23907 := by
  apply closeTree state23907 [state23866, state23879, state23896, state23906] cert23907
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree23866
    · exact tree23879
    · exact tree23896
    · exact tree23906
  · decide
def state23914 := stateFrom [19, 20, 3, 2, 0] 12885229574 2149236744
def cert23914 : SearchTree := .node [(21, .hole 0)]
theorem tree23914 : Closed state23914 := by
  apply closeTree state23914 [state23907] cert23914
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree23907
  · decide
def state23934 := stateFrom [20, 3, 2, 0] 12885229574 2148679688
def cert23934 : SearchTree := .node [(5, .node []), (7, .node []), (19, .hole 0), (21, .node []), (22, .node []), (24, .node [])]
theorem tree23934 : Closed state23934 := by
  apply closeTree state23934 [state23914] cert23934
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree23914
  · decide
def state23957 := stateFrom [30, 15, 22, 20, 21, 3, 2, 0] 12885590022 4285888504
def cert23957 : SearchTree := .node []
theorem tree23957 : Closed state23957 := by
  apply closeTree state23957 [] cert23957
  · simp
  · decide
def state23958 := stateFrom [15, 22, 20, 21, 3, 2, 0] 12885590022 3094704360
def cert23958 : SearchTree := .node [(13, .node [(16, .node [])]), (14, .node [(30, .node [(31, .node [])])]), (16, .node [(30, .node [(31, .node [])])]), (30, .hole 0)]
theorem tree23958 : Closed state23958 := by
  apply closeTree state23958 [state23957] cert23958
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree23957
  · decide
def state23982 := stateFrom [33, 22, 20, 21, 3, 2, 0] 12885590022 3237312536
def cert23982 : SearchTree := .node [(14, .node []), (16, .node []), (31, .node [])]
theorem tree23982 : Closed state23982 := by
  apply closeTree state23982 [] cert23982
  · simp
  · decide
def state23983 := stateFrom [22, 20, 21, 3, 2, 0] 12885590022 2155180040
def cert23983 : SearchTree := .node [(15, .hole 0), (32, .node [(13, .node [(31, .node [(14, .node [])])]), (30, .node []), (31, .node [])]), (33, .hole 1)]
theorem tree23983 : Closed state23983 := by
  apply closeTree state23983 [state23958, state23982] cert23983
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree23958
    · exact tree23982
  · decide
def state23989 := stateFrom [20, 21, 3, 2, 0] 12885590022 2150981640
def cert23989 : SearchTree := .node [(22, .hole 0)]
theorem tree23989 : Closed state23989 := by
  apply closeTree state23989 [state23983] cert23989
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree23983
  · decide
def state24009 := stateFrom [21, 3, 2, 0] 12885458950 2149916680
def cert24009 : SearchTree := .node [(20, .hole 0), (22, .node []), (23, .node [])]
theorem tree24009 : Closed state24009 := by
  apply closeTree state24009 [state23989] cert24009
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree23989
  · decide
def state24039 := stateFrom [33, 21, 5, 22, 3, 2, 0] 12886425606 4041783416
def cert24039 : SearchTree := .node [(15, .node []), (31, .node [])]
theorem tree24039 : Closed state24039 := by
  apply closeTree state24039 [] cert24039
  · simp
  · decide
end E34C.Sorted34
