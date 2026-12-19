import Sorted35Compact70Bundle

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state40819 := stateFrom [20, 2, 7, 0] 1346379936 8591409156
def cert40819 : SearchTree := .node [(9, .node []), (11, .node []), (15, .node []), (24, .node []), (25, .hole 0), (27, .node []), (32, .node []), (33, .node [])]
theorem tree40819 : Closed state40819 := by
  apply closeTree state40819 [state40810] cert40819
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree40810
  · decide
def state40838 := stateFrom [23, 2, 7, 0] 1342767264 8600440836
def cert40838 : SearchTree := .node [(18, .node []), (32, .node [])]
theorem tree40838 : Closed state40838 := by
  apply closeTree state40838 [] cert40838
  · simp
  · decide
def state40880 := stateFrom [24, 2, 7, 0] 1342570656 8610916356
def cert40880 : SearchTree := .node [(9, .node []), (19, .node []), (20, .node []), (27, .node [(34, .node [])]), (31, .node []), (32, .node []), (34, .node [])]
theorem tree40880 : Closed state40880 := by
  apply closeTree state40880 [] cert40880
  · simp
  · decide
def state40920 := stateFrom [11, 25, 2, 7, 0] 1411793568 10796145684
def cert40920 : SearchTree := .node []
theorem tree40920 : Closed state40920 := by
  apply closeTree state40920 [] cert40920
  · simp
  · decide
def state40926 := stateFrom [19, 25, 2, 7, 0] 1879441632 8632472580
def cert40926 : SearchTree := .node []
theorem tree40926 : Closed state40926 := by
  apply closeTree state40926 [] cert40926
  · simp
  · decide
def state40931 := stateFrom [20, 25, 2, 7, 0] 1342570656 8637166596
def cert40931 : SearchTree := .node []
theorem tree40931 : Closed state40931 := by
  apply closeTree state40931 [] cert40931
  · simp
  · decide
def state40937 := stateFrom [31, 25, 2, 7, 0] 1879441632 10796145684
def cert40937 : SearchTree := .node []
theorem tree40937 : Closed state40937 := by
  apply closeTree state40937 [] cert40937
  · simp
  · decide
def state40939 := stateFrom [32, 25, 2, 7, 0] 1342570656 12926850060
def cert40939 : SearchTree := .node []
theorem tree40939 : Closed state40939 := by
  apply closeTree state40939 [] cert40939
  · simp
  · decide
def state40942 := stateFrom [25, 2, 7, 0] 1342570656 8631882756
def cert40942 : SearchTree := .node [(8, .node [(19, .node [(6, .node [(23, .node [])]), (29, .node [(23, .node [])])])]), (9, .node []), (10, .node []), (11, .hole 0), (19, .hole 1), (20, .hole 2), (31, .hole 3), (32, .hole 4)]
theorem tree40942 : Closed state40942 := by
  apply closeTree state40942 [state40920, state40926, state40931, state40937, state40939] cert40942
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree40920
    · exact tree40926
    · exact tree40931
    · exact tree40937
    · exact tree40939
  · decide
def state40978 := stateFrom [26, 2, 7, 0] 1342767264 8673823236
def cert40978 : SearchTree := .node [(9, .node []), (10, .node []), (18, .node []), (21, .node []), (33, .node [])]
theorem tree40978 : Closed state40978 := by
  apply closeTree state40978 [] cert40978
  · simp
  · decide
def state41011 := stateFrom [27, 2, 7, 0] 1343258784 8757708036
def cert41011 : SearchTree := .node [(9, .node [(32, .node [(5, .node [(33, .node [])])])]), (24, .node []), (32, .node []), (34, .node [])]
theorem tree41011 : Closed state41011 := by
  apply closeTree state41011 [] cert41011
  · simp
  · decide
def state41045 := stateFrom [9, 29, 2, 7, 0] 1347461280 9328132932
def cert41045 : SearchTree := .node [(24, .node [(5, .node [(10, .node [(18, .node [])]), (18, .node []), (25, .node [])]), (10, .node []), (25, .node [])])]
theorem tree41045 : Closed state41045 := by
  apply closeTree state41045 [] cert41045
  · simp
  · decide
def state41076 := stateFrom [29, 2, 7, 0] 1346379936 9261023556
def cert41076 : SearchTree := .node [(9, .hole 0), (15, .node [(16, .node [])]), (16, .node []), (17, .node []), (24, .node []), (33, .node []), (34, .node [])]
theorem tree41076 : Closed state41076 := by
  apply closeTree state41076 [state41045] cert41076
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree41045
  · decide
def state41131 := stateFrom [20, 31, 2, 7, 0] 1359349920 11279573076
def cert41131 : SearchTree := .node []
theorem tree41131 : Closed state41131 := by
  apply closeTree state41131 [] cert41131
  · simp
  · decide
def state41134 := stateFrom [26, 31, 2, 7, 0] 1358956704 11341988436
def cert41134 : SearchTree := .node []
theorem tree41134 : Closed state41134 := by
  apply closeTree state41134 [] cert41134
  · simp
  · decide
def state41135 := stateFrom [32, 31, 2, 7, 0] 18538825890 15602811996
def cert41135 : SearchTree := .node []
theorem tree41135 : Closed state41135 := by
  apply closeTree state41135 [] cert41135
  · simp
  · decide
def state41136 := stateFrom [34, 31, 2, 7, 0] 5653924008 28588376406
def cert41136 : SearchTree := .node []
theorem tree41136 : Closed state41136 := by
  apply closeTree state41136 [] cert41136
  · simp
  · decide
def state41137 := stateFrom [31, 2, 7, 0] 1358956704 11274289236
def cert41137 : SearchTree := .node [(3, .node []), (9, .node []), (13, .node [(20, .node [(17, .node [(10, .node []), (29, .node [])]), (23, .node [])])]), (20, .hole 0), (26, .hole 1), (32, .hole 2), (34, .hole 3)]
theorem tree41137 : Closed state41137 := by
  apply closeTree state41137 [state41131, state41134, state41135, state41136] cert41137
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree41131
    · exact tree41134
    · exact tree41135
    · exact tree41136
  · decide
def state41188 := stateFrom [23, 33, 2, 7, 0] 1444955808 10746400788
def cert41188 : SearchTree := .node []
theorem tree41188 : Closed state41188 := by
  apply closeTree state41188 [] cert41188
  · simp
  · decide
def state41192 := stateFrom [24, 33, 2, 7, 0] 1413489312 10754590740
def cert41192 : SearchTree := .node []
theorem tree41192 : Closed state41192 := by
  apply closeTree state41192 [] cert41192
  · simp
  · decide
def state41195 := stateFrom [32, 33, 2, 7, 0] 18589156002 15065941020
def cert41195 : SearchTree := .node []
theorem tree41195 : Closed state41195 := by
  apply closeTree state41195 [] cert41195
  · simp
  · decide
def state41196 := stateFrom [33, 2, 7, 0] 1409286816 10737418260
def cert41196 : SearchTree := .node [(3, .node []), (11, .node [(24, .node [(13, .node []), (22, .node [(27, .node [])])])]), (19, .node []), (21, .node []), (23, .hole 0), (24, .hole 1), (32, .hole 2)]
theorem tree41196 : Closed state41196 := by
  apply closeTree state41196 [state41188, state41192, state41195] cert41196
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree41188
    · exact tree41192
    · exact tree41195
  · decide
def state41234 := stateFrom [34, 2, 7, 0] 1476395424 30064771086
def cert41234 : SearchTree := .node [(6, .node []), (9, .node []), (18, .node []), (29, .node [])]
theorem tree41234 : Closed state41234 := by
  apply closeTree state41234 [] cert41234
  · simp
  · decide
def state41235 := stateFrom [2, 7, 0] 1342177440 8589934596
def cert41235 : SearchTree := .node [(3, .node [(8, .node []), (9, .node []), (10, .node []), (32, .node []), (33, .node [])]), (4, .hole 0), (6, .hole 1), (8, .hole 2), (10, .hole 3), (11, .hole 4), (12, .hole 5), (13, .hole 6), (14, .hole 7), (15, .hole 8), (16, .hole 9), (17, .hole 10), (18, .hole 11), (19, .hole 12), (20, .hole 13), (23, .hole 14), (24, .hole 15), (25, .hole 16), (26, .hole 17), (27, .hole 18), (29, .hole 19), (31, .hole 20), (33, .hole 21), (34, .hole 22)]
theorem tree41235 : Closed state41235 := by
  apply closeTree state41235 [state39828, state39875, state39937, state39991, state40050, state40235, state40320, state40481, state40518, state40539, state40574, state40632, state40725, state40819, state40838, state40880, state40942, state40978, state41011, state41076, state41137, state41196, state41234] cert41235
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree39828
    · exact tree39875
    · exact tree39937
    · exact tree39991
    · exact tree40050
    · exact tree40235
    · exact tree40320
    · exact tree40481
    · exact tree40518
    · exact tree40539
    · exact tree40574
    · exact tree40632
    · exact tree40725
    · exact tree40819
    · exact tree40838
    · exact tree40880
    · exact tree40942
    · exact tree40978
    · exact tree41011
    · exact tree41076
    · exact tree41137
    · exact tree41196
    · exact tree41234
  · decide
def state41272 := stateFrom [2, 6, 3, 7, 0] 19595788434 14495514732
def cert41272 : SearchTree := .node [(10, .node [(27, .node [(19, .node []), (26, .node [])]), (28, .node [(21, .node [(32, .node [])]), (32, .node [])])])]
theorem tree41272 : Closed state41272 := by
  apply closeTree state41272 [] cert41272
  · simp
  · decide
def state41330 := stateFrom [6, 3, 7, 0] 19595788434 4831838280
def cert41330 : SearchTree := .node [(2, .hole 0), (10, .node [(17, .node [])]), (13, .node []), (17, .node []), (20, .node []), (22, .node []), (27, .node []), (33, .node [])]
theorem tree41330 : Closed state41330 := by
  apply closeTree state41330 [state41272] cert41330
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree41272
  · decide
def state41392 := stateFrom [12, 8, 3, 7, 0] 19662897810 5511319848
def cert41392 : SearchTree := .node []
theorem tree41392 : Closed state41392 := by
  apply closeTree state41392 [] cert41392
  · simp
  · decide
def state41401 := stateFrom [15, 8, 3, 7, 0] 19604181138 5504008488
def cert41401 : SearchTree := .node []
theorem tree41401 : Closed state41401 := by
  apply closeTree state41401 [] cert41401
  · simp
  · decide
def state41408 := stateFrom [23, 8, 3, 7, 0] 19596869778 5511909672
def cert41408 : SearchTree := .node []
theorem tree41408 : Closed state41408 := by
  apply closeTree state41408 [] cert41408
  · simp
  · decide
end E34C.Sorted35

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state41414 := stateFrom [8, 3, 7, 0] 19595788434 5502927144
def cert41414 : SearchTree := .node [(2, .node [(9, .node [(28, .node []), (29, .node [(22, .node [])])])]), (9, .node []), (10, .node [(12, .node [])]), (12, .hole 0), (15, .hole 1), (23, .hole 2)]
theorem tree41414 : Closed state41414 := by
  apply closeTree state41414 [state41392, state41401, state41408] cert41414
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree41392
    · exact tree41401
    · exact tree41408
  · decide
def state41467 := stateFrom [9, 3, 7, 0] 11005853844 4898947656
def cert41467 : SearchTree := .node [(1, .node []), (10, .node []), (13, .node []), (16, .node []), (17, .node []), (20, .node []), (27, .node []), (34, .node [])]
theorem tree41467 : Closed state41467 := by
  apply closeTree state41467 [] cert41467
  · simp
  · decide
def state41541 := stateFrom [28, 34, 15, 11, 3, 7, 0] 2424901776 22204050762
def cert41541 : SearchTree := .node [(5, .node []), (9, .node []), (24, .node [])]
theorem tree41541 : Closed state41541 := by
  apply closeTree state41541 [] cert41541
  · simp
  · decide
def state41544 := stateFrom [34, 15, 11, 3, 7, 0] 2424901776 21626915082
def cert41544 : SearchTree := .node [(12, .node [(5, .node []), (24, .node [])]), (16, .node [(9, .node []), (20, .node []), (32, .node [])]), (28, .hole 0)]
theorem tree41544 : Closed state41544 := by
  apply closeTree state41544 [state41541] cert41544
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree41541
  · decide
def state41545 := stateFrom [15, 11, 3, 7, 0] 2424311952 4447045896
def cert41545 : SearchTree := .node [(34, .hole 0)]
theorem tree41545 : Closed state41545 := by
  apply closeTree state41545 [state41544] cert41545
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree41544
  · decide
def state41572 := stateFrom [18, 11, 3, 7, 0] 2417000592 4446357768
def cert41572 : SearchTree := .node [(34, .node [(12, .node [(8, .node [])]), (16, .node [(32, .node [])])])]
theorem tree41572 : Closed state41572 := by
  apply closeTree state41572 [] cert41572
  · simp
  · decide
def state41585 := stateFrom [24, 11, 3, 7, 0] 2422235280 4446357768
def cert41585 : SearchTree := .node []
theorem tree41585 : Closed state41585 := by
  apply closeTree state41585 [] cert41585
  · simp
  · decide
def state41589 := stateFrom [25, 11, 3, 7, 0] 2422235280 4479913224
def cert41589 : SearchTree := .node []
theorem tree41589 : Closed state41589 := by
  apply closeTree state41589 [] cert41589
  · simp
  · decide
def state41592 := stateFrom [26, 11, 3, 7, 0] 2425393296 4513663752
def cert41592 : SearchTree := .node []
theorem tree41592 : Closed state41592 := by
  apply closeTree state41592 [] cert41592
  · simp
  · decide
def state41594 := stateFrom [29, 11, 3, 7, 0] 2483421840 4987038024
def cert41594 : SearchTree := .node []
theorem tree41594 : Closed state41594 := by
  apply closeTree state41594 [] cert41594
  · simp
  · decide
def state41597 := stateFrom [32, 11, 3, 7, 0] 2954903760 4479520008
def cert41597 : SearchTree := .node []
theorem tree41597 : Closed state41597 := by
  apply closeTree state41597 [] cert41597
  · simp
  · decide
def state41598 := stateFrom [33, 11, 3, 7, 0] 3493863600 13103008524
def cert41598 : SearchTree := .node []
theorem tree41598 : Closed state41598 := by
  apply closeTree state41598 [] cert41598
  · simp
  · decide
def state41599 := stateFrom [34, 11, 3, 7, 0] 2424311952 21625833738
def cert41599 : SearchTree := .node []
theorem tree41599 : Closed state41599 := by
  apply closeTree state41599 [] cert41599
  · simp
  · decide
def state41600 := stateFrom [11, 3, 7, 0] 2415919248 4445964552
def cert41600 : SearchTree := .node [(1, .node []), (2, .node []), (10, .node []), (12, .node []), (13, .node []), (15, .hole 0), (17, .node []), (18, .hole 1), (20, .node []), (21, .node []), (24, .hole 2), (25, .hole 3), (26, .hole 4), (29, .hole 5), (32, .hole 6), (33, .hole 7), (34, .hole 8)]
theorem tree41600 : Closed state41600 := by
  apply closeTree state41600 [state41545, state41572, state41585, state41589, state41592, state41594, state41597, state41598, state41599] cert41600
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree41545
    · exact tree41572
    · exact tree41585
    · exact tree41589
    · exact tree41592
    · exact tree41594
    · exact tree41597
    · exact tree41598
    · exact tree41599
  · decide
def state41648 := stateFrom [17, 12, 3, 7, 0] 3491774640 4404418056
def cert41648 : SearchTree := .node [(33, .node [(30, .node [(9, .node [])])])]
theorem tree41648 : Closed state41648 := by
  apply closeTree state41648 [] cert41648
  · simp
  · decide
def state41658 := stateFrom [34, 12, 3, 7, 0] 3493863600 21684556554
def cert41658 : SearchTree := .node []
theorem tree41658 : Closed state41658 := by
  apply closeTree state41658 [] cert41658
  · simp
  · decide
def state41659 := stateFrom [12, 3, 7, 0] 3489661104 4370469384
def cert41659 : SearchTree := .node [(8, .node [(10, .node [(30, .node [(32, .node [])])])]), (10, .node []), (16, .node []), (17, .hole 0), (25, .node []), (33, .node []), (34, .hole 1)]
theorem tree41659 : Closed state41659 := by
  apply closeTree state41659 [state41648, state41658] cert41659
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree41648
    · exact tree41658
  · decide
def state41747 := stateFrom [28, 12, 10, 14, 3, 7, 0] 11072963220 5430533160
def cert41747 : SearchTree := .node [(30, .node []), (32, .node [])]
theorem tree41747 : Closed state41747 := by
  apply closeTree state41747 [] cert41747
  · simp
  · decide
def state41748 := stateFrom [12, 10, 14, 3, 7, 0] 11072963220 5429550120
def cert41748 : SearchTree := .node [(2, .node [(30, .node [])]), (4, .node [(30, .node []), (32, .node [])]), (26, .node [(24, .node []), (30, .node [])]), (28, .hole 0)]
theorem tree41748 : Closed state41748 := by
  apply closeTree state41748 [state41747] cert41748
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree41747
  · decide
def state41782 := stateFrom [10, 14, 3, 7, 0] 2415919248 4347415560
def cert41782 : SearchTree := .node [(12, .hole 0), (18, .node [(8, .node [])]), (22, .node [(4, .node []), (27, .node [])])]
theorem tree41782 : Closed state41782 := by
  apply closeTree state41782 [state41748] cert41782
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree41748
  · decide
def state41845 := stateFrom [18, 14, 3, 7, 0] 2417000592 4314253320
def cert41845 : SearchTree := .node [(26, .node []), (34, .node [(4, .node [(8, .node [])])])]
theorem tree41845 : Closed state41845 := by
  apply closeTree state41845 [] cert41845
  · simp
  · decide
def state41859 := stateFrom [21, 14, 3, 7, 0] 2416312464 4313860104
def cert41859 : SearchTree := .node []
theorem tree41859 : Closed state41859 := by
  apply closeTree state41859 [] cert41859
  · simp
  · decide
def state41883 := stateFrom [22, 14, 3, 7, 0] 2550727056 4319143944
def cert41883 : SearchTree := .node [(30, .node [(4, .node [(12, .node [])]), (8, .node [(12, .node [])]), (27, .node [(20, .node [])])])]
theorem tree41883 : Closed state41883 := by
  apply closeTree state41883 [] cert41883
  · simp
  · decide
def state41886 := stateFrom [26, 14, 3, 7, 0] 2424311952 4381559304
def cert41886 : SearchTree := .node []
theorem tree41886 : Closed state41886 := by
  apply closeTree state41886 [] cert41886
  · simp
  · decide
def state41889 := stateFrom [29, 14, 3, 7, 0] 2484109968 4854933576
def cert41889 : SearchTree := .node []
theorem tree41889 : Closed state41889 := by
  apply closeTree state41889 [] cert41889
  · simp
  · decide
def state41891 := stateFrom [30, 14, 3, 7, 0] 2550727056 5395994664
def cert41891 : SearchTree := .node []
theorem tree41891 : Closed state41891 := by
  apply closeTree state41891 [] cert41891
  · simp
  · decide
def state41894 := stateFrom [32, 14, 3, 7, 0] 2953183440 4347415560
def cert41894 : SearchTree := .node []
theorem tree41894 : Closed state41894 := by
  apply closeTree state41894 [] cert41894
  · simp
  · decide
def state41895 := stateFrom [33, 14, 3, 7, 0] 3490250928 12970904076
def cert41895 : SearchTree := .node []
theorem tree41895 : Closed state41895 := by
  apply closeTree state41895 [] cert41895
  · simp
  · decide
def state41896 := stateFrom [34, 14, 3, 7, 0] 2417000592 21627947274
def cert41896 : SearchTree := .node []
theorem tree41896 : Closed state41896 := by
  apply closeTree state41896 [] cert41896
  · simp
  · decide
def state41897 := stateFrom [14, 3, 7, 0] 2415919248 4313860104
def cert41897 : SearchTree := .node [(2, .node []), (8, .node []), (10, .hole 0), (12, .node []), (13, .node []), (15, .node []), (16, .node [(18, .node [])]), (18, .hole 1), (20, .node []), (21, .hole 2), (22, .hole 3), (26, .hole 4), (29, .hole 5), (30, .hole 6), (32, .hole 7), (33, .hole 8), (34, .hole 9)]
theorem tree41897 : Closed state41897 := by
  apply closeTree state41897 [state41782, state41845, state41859, state41883, state41886, state41889, state41891, state41894, state41895, state41896] cert41897
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree41782
    · exact tree41845
    · exact tree41859
    · exact tree41883
    · exact tree41886
    · exact tree41889
    · exact tree41891
    · exact tree41894
    · exact tree41895
    · exact tree41896
  · decide
def state41921 := stateFrom [15, 3, 7, 0] 2550137232 4304441352
def cert41921 : SearchTree := .node [(10, .node []), (22, .node [])]
theorem tree41921 : Closed state41921 := by
  apply closeTree state41921 [] cert41921
  · simp
  · decide
def state41958 := stateFrom [16, 3, 7, 0] 2483028624 4299759624
def cert41958 : SearchTree := .node [(10, .node []), (12, .node []), (18, .node []), (20, .node []), (21, .node []), (27, .node []), (34, .node [])]
theorem tree41958 : Closed state41958 := by
  apply closeTree state41958 [] cert41958
  · simp
  · decide
def state41980 := stateFrom [17, 3, 7, 0] 2449474704 4297474056
def cert41980 : SearchTree := .node [(13, .node []), (27, .node [])]
theorem tree41980 : Closed state41980 := by
  apply closeTree state41980 [] cert41980
  · simp
  · decide
end E34C.Sorted35
