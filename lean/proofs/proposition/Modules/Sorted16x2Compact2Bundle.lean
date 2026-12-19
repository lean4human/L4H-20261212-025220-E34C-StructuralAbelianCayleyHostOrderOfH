import Sorted16x2Compact0Bundle

namespace E34C.Sorted16x2
set_option maxRecDepth 10000
def state1249 := stateFrom [14, 30, 2, 1, 0] 2148601866 1343012884
def cert1249 : SearchTree := .node []
theorem tree1249 : Closed state1249 := by
  apply closeTree state1249 [] cert1249
  · simp
  · decide
def state1256 := stateFrom [15, 30, 2, 1, 0] 2149720074 1343012884
def cert1256 : SearchTree := .node []
theorem tree1256 : Closed state1256 := by
  apply closeTree state1256 [] cert1256
  · simp
  · decide
def state1271 := stateFrom [16, 30, 2, 1, 0] 2147762186 1342373908
def cert1271 : SearchTree := .node [(17, .node [])]
theorem tree1271 : Closed state1271 := by
  apply closeTree state1271 [] cert1271
  · simp
  · decide
def state1277 := stateFrom [17, 30, 2, 1, 0] 2148040714 1342373908
def cert1277 : SearchTree := .node []
theorem tree1277 : Closed state1277 := by
  apply closeTree state1277 [] cert1277
  · simp
  · decide
def state1284 := stateFrom [18, 30, 2, 1, 0] 2148601866 1343012884
def cert1284 : SearchTree := .node []
theorem tree1284 : Closed state1284 := by
  apply closeTree state1284 [] cert1284
  · simp
  · decide
def state1290 := stateFrom [19, 30, 2, 1, 0] 2149720074 1343012884
def cert1290 : SearchTree := .node []
theorem tree1290 : Closed state1290 := by
  apply closeTree state1290 [] cert1290
  · simp
  · decide
def state1294 := stateFrom [20, 30, 2, 1, 0] 2151957514 1345335316
def cert1294 : SearchTree := .node []
theorem tree1294 : Closed state1294 := by
  apply closeTree state1294 [] cert1294
  · simp
  · decide
def state1297 := stateFrom [21, 30, 2, 1, 0] 2156431370 1345335316
def cert1297 : SearchTree := .node []
theorem tree1297 : Closed state1297 := by
  apply closeTree state1297 [] cert1297
  · simp
  · decide
def state1301 := stateFrom [22, 30, 2, 1, 0] 2165313802 1354763284
def cert1301 : SearchTree := .node []
theorem tree1301 : Closed state1301 := by
  apply closeTree state1301 [] cert1301
  · simp
  · decide
def state1304 := stateFrom [25, 30, 2, 1, 0] 2290092170 1392509716
def cert1304 : SearchTree := .node []
theorem tree1304 : Closed state1304 := by
  apply closeTree state1304 [] cert1304
  · simp
  · decide
def state1305 := stateFrom [27, 30, 2, 1, 0] 2717909546 1543504084
def cert1305 : SearchTree := .node []
theorem tree1305 : Closed state1305 := by
  apply closeTree state1305 [] cert1305
  · simp
  · decide
def state1306 := stateFrom [29, 30, 2, 1, 0] 2281701514 1879048244
def cert1306 : SearchTree := .node []
theorem tree1306 : Closed state1306 := by
  apply closeTree state1306 [] cert1306
  · simp
  · decide
def state1307 := stateFrom [30, 2, 1, 0] 2147483658 1342177300
def cert1307 : SearchTree := .node [(5, .hole 0), (7, .node []), (9, .node []), (10, .node [(22, .node [(12, .node []), (20, .node [])])]), (12, .node []), (13, .node []), (14, .hole 1), (15, .hole 2), (16, .hole 3), (17, .hole 4), (18, .hole 5), (19, .hole 6), (20, .hole 7), (21, .hole 8), (22, .hole 9), (25, .hole 10), (27, .hole 11), (29, .hole 12)]
theorem tree1307 : Closed state1307 := by
  apply closeTree state1307 [state1171, state1249, state1256, state1271, state1277, state1284, state1290, state1294, state1297, state1301, state1304, state1305, state1306] cert1307
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1171
    · exact tree1249
    · exact tree1256
    · exact tree1271
    · exact tree1277
    · exact tree1284
    · exact tree1290
    · exact tree1294
    · exact tree1297
    · exact tree1301
    · exact tree1304
    · exact tree1305
    · exact tree1306
  · decide
def state1308 := stateFrom [2, 1, 0] 2147483658 1073741828
def cert1308 : SearchTree := .node [(4, .node [(7, .node []), (9, .node []), (16, .node []), (17, .node []), (20, .node []), (21, .node [])]), (6, .hole 0), (7, .hole 1), (8, .hole 2), (9, .hole 3), (10, .hole 4), (11, .hole 5), (12, .hole 6), (13, .hole 7), (14, .hole 8), (15, .hole 9), (16, .hole 10), (17, .hole 11), (18, .hole 12), (19, .hole 13), (20, .hole 14), (21, .hole 15), (22, .hole 16), (23, .hole 17), (24, .hole 18), (25, .hole 19), (26, .hole 20), (27, .hole 21), (28, .hole 22), (29, .hole 23), (30, .hole 24)]
theorem tree1308 : Closed state1308 := by
  apply closeTree state1308 [state97, state125, state155, state214, state260, state300, state330, state359, state392, state422, state469, state538, state675, state780, state811, state863, state910, state934, state959, state985, state1022, state1056, state1084, state1112, state1307] cert1308
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree97
    · exact tree125
    · exact tree155
    · exact tree214
    · exact tree260
    · exact tree300
    · exact tree330
    · exact tree359
    · exact tree392
    · exact tree422
    · exact tree469
    · exact tree538
    · exact tree675
    · exact tree780
    · exact tree811
    · exact tree863
    · exact tree910
    · exact tree934
    · exact tree959
    · exact tree985
    · exact tree1022
    · exact tree1056
    · exact tree1084
    · exact tree1112
    · exact tree1307
  · decide
def state1354 := stateFrom [8, 4, 1, 0] 570425890 285212944
def cert1354 : SearchTree := .node [(6, .node [(7, .node [])]), (13, .node []), (17, .node [])]
theorem tree1354 : Closed state1354 := by
  apply closeTree state1354 [] cert1354
  · simp
  · decide
def state1379 := stateFrom [10, 4, 1, 0] 545261602 339739728
def cert1379 : SearchTree := .node [(7, .node []), (9, .node []), (15, .node []), (17, .node []), (21, .node []), (27, .node [])]
theorem tree1379 : Closed state1379 := by
  apply closeTree state1379 [] cert1379
  · simp
  · decide
def state1415 := stateFrom [12, 4, 1, 0] 538976290 286265616
def cert1415 : SearchTree := .node [(9, .node [(25, .node [(16, .node []), (21, .node []), (29, .node [])])]), (17, .node []), (25, .node [])]
theorem tree1415 : Closed state1415 := by
  apply closeTree state1415 [] cert1415
  · simp
  · decide
def state1449 := stateFrom [14, 4, 1, 0] 537428002 272909328
def cert1449 : SearchTree := .node [(9, .node []), (11, .node []), (21, .node []), (23, .node [])]
theorem tree1449 : Closed state1449 := by
  apply closeTree state1449 [] cert1449
  · simp
  · decide
def state1474 := stateFrom [16, 4, 1, 0] 537002018 269553680
def cert1474 : SearchTree := .node [(10, .node [(11, .node [])]), (13, .node [(21, .node [])]), (21, .node [])]
theorem tree1474 : Closed state1474 := by
  apply closeTree state1474 [] cert1474
  · simp
  · decide
def state1513 := stateFrom [17, 4, 1, 0] 536936482 270671888
def cert1513 : SearchTree := .node [(10, .node [(11, .node [])]), (12, .node [(20, .node [(8, .node []), (24, .node []), (29, .node [])])]), (20, .node [])]
theorem tree1513 : Closed state1513 := by
  apply closeTree state1513 [] cert1513
  · simp
  · decide
def state1520 := stateFrom [20, 4, 1, 0] 538976290 269553680
def cert1520 : SearchTree := .node [(9, .node []), (17, .node []), (25, .node [])]
theorem tree1520 : Closed state1520 := by
  apply closeTree state1520 [] cert1520
  · simp
  · decide
def state1527 := stateFrom [21, 4, 1, 0] 537923618 270671888
def cert1527 : SearchTree := .node [(9, .node []), (16, .node []), (24, .node [])]
theorem tree1527 : Closed state1527 := by
  apply closeTree state1527 [] cert1527
  · simp
  · decide
def state1539 := stateFrom [24, 4, 1, 0] 570425890 286265616
def cert1539 : SearchTree := .node [(14, .node []), (17, .node []), (21, .node [])]
theorem tree1539 : Closed state1539 := by
  apply closeTree state1539 [] cert1539
  · simp
  · decide
def state1544 := stateFrom [25, 4, 1, 0] 553648418 304095760
def cert1544 : SearchTree := .node [(20, .node [])]
theorem tree1544 : Closed state1544 := by
  apply closeTree state1544 [] cert1544
  · simp
  · decide
def state1602 := stateFrom [16, 28, 4, 1, 0] 537923618 285409552
def cert1602 : SearchTree := .node [(17, .node [])]
theorem tree1602 : Closed state1602 := by
  apply closeTree state1602 [] cert1602
  · simp
  · decide
def state1603 := stateFrom [17, 28, 4, 1, 0] 538976290 285409552
def cert1603 : SearchTree := .node []
theorem tree1603 : Closed state1603 := by
  apply closeTree state1603 [] cert1603
  · simp
  · decide
def state1604 := stateFrom [21, 28, 4, 1, 0] 570556962 288370960
def cert1604 : SearchTree := .node []
theorem tree1604 : Closed state1604 := by
  apply closeTree state1604 [] cert1604
  · simp
  · decide
def state1605 := stateFrom [25, 28, 4, 1, 0] 538976290 318767888
def cert1605 : SearchTree := .node []
theorem tree1605 : Closed state1605 := by
  apply closeTree state1605 [] cert1605
  · simp
  · decide
def state1606 := stateFrom [28, 4, 1, 0] 536870946 285212944
def cert1606 : SearchTree := .node [(6, .node []), (9, .node [(25, .node [(13, .node []), (16, .node []), (21, .node [])])]), (10, .node []), (13, .node []), (16, .hole 0), (17, .hole 1), (21, .hole 2), (25, .hole 3)]
theorem tree1606 : Closed state1606 := by
  apply closeTree state1606 [state1602, state1603, state1604, state1605] cert1606
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree1602
    · exact tree1603
    · exact tree1604
    · exact tree1605
  · decide
def state1607 := stateFrom [4, 1, 0] 536870946 268435472
def cert1607 : SearchTree := .node [(6, .node [(9, .node []), (11, .node []), (13, .node []), (31, .node [])]), (8, .hole 0), (10, .hole 1), (12, .hole 2), (13, .node [(16, .node [])]), (14, .hole 3), (16, .hole 4), (17, .hole 5), (20, .hole 6), (21, .hole 7), (24, .hole 8), (25, .hole 9), (28, .hole 10)]
theorem tree1607 : Closed state1607 := by
  apply closeTree state1607 [state1354, state1379, state1415, state1449, state1474, state1513, state1520, state1527, state1539, state1544, state1606] cert1607
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1354
    · exact tree1379
    · exact tree1415
    · exact tree1449
    · exact tree1474
    · exact tree1513
    · exact tree1520
    · exact tree1527
    · exact tree1539
    · exact tree1544
    · exact tree1606
  · decide
def state1650 := stateFrom [8, 5, 1, 0] 301990418 553648416
def cert1650 : SearchTree := .node [(6, .node [(7, .node [])]), (12, .node []), (17, .node [])]
theorem tree1650 : Closed state1650 := by
  apply closeTree state1650 [] cert1650
  · simp
  · decide
def state1694 := stateFrom [21, 10, 5, 1, 0] 276891666 678442144
def cert1694 : SearchTree := .node []
theorem tree1694 : Closed state1694 := by
  apply closeTree state1694 [] cert1694
  · simp
  · decide
def state1697 := stateFrom [26, 10, 5, 1, 0] 276891666 742393056
def cert1697 : SearchTree := .node []
theorem tree1697 : Closed state1697 := by
  apply closeTree state1697 [] cert1697
  · simp
  · decide
def state1699 := stateFrom [10, 5, 1, 0] 276826130 675284128
def cert1699 : SearchTree := .node [(6, .node [(9, .node [(3, .node [(12, .node [])]), (31, .node [])])]), (9, .node []), (14, .node []), (16, .node []), (21, .hole 0), (26, .hole 1)]
theorem tree1699 : Closed state1699 := by
  apply closeTree state1699 [state1694, state1697] cert1699
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree1694
    · exact tree1697
  · decide
end E34C.Sorted16x2

namespace E34C.Sorted16x2
set_option maxRecDepth 10000
def state1771 := stateFrom [13, 5, 1, 0] 269488146 555753760
def cert1771 : SearchTree := .node [(9, .node [(25, .node [(16, .node []), (20, .node []), (28, .node [])])]), (17, .node []), (25, .node [])]
theorem tree1771 : Closed state1771 := by
  apply closeTree state1771 [] cert1771
  · simp
  · decide
def state1801 := stateFrom [14, 5, 1, 0] 268992530 545540128
def cert1801 : SearchTree := .node [(9, .node []), (10, .node []), (21, .node []), (22, .node [])]
theorem tree1801 : Closed state1801 := by
  apply closeTree state1801 [] cert1801
  · simp
  · decide
def state1826 := stateFrom [16, 5, 1, 0] 268566546 539041824
def cert1826 : SearchTree := .node [(10, .node [(11, .node [])]), (12, .node [(20, .node [])]), (20, .node [])]
theorem tree1826 : Closed state1826 := by
  apply closeTree state1826 [] cert1826
  · simp
  · decide
def state1913 := stateFrom [21, 17, 5, 1, 0] 268501010 540160032
def cert1913 : SearchTree := .node []
theorem tree1913 : Closed state1913 := by
  apply closeTree state1913 [] cert1913
  · simp
  · decide
def state1914 := stateFrom [17, 5, 1, 0] 268501010 538054688
def cert1914 : SearchTree := .node [(6, .node []), (10, .node [(11, .node [])]), (13, .node [(21, .node [(8, .node []), (24, .node []), (28, .node [])])]), (21, .hole 0)]
theorem tree1914 : Closed state1914 := by
  apply closeTree state1914 [state1913] cert1914
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree1913
  · decide
def state1921 := stateFrom [20, 5, 1, 0] 270540818 538054688
def cert1921 : SearchTree := .node [(9, .node []), (16, .node []), (24, .node [])]
theorem tree1921 : Closed state1921 := by
  apply closeTree state1921 [] cert1921
  · simp
  · decide
def state1928 := stateFrom [21, 5, 1, 0] 269488146 539041824
def cert1928 : SearchTree := .node [(9, .node []), (17, .node []), (25, .node [])]
theorem tree1928 : Closed state1928 := by
  apply closeTree state1928 [] cert1928
  · simp
  · decide
def state1934 := stateFrom [24, 5, 1, 0] 301990418 555753760
def cert1934 : SearchTree := .node [(17, .node []), (20, .node [])]
theorem tree1934 : Closed state1934 := by
  apply closeTree state1934 [] cert1934
  · simp
  · decide
def state1944 := stateFrom [25, 5, 1, 0] 285212946 571478560
def cert1944 : SearchTree := .node [(14, .node []), (21, .node [])]
theorem tree1944 : Closed state1944 := by
  apply closeTree state1944 [] cert1944
  · simp
  · decide
def state2042 := stateFrom [16, 29, 5, 1, 0] 270540818 553845024
def cert2042 : SearchTree := .node [(17, .node [])]
theorem tree2042 : Closed state2042 := by
  apply closeTree state2042 [] cert2042
  · simp
  · decide
def state2043 := stateFrom [17, 29, 5, 1, 0] 269488146 553845024
def cert2043 : SearchTree := .node []
theorem tree2043 : Closed state2043 := by
  apply closeTree state2043 [] cert2043
  · simp
  · decide
def state2044 := stateFrom [20, 29, 5, 1, 0] 302121490 556806432
def cert2044 : SearchTree := .node []
theorem tree2044 : Closed state2044 := by
  apply closeTree state2044 [] cert2044
  · simp
  · decide
def state2045 := stateFrom [25, 29, 5, 1, 0] 269488146 587203360
def cert2045 : SearchTree := .node []
theorem tree2045 : Closed state2045 := by
  apply closeTree state2045 [] cert2045
  · simp
  · decide
def state2046 := stateFrom [29, 5, 1, 0] 268435474 553648416
def cert2046 : SearchTree := .node [(6, .node []), (9, .node [(25, .node [(12, .node []), (16, .node []), (20, .node [])])]), (10, .node []), (12, .node []), (16, .hole 0), (17, .hole 1), (20, .hole 2), (25, .hole 3)]
theorem tree2046 : Closed state2046 := by
  apply closeTree state2046 [state2042, state2043, state2044, state2045] cert2046
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree2042
    · exact tree2043
    · exact tree2044
    · exact tree2045
  · decide
def state2047 := stateFrom [5, 1, 0] 268435474 536870944
def cert2047 : SearchTree := .node [(6, .node [(10, .node []), (13, .node []), (30, .node [])]), (8, .hole 0), (10, .hole 1), (12, .node [(16, .node [])]), (13, .hole 2), (14, .hole 3), (16, .hole 4), (17, .hole 5), (20, .hole 6), (21, .hole 7), (24, .hole 8), (25, .hole 9), (29, .hole 10)]
theorem tree2047 : Closed state2047 := by
  apply closeTree state2047 [state1650, state1699, state1771, state1801, state1826, state1914, state1921, state1928, state1934, state1944, state2046] cert2047
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree1650
    · exact tree1699
    · exact tree1771
    · exact tree1801
    · exact tree1826
    · exact tree1914
    · exact tree1921
    · exact tree1928
    · exact tree1934
    · exact tree1944
    · exact tree2046
  · decide
def state2101 := stateFrom [16, 8, 1, 0] 33686018 16843008
def cert2101 : SearchTree := .node [(2, .node []), (6, .node []), (12, .node [(13, .node [])]), (13, .node [])]
theorem tree2101 : Closed state2101 := by
  apply closeTree state2101 [] cert2101
  · simp
  · decide
def state2119 := stateFrom [24, 8, 1, 0] 33554946 16843008
def cert2119 : SearchTree := .node [(2, .node []), (6, .node []), (17, .node [])]
theorem tree2119 : Closed state2119 := by
  apply closeTree state2119 [] cert2119
  · simp
  · decide
def state2120 := stateFrom [8, 1, 0] 33554946 16777472
def cert2120 : SearchTree := .node [(12, .node [(10, .node []), (17, .node []), (29, .node [])]), (13, .node [(17, .node []), (28, .node [])]), (16, .hole 0), (24, .hole 1)]
theorem tree2120 : Closed state2120 := by
  apply closeTree state2120 [state2101, state2119] cert2120
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree2101
    · exact tree2119
  · decide
def state2171 := stateFrom [16, 9, 1, 0] 16908546 33620480
def cert2171 : SearchTree := .node [(2, .node []), (6, .node []), (12, .node [(13, .node [])]), (13, .node [])]
theorem tree2171 : Closed state2171 := by
  apply closeTree state2171 [] cert2171
  · simp
  · decide
def state2189 := stateFrom [25, 9, 1, 0] 16777474 33620480
def cert2189 : SearchTree := .node [(2, .node []), (6, .node []), (17, .node [])]
theorem tree2189 : Closed state2189 := by
  apply closeTree state2189 [] cert2189
  · simp
  · decide
def state2190 := stateFrom [9, 1, 0] 16777474 33554944
def cert2190 : SearchTree := .node [(12, .node [(28, .node [])]), (13, .node [(10, .node []), (29, .node [])]), (16, .hole 0), (25, .hole 1)]
theorem tree2190 : Closed state2190 := by
  apply closeTree state2190 [state2171, state2189] cert2190
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree2171
    · exact tree2189
  · decide
def state2193 := stateFrom [1, 0] 2 0
def cert2193 : SearchTree := .node [(2, .hole 0), (4, .hole 1), (5, .hole 2), (8, .hole 3), (9, .hole 4), (16, .node []), (17, .node [])]
theorem tree2193 : Closed state2193 := by
  apply closeTree state2193 [state1308, state1607, state2047, state2120, state2190] cert2193
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree1308
    · exact tree1607
    · exact tree2047
    · exact tree2120
    · exact tree2190
  · decide
def state2313 := stateFrom [5, 1, 2, 0] 3221225484 805306418
def cert2313 : SearchTree := .node [(6, .node []), (7, .node []), (16, .node []), (17, .node []), (18, .node []), (19, .node []), (20, .node []), (21, .node [])]
theorem tree2313 : Closed state2313 := by
  apply closeTree state2313 [] cert2313
  · simp
  · decide
def state2349 := stateFrom [6, 1, 2, 0] 3489660956 201326786
def cert2349 : SearchTree := .node [(8, .node []), (9, .node []), (10, .node []), (29, .node [])]
theorem tree2349 : Closed state2349 := by
  apply closeTree state2349 [] cert2349
  · simp
  · decide
def state2390 := stateFrom [7, 1, 2, 0] 3758096428 201326786
def cert2390 : SearchTree := .node [(8, .node []), (9, .node []), (10, .node []), (28, .node [])]
theorem tree2390 : Closed state2390 := by
  apply closeTree state2390 [] cert2390
  · simp
  · decide
def state2411 := stateFrom [8, 1, 2, 0] 3288334412 50332418
def cert2411 : SearchTree := .node [(7, .node [])]
theorem tree2411 : Closed state2411 := by
  apply closeTree state2411 [] cert2411
  · simp
  · decide
def state2434 := stateFrom [9, 1, 2, 0] 3355443340 50332418
def cert2434 : SearchTree := .node [(6, .node [])]
theorem tree2434 : Closed state2434 := by
  apply closeTree state2434 [] cert2434
  · simp
  · decide
def state2473 := stateFrom [10, 1, 2, 0] 3238002956 12585986
def cert2473 : SearchTree := .node [(9, .node []), (12, .node []), (13, .node [])]
theorem tree2473 : Closed state2473 := by
  apply closeTree state2473 [] cert2473
  · simp
  · decide
end E34C.Sorted16x2
