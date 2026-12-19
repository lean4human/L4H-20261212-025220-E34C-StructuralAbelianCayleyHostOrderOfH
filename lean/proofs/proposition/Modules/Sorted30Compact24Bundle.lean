import Sorted30Compact22Bundle

namespace E34C.Sorted30
set_option maxRecDepth 10000
def state17294 := stateFrom [12, 2, 5, 0] 176160936 269751300
def cert17294 : SearchTree := .node [(9, .node []), (15, .node []), (17, .node [])]
theorem tree17294 : Closed state17294 := by
  apply closeTree state17294 [] cert17294
  · simp
  · decide
def state17307 := stateFrom [13, 2, 5, 0] 171966760 269101060
def cert17307 : SearchTree := .node [(18, .node []), (29, .node [])]
theorem tree17307 : Closed state17307 := by
  apply closeTree state17307 [] cert17307
  · simp
  · decide
def state17323 := stateFrom [14, 2, 5, 0] 169869864 268783620
def cert17323 : SearchTree := .node [(11, .node []), (17, .node []), (23, .node []), (29, .node [])]
theorem tree17323 : Closed state17323 := by
  apply closeTree state17323 [] cert17323
  · simp
  · decide
def state17352 := stateFrom [15, 2, 5, 0] 168821800 268607492
def cert17352 : SearchTree := .node [(7, .node [(12, .node [])]), (12, .node []), (22, .node [])]
theorem tree17352 : Closed state17352 := by
  apply closeTree state17352 [] cert17352
  · simp
  · decide
def state17373 := stateFrom [16, 2, 5, 0] 168298536 268517380
def cert17373 : SearchTree := .node [(13, .node []), (21, .node [])]
theorem tree17373 : Closed state17373 := by
  apply closeTree state17373 [] cert17373
  · simp
  · decide
def state17397 := stateFrom [17, 2, 5, 0] 168038440 268607492
def cert17397 : SearchTree := .node [(7, .node []), (14, .node []), (20, .node []), (22, .node []), (29, .node [])]
theorem tree17397 : Closed state17397 := by
  apply closeTree state17397 [] cert17397
  · simp
  · decide
def state17412 := stateFrom [18, 2, 5, 0] 167911464 268783620
def cert17412 : SearchTree := .node [(15, .node [])]
theorem tree17412 : Closed state17412 := by
  apply closeTree state17412 [] cert17412
  · simp
  · decide
def state17426 := stateFrom [19, 2, 5, 0] 167854120 269101060
def cert17426 : SearchTree := .node [(24, .node [])]
theorem tree17426 : Closed state17426 := by
  apply closeTree state17426 [] cert17426
  · simp
  · decide
def state17455 := stateFrom [20, 2, 5, 0] 167804968 269751300
def cert17455 : SearchTree := .node [(7, .node []), (11, .node []), (17, .node []), (23, .node []), (26, .node []), (29, .node [])]
theorem tree17455 : Closed state17455 := by
  apply closeTree state17455 [] cert17455
  · simp
  · decide
def state17485 := stateFrom [21, 2, 5, 0] 167854120 271059460
def cert17485 : SearchTree := .node [(7, .node []), (18, .node []), (24, .node [(29, .node [(22, .node [])])]), (29, .node [])]
theorem tree17485 : Closed state17485 := by
  apply closeTree state17485 [] cert17485
  · simp
  · decide
def state17503 := stateFrom [22, 2, 5, 0] 167911464 273679620
def cert17503 : SearchTree := .node [(7, .node []), (15, .node []), (19, .node [])]
theorem tree17503 : Closed state17503 := by
  apply closeTree state17503 [] cert17503
  · simp
  · decide
def state17517 := stateFrom [23, 2, 5, 0] 168038440 278921860
def cert17517 : SearchTree := .node [(20, .node [])]
theorem tree17517 : Closed state17517 := by
  apply closeTree state17517 [] cert17517
  · simp
  · decide
def state17546 := stateFrom [24, 2, 5, 0] 168298536 289407300
def cert17546 : SearchTree := .node [(13, .node [(29, .node [(11, .node [(22, .node [])])])]), (21, .node []), (29, .node [])]
theorem tree17546 : Closed state17546 := by
  apply closeTree state17546 [] cert17546
  · simp
  · decide
def state17561 := stateFrom [26, 2, 5, 0] 169869864 352321620
def cert17561 : SearchTree := .node [(11, .node []), (17, .node []), (23, .node []), (29, .node [])]
theorem tree17561 : Closed state17561 := by
  apply closeTree state17561 [] cert17561
  · simp
  · decide
def state17572 := stateFrom [28, 2, 5, 0] 176160936 335544340
def cert17572 : SearchTree := .node []
theorem tree17572 : Closed state17572 := by
  apply closeTree state17572 [] cert17572
  · simp
  · decide
def state17573 := stateFrom [2, 5, 0] 167772200 268435460
def cert17573 : SearchTree := .node [(4, .node [(7, .node []), (9, .node [])]), (6, .node [(7, .node []), (9, .node [])]), (8, .hole 0), (9, .node [(6, .node [])]), (10, .hole 1), (11, .hole 2), (12, .hole 3), (13, .hole 4), (14, .hole 5), (15, .hole 6), (16, .hole 7), (17, .hole 8), (18, .hole 9), (19, .hole 10), (20, .hole 11), (21, .hole 12), (22, .hole 13), (23, .hole 14), (24, .hole 15), (26, .hole 16), (28, .hole 17)]
theorem tree17573 : Closed state17573 := by
  apply closeTree state17573 [state17199, state17266, state17277, state17294, state17307, state17323, state17352, state17373, state17397, state17412, state17426, state17455, state17485, state17503, state17517, state17546, state17561, state17572] cert17573
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree17199
    · exact tree17266
    · exact tree17277
    · exact tree17294
    · exact tree17307
    · exact tree17323
    · exact tree17352
    · exact tree17373
    · exact tree17397
    · exact tree17412
    · exact tree17426
    · exact tree17455
    · exact tree17485
    · exact tree17503
    · exact tree17517
    · exact tree17546
    · exact tree17561
    · exact tree17572
  · decide
def state17653 := stateFrom [7, 3, 5, 0] 301989924 209715352
def cert17653 : SearchTree := .node [(1, .node []), (8, .node [(9, .node [])]), (9, .node []), (12, .node []), (20, .node [])]
theorem tree17653 : Closed state17653 := by
  apply closeTree state17653 [] cert17653
  · simp
  · decide
def state17712 := stateFrom [10, 3, 5, 0] 301989924 143656072
def cert17712 : SearchTree := .node [(1, .node []), (8, .node [(9, .node [])]), (9, .node []), (12, .node []), (15, .node []), (18, .node []), (24, .node [])]
theorem tree17712 : Closed state17712 := by
  apply closeTree state17712 [] cert17712
  · simp
  · decide
def state17751 := stateFrom [12, 3, 5, 0] 310378660 136581640
def cert17751 : SearchTree := .node [(14, .node []), (17, .node []), (26, .node [])]
theorem tree17751 : Closed state17751 := by
  apply closeTree state17751 [] cert17751
  · simp
  · decide
def state17768 := stateFrom [13, 3, 5, 0] 306184484 135406600
def cert17768 : SearchTree := .node [(11, .node []), (15, .node []), (18, .node [])]
theorem tree17768 : Closed state17768 := by
  apply closeTree state17768 [] cert17768
  · simp
  · decide
def state17787 := stateFrom [14, 3, 5, 0] 304087588 134825992
def cert17787 : SearchTree := .node [(12, .node [])]
theorem tree17787 : Closed state17787 := by
  apply closeTree state17787 [] cert17787
  · simp
  · decide
def state17820 := stateFrom [15, 3, 5, 0] 303039524 134516744
def cert17820 : SearchTree := .node [(8, .node [(13, .node [])]), (13, .node []), (23, .node [])]
theorem tree17820 : Closed state17820 := by
  apply closeTree state17820 [] cert17820
  · simp
  · decide
def state17835 := stateFrom [16, 3, 5, 0] 302516260 134438920
def cert17835 : SearchTree := .node [(14, .node []), (27, .node [])]
theorem tree17835 : Closed state17835 := by
  apply closeTree state17835 [] cert17835
  · simp
  · decide
def state17848 := stateFrom [17, 3, 5, 0] 302256164 134438920
def cert17848 : SearchTree := .node [(15, .node [])]
theorem tree17848 : Closed state17848 := by
  apply closeTree state17848 [] cert17848
  · simp
  · decide
def state17876 := stateFrom [18, 3, 5, 0] 302129188 134516744
def cert17876 : SearchTree := .node [(1, .node []), (8, .node []), (16, .node []), (20, .node []), (23, .node [])]
theorem tree17876 : Closed state17876 := by
  apply closeTree state17876 [] cert17876
  · simp
  · decide
def state17903 := stateFrom [20, 3, 5, 0] 302022692 135406600
def cert17903 : SearchTree := .node [(8, .node []), (18, .node []), (22, .node [])]
theorem tree17903 : Closed state17903 := by
  apply closeTree state17903 [] cert17903
  · simp
  · decide
def state17915 := stateFrom [21, 3, 5, 0] 302071844 136581640
def cert17915 : SearchTree := .node [(26, .node [])]
theorem tree17915 : Closed state17915 := by
  apply closeTree state17915 [] cert17915
  · simp
  · decide
def state17932 := stateFrom [22, 3, 5, 0] 302129188 138938632
def cert17932 : SearchTree := .node [(20, .node [])]
theorem tree17932 : Closed state17932 := by
  apply closeTree state17932 [] cert17932
  · simp
  · decide
def state17951 := stateFrom [23, 3, 5, 0] 302256164 143656072
def cert17951 : SearchTree := .node [(8, .node []), (15, .node []), (21, .node [])]
theorem tree17951 : Closed state17951 := by
  apply closeTree state17951 [] cert17951
  · simp
  · decide
def state17964 := stateFrom [24, 3, 5, 0] 302516260 153092680
def cert17964 : SearchTree := .node [(22, .node [])]
theorem tree17964 : Closed state17964 := by
  apply closeTree state17964 [] cert17964
  · simp
  · decide
end E34C.Sorted30

namespace E34C.Sorted30
set_option maxRecDepth 10000
def state17997 := stateFrom [26, 3, 5, 0] 304087588 209715352
def cert17997 : SearchTree := .node [(1, .node []), (12, .node [(17, .node [(16, .node [])])]), (17, .node []), (24, .node [])]
theorem tree17997 : Closed state17997 := by
  apply closeTree state17997 [] cert17997
  · simp
  · decide
def state18034 := stateFrom [29, 3, 5, 0] 318767204 738197530
def cert18034 : SearchTree := .node [(1, .node []), (27, .node [])]
theorem tree18034 : Closed state18034 := by
  apply closeTree state18034 [] cert18034
  · simp
  · decide
def state18035 := stateFrom [3, 5, 0] 301989924 134217736
def cert18035 : SearchTree := .node [(6, .node [(8, .node []), (11, .node [])]), (7, .hole 0), (9, .node [(8, .node [])]), (10, .hole 1), (11, .node [(9, .node [])]), (12, .hole 2), (13, .hole 3), (14, .hole 4), (15, .hole 5), (16, .hole 6), (17, .hole 7), (18, .hole 8), (20, .hole 9), (21, .hole 10), (22, .hole 11), (23, .hole 12), (24, .hole 13), (26, .hole 14), (27, .node []), (29, .hole 15)]
theorem tree18035 : Closed state18035 := by
  apply closeTree state18035 [state17653, state17712, state17751, state17768, state17787, state17820, state17835, state17848, state17876, state17903, state17915, state17932, state17951, state17964, state17997, state18034] cert18035
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree17653
    · exact tree17712
    · exact tree17751
    · exact tree17768
    · exact tree17787
    · exact tree17820
    · exact tree17835
    · exact tree17848
    · exact tree17876
    · exact tree17903
    · exact tree17915
    · exact tree17932
    · exact tree17951
    · exact tree17964
    · exact tree17997
    · exact tree18034
  · decide
def state18125 := stateFrom [8, 4, 5, 0] 704643114 71303440
def cert18125 : SearchTree := .node [(7, .node []), (9, .node [])]
theorem tree18125 : Closed state18125 := by
  apply closeTree state18125 [] cert18125
  · simp
  · decide
def state18169 := stateFrom [10, 4, 5, 0] 570425378 84935760
def cert18169 : SearchTree := .node [(3, .node []), (7, .node []), (9, .node []), (11, .node []), (15, .node []), (19, .node []), (22, .node [])]
theorem tree18169 : Closed state18169 := by
  apply closeTree state18169 [] cert18169
  · simp
  · decide
def state18190 := stateFrom [11, 4, 5, 0] 587202658 76023952
def cert18190 : SearchTree := .node [(9, .node []), (16, .node [])]
theorem tree18190 : Closed state18190 := by
  apply closeTree state18190 [] cert18190
  · simp
  · decide
def state18203 := stateFrom [12, 4, 5, 0] 578814114 71569680
def cert18203 : SearchTree := .node [(11, .node [])]
theorem tree18203 : Closed state18203 := by
  apply closeTree state18203 [] cert18203
  · simp
  · decide
def state18231 := stateFrom [14, 4, 5, 0] 572523042 68240400
def cert18231 : SearchTree := .node [(13, .node []), (15, .node []), (19, .node [])]
theorem tree18231 : Closed state18231 := by
  apply closeTree state18231 [] cert18231
  · simp
  · decide
def state18258 := stateFrom [15, 4, 5, 0] 571474978 67667984
def cert18258 : SearchTree := .node [(9, .node [(14, .node [])]), (14, .node []), (24, .node [])]
theorem tree18258 : Closed state18258 := by
  apply closeTree state18258 [] cert18258
  · simp
  · decide
def state18269 := stateFrom [16, 4, 5, 0] 570951714 67457040
def cert18269 : SearchTree := .node [(15, .node [])]
theorem tree18269 : Closed state18269 := by
  apply closeTree state18269 [] cert18269
  · simp
  · decide
def state18294 := stateFrom [17, 4, 5, 0] 570691618 67248144
def cert18294 : SearchTree := .node [(16, .node [(22, .node [(24, .node [])])]), (22, .node []), (28, .node [])]
theorem tree18294 : Closed state18294 := by
  apply closeTree state18294 [] cert18294
  · simp
  · decide
def state18309 := stateFrom [18, 4, 5, 0] 570564642 67457040
def cert18309 : SearchTree := .node [(19, .node []), (26, .node [])]
theorem tree18309 : Closed state18309 := by
  apply closeTree state18309 [] cert18309
  · simp
  · decide
def state18337 := stateFrom [19, 4, 5, 0] 570507298 67667984
def cert18337 : SearchTree := .node [(3, .node []), (9, .node []), (18, .node []), (20, .node []), (24, .node [])]
theorem tree18337 : Closed state18337 := by
  apply closeTree state18337 [] cert18337
  · simp
  · decide
def state18363 := stateFrom [20, 4, 5, 0] 570458146 68240400
def cert18363 : SearchTree := .node [(9, .node []), (19, .node []), (21, .node [])]
theorem tree18363 : Closed state18363 := by
  apply closeTree state18363 [] cert18363
  · simp
  · decide
def state18380 := stateFrom [21, 4, 5, 0] 570507298 69345808
def cert18380 : SearchTree := .node [(20, .node [])]
theorem tree18380 : Closed state18380 := by
  apply closeTree state18380 [] cert18380
  · simp
  · decide
def state18401 := stateFrom [22, 4, 5, 0] 570564642 71569680
def cert18401 : SearchTree := .node [(9, .node []), (21, .node []), (28, .node [])]
theorem tree18401 : Closed state18401 := by
  apply closeTree state18401 [] cert18401
  · simp
  · decide
def state18422 := stateFrom [23, 4, 5, 0] 570691618 76023952
def cert18422 : SearchTree := .node [(22, .node [(28, .node [(12, .node [])])]), (28, .node [])]
theorem tree18422 : Closed state18422 := by
  apply closeTree state18422 [] cert18422
  · simp
  · decide
def state18438 := stateFrom [24, 4, 5, 0] 570951714 84935760
def cert18438 : SearchTree := .node [(9, .node []), (15, .node []), (23, .node [])]
theorem tree18438 : Closed state18438 := by
  apply closeTree state18438 [] cert18438
  · simp
  · decide
def state18449 := stateFrom [26, 4, 5, 0] 572523042 71303440
def cert18449 : SearchTree := .node []
theorem tree18449 : Closed state18449 := by
  apply closeTree state18449 [] cert18449
  · simp
  · decide
def state18467 := stateFrom [27, 4, 5, 0] 574619938 209715352
def cert18467 : SearchTree := .node [(3, .node []), (26, .node [])]
theorem tree18467 : Closed state18467 := by
  apply closeTree state18467 [] cert18467
  · simp
  · decide
def state18488 := stateFrom [28, 4, 5, 0] 578814114 352321620
def cert18488 : SearchTree := .node [(3, .node []), (16, .node []), (27, .node [])]
theorem tree18488 : Closed state18488 := by
  apply closeTree state18488 [] cert18488
  · simp
  · decide
def state18489 := stateFrom [4, 5, 0] 570425378 67108880
def cert18489 : SearchTree := .node [(6, .node [(7, .node []), (9, .node []), (11, .node []), (20, .node [])]), (7, .node [(9, .node [])]), (8, .hole 0), (10, .hole 1), (11, .hole 2), (12, .hole 3), (13, .node []), (14, .hole 4), (15, .hole 5), (16, .hole 6), (17, .hole 7), (18, .hole 8), (19, .hole 9), (20, .hole 10), (21, .hole 11), (22, .hole 12), (23, .hole 13), (24, .hole 14), (26, .hole 15), (27, .hole 16), (28, .hole 17)]
theorem tree18489 : Closed state18489 := by
  apply closeTree state18489 [state18125, state18169, state18190, state18203, state18231, state18258, state18269, state18294, state18309, state18337, state18363, state18380, state18401, state18422, state18438, state18449, state18467, state18488] cert18489
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree18125
    · exact tree18169
    · exact tree18190
    · exact tree18203
    · exact tree18231
    · exact tree18258
    · exact tree18269
    · exact tree18294
    · exact tree18309
    · exact tree18337
    · exact tree18363
    · exact tree18380
    · exact tree18401
    · exact tree18422
    · exact tree18438
    · exact tree18449
    · exact tree18467
    · exact tree18488
  · decide
def state18560 := stateFrom [9, 6, 5, 0] 637534258 153092680
def cert18560 : SearchTree := .node [(2, .node []), (8, .node []), (11, .node [])]
theorem tree18560 : Closed state18560 := by
  apply closeTree state18560 [] cert18560
  · simp
  · decide
def state18600 := stateFrom [11, 10, 6, 5, 0] 570425378 85462096
def cert18600 : SearchTree := .node []
theorem tree18600 : Closed state18600 := by
  apply closeTree state18600 [] cert18600
  · simp
  · decide
def state18608 := stateFrom [15, 10, 6, 5, 0] 572523042 84968528
def cert18608 : SearchTree := .node []
theorem tree18608 : Closed state18608 := by
  apply closeTree state18608 [] cert18608
  · simp
  · decide
def state18612 := stateFrom [21, 10, 6, 5, 0] 570984482 87115344
def cert18612 : SearchTree := .node []
theorem tree18612 : Closed state18612 := by
  apply closeTree state18612 [] cert18612
  · simp
  · decide
def state18614 := stateFrom [23, 10, 6, 5, 0] 570564642 93590736
def cert18614 : SearchTree := .node []
theorem tree18614 : Closed state18614 := by
  apply closeTree state18614 [] cert18614
  · simp
  · decide
def state18618 := stateFrom [10, 6, 5, 0] 570425378 84935760
def cert18618 : SearchTree := .node [(7, .node []), (8, .node []), (9, .node [(11, .node [(28, .node [(26, .node [])]), (29, .node [(26, .node [])])])]), (11, .hole 0), (15, .hole 1), (21, .hole 2), (23, .hole 3)]
theorem tree18618 : Closed state18618 := by
  apply closeTree state18618 [state18600, state18608, state18612, state18614] cert18618
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree18600
    · exact tree18608
    · exact tree18612
    · exact tree18614
  · decide
def state18649 := stateFrom [12, 6, 5, 0] 578814114 17043520
def cert18649 : SearchTree := .node [(11, .node []), (13, .node []), (17, .node [])]
theorem tree18649 : Closed state18649 := by
  apply closeTree state18649 [] cert18649
  · simp
  · decide
def state18660 := stateFrom [13, 6, 5, 0] 574619938 25305280
def cert18660 : SearchTree := .node [(14, .node [])]
theorem tree18660 : Closed state18660 := by
  apply closeTree state18660 [] cert18660
  · simp
  · decide
def state18674 := stateFrom [14, 6, 5, 0] 572523042 21053760
def cert18674 : SearchTree := .node [(15, .node [])]
theorem tree18674 : Closed state18674 := by
  apply closeTree state18674 [] cert18674
  · simp
  · decide
def state18700 := stateFrom [15, 6, 5, 0] 571474978 18907712
def cert18700 : SearchTree := .node [(11, .node [(16, .node [])]), (16, .node []), (26, .node [])]
theorem tree18700 : Closed state18700 := by
  apply closeTree state18700 [] cert18700
  · simp
  · decide
end E34C.Sorted30
