import Sorted33Compact10Bundle

namespace E34C.Sorted33
set_option maxRecDepth 10000
def state7220 := stateFrom [24, 7, 1, 0] 4437574722 84083328
def cert7220 : SearchTree := .node [(13, .node [(18, .node [(22, .node [])])]), (18, .node []), (30, .node [])]
theorem tree7220 : Closed state7220 := by
  apply closeTree state7220 [] cert7220
  · simp
  · decide
def state7259 := stateFrom [27, 31, 19, 25, 7, 1, 0] 4448064066 3860652444
def cert7259 : SearchTree := .node [(3, .node []), (15, .node [])]
theorem tree7259 : Closed state7259 := by
  apply closeTree state7259 [] cert7259
  · simp
  · decide
def state7260 := stateFrom [31, 19, 25, 7, 1, 0] 4448064066 3322724748
def cert7260 : SearchTree := .node [(9, .node [(3, .node []), (15, .node [])]), (12, .node [(3, .node [])]), (21, .node [(15, .node [])]), (27, .hole 0)]
theorem tree7260 : Closed state7260 := by
  apply closeTree state7260 [state7259] cert7260
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree7259
  · decide
def state7261 := stateFrom [19, 25, 7, 1, 0] 4448064066 101499264
def cert7261 : SearchTree := .node [(31, .hole 0)]
theorem tree7261 : Closed state7261 := by
  apply closeTree state7261 [state7260] cert7261
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree7260
  · decide
def state7268 := stateFrom [25, 7, 1, 0] 4445962818 100958592
def cert7268 : SearchTree := .node [(8, .node []), (16, .node []), (19, .hole 0), (26, .node []), (31, .node [])]
theorem tree7268 : Closed state7268 := by
  apply closeTree state7268 [state7261] cert7268
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree7261
  · decide
def state7286 := stateFrom [26, 7, 1, 0] 4462739778 67649664
def cert7286 : SearchTree := .node [(15, .node [])]
theorem tree7286 : Closed state7286 := by
  apply closeTree state7286 [] cert7286
  · simp
  · decide
def state7346 := stateFrom [18, 28, 7, 1, 0] 4441771074 338137248
def cert7346 : SearchTree := .node [(29, .node [(32, .node [(21, .node [])])])]
theorem tree7346 : Closed state7346 := by
  apply closeTree state7346 [] cert7346
  · simp
  · decide
def state7351 := stateFrom [22, 28, 7, 1, 0] 4429480002 341842080
def cert7351 : SearchTree := .node []
theorem tree7351 : Closed state7351 := by
  apply closeTree state7351 [] cert7351
  · simp
  · decide
def state7354 := stateFrom [24, 28, 7, 1, 0] 4966252626 362813088
def cert7354 : SearchTree := .node []
theorem tree7354 : Closed state7354 := by
  apply closeTree state7354 [] cert7354
  · simp
  · decide
def state7356 := stateFrom [25, 28, 7, 1, 0] 5503221834 387978144
def cert7356 : SearchTree := .node []
theorem tree7356 : Closed state7356 := by
  apply closeTree state7356 [] cert7356
  · simp
  · decide
def state7359 := stateFrom [29, 28, 7, 1, 0] 4433381442 874516656
def cert7359 : SearchTree := .node []
theorem tree7359 : Closed state7359 := by
  apply closeTree state7359 [] cert7359
  · simp
  · decide
def state7360 := stateFrom [30, 28, 7, 1, 0] 6585058374 1948258488
def cert7360 : SearchTree := .node []
theorem tree7360 : Closed state7360 := by
  apply closeTree state7360 [] cert7360
  · simp
  · decide
def state7361 := stateFrom [28, 7, 1, 0] 4429185090 337645728
def cert7361 : SearchTree := .node [(3, .node []), (8, .node []), (10, .node []), (11, .node []), (13, .node []), (15, .node []), (17, .node [(18, .node [])]), (18, .hole 0), (22, .hole 1), (24, .hole 2), (25, .hole 3), (29, .hole 4), (30, .hole 5)]
theorem tree7361 : Closed state7361 := by
  apply closeTree state7361 [state7346, state7351, state7354, state7356, state7359, state7360] cert7361
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree7346
    · exact tree7351
    · exact tree7354
    · exact tree7356
    · exact tree7359
    · exact tree7360
  · decide
def state7403 := stateFrom [32, 13, 12, 29, 7, 1, 0] 4697817186 3866655132
def cert7403 : SearchTree := .node [(31, .node [])]
theorem tree7403 : Closed state7403 := by
  apply closeTree state7403 [] cert7403
  · simp
  · decide
def state7404 := stateFrom [13, 12, 29, 7, 1, 0] 4697817186 611334288
def cert7404 : SearchTree := .node [(5, .node [(22, .node [])]), (16, .node [(15, .node []), (22, .node [])]), (27, .node [(22, .node [])]), (32, .hole 0)]
theorem tree7404 : Closed state7404 := by
  apply closeTree state7404 [state7403] cert7404
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree7403
  · decide
def state7408 := stateFrom [12, 29, 7, 1, 0] 4697817186 610277520
def cert7408 : SearchTree := .node [(13, .hole 0)]
theorem tree7408 : Closed state7408 := by
  apply closeTree state7408 [state7404] cert7408
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree7404
  · decide
def state7453 := stateFrom [32, 24, 23, 29, 7, 1, 0] 4697817186 3888123804
def cert7453 : SearchTree := .node [(31, .node [])]
theorem tree7453 : Closed state7453 := by
  apply closeTree state7453 [] cert7453
  · simp
  · decide
def state7454 := stateFrom [24, 23, 29, 7, 1, 0] 4697817186 633343632
def cert7454 : SearchTree := .node [(5, .node [(11, .node [])]), (16, .node [(11, .node [])]), (27, .node [(11, .node []), (26, .node [])]), (32, .hole 0)]
theorem tree7454 : Closed state7454 := by
  apply closeTree state7454 [state7453] cert7454
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree7453
  · decide
def state7456 := stateFrom [23, 29, 7, 1, 0] 4697817186 616565904
def cert7456 : SearchTree := .node [(24, .hole 0)]
theorem tree7456 : Closed state7456 := by
  apply closeTree state7456 [state7454] cert7456
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree7454
  · decide
def state7461 := stateFrom [29, 7, 1, 0] 4697620578 608176272
def cert7461 : SearchTree := .node [(8, .node []), (12, .hole 0), (13, .node []), (17, .node []), (23, .hole 1), (24, .node []), (30, .node [])]
theorem tree7461 : Closed state7461 := by
  apply closeTree state7461 [state7408, state7456] cert7461
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree7408
    · exact tree7456
  · decide
def state7487 := stateFrom [30, 7, 1, 0] 4966056018 1149240456
def cert7487 : SearchTree := .node [(3, .node [])]
theorem tree7487 : Closed state7487 := by
  apply closeTree state7487 [] cert7487
  · simp
  · decide
def state7517 := stateFrom [31, 7, 1, 0] 5502926922 2231370372
def cert7517 : SearchTree := .node [(8, .node []), (10, .node []), (13, .node []), (19, .node []), (25, .node [])]
theorem tree7517 : Closed state7517 := by
  apply closeTree state7517 [] cert7517
  · simp
  · decide
def state7518 := stateFrom [7, 1, 0] 4429185090 67108992
def cert7518 : SearchTree := .node [(9, .node [(3, .node []), (10, .node []), (15, .node [])]), (10, .hole 0), (11, .hole 1), (12, .hole 2), (14, .node [(8, .node []), (15, .node []), (17, .node [])]), (15, .hole 3), (16, .hole 4), (18, .hole 5), (19, .hole 6), (20, .hole 7), (21, .hole 8), (22, .hole 9), (23, .hole 10), (24, .hole 11), (25, .hole 12), (26, .hole 13), (28, .hole 14), (29, .hole 15), (30, .hole 16), (31, .hole 17)]
theorem tree7518 : Closed state7518 := by
  apply closeTree state7518 [state6750, state6801, state6863, state6921, state6943, state7039, state7061, state7110, state7146, state7177, state7194, state7220, state7268, state7286, state7361, state7461, state7487, state7517] cert7518
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree6750
    · exact tree6801
    · exact tree6863
    · exact tree6921
    · exact tree6943
    · exact tree7039
    · exact tree7061
    · exact tree7110
    · exact tree7146
    · exact tree7177
    · exact tree7194
    · exact tree7220
    · exact tree7268
    · exact tree7286
    · exact tree7361
    · exact tree7461
    · exact tree7487
    · exact tree7517
  · decide
def state7598 := stateFrom [12, 8, 1, 0] 4366272642 572526864
def cert7598 : SearchTree := .node [(5, .node []), (9, .node []), (10, .node []), (15, .node []), (19, .node []), (30, .node [])]
theorem tree7598 : Closed state7598 := by
  apply closeTree state7598 [] cert7598
  · simp
  · decide
def state7643 := stateFrom [13, 8, 1, 0] 4364177538 303046944
def cert7643 : SearchTree := .node [(9, .node []), (14, .node [(20, .node [])]), (15, .node []), (20, .node []), (25, .node [])]
theorem tree7643 : Closed state7643 := by
  apply closeTree state7643 [] cert7643
  · simp
  · decide
def state7671 := stateFrom [14, 8, 1, 0] 4363133058 168313152
def cert7671 : SearchTree := .node [(9, .node []), (15, .node [])]
theorem tree7671 : Closed state7671 := by
  apply closeTree state7671 [] cert7671
  · simp
  · decide
def state7723 := stateFrom [16, 8, 1, 0] 4362371202 33751296
def cert7723 : SearchTree := .node [(9, .node [(23, .node [])]), (12, .node []), (17, .node []), (23, .node []), (30, .node []), (31, .node [])]
theorem tree7723 : Closed state7723 := by
  apply closeTree state7723 [] cert7723
  · simp
  · decide
def state7766 := stateFrom [25, 18, 8, 1, 0] 4362272898 59016960
def cert7766 : SearchTree := .node []
theorem tree7766 : Closed state7766 := by
  apply closeTree state7766 [] cert7766
  · simp
  · decide
def state7769 := stateFrom [18, 8, 1, 0] 4362272898 42239232
def cert7769 : SearchTree := .node [(19, .node []), (24, .node [(25, .node [(6, .node [(5, .node []), (13, .node [])]), (16, .node [(10, .node [])])])]), (25, .hole 0)]
theorem tree7769 : Closed state7769 := by
  apply closeTree state7769 [state7766] cert7769
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree7766
  · decide
def state7800 := stateFrom [19, 8, 1, 0] 4362371202 38291712
def cert7800 : SearchTree := .node [(9, .node []), (12, .node []), (20, .node []), (23, .node [])]
theorem tree7800 : Closed state7800 := by
  apply closeTree state7800 [] cert7800
  · simp
  · decide
end E34C.Sorted33

namespace E34C.Sorted33
set_option maxRecDepth 10000
def state7834 := stateFrom [20, 8, 1, 0] 4362616962 36712704
def cert7834 : SearchTree := .node [(6, .node []), (9, .node []), (13, .node []), (22, .node [])]
theorem tree7834 : Closed state7834 := by
  apply closeTree state7834 [] cert7834
  · simp
  · decide
def state7880 := stateFrom [22, 8, 1, 0] 4364177538 38291712
def cert7880 : SearchTree := .node [(9, .node [(15, .node [(26, .node [])]), (29, .node [])]), (10, .node []), (15, .node []), (20, .node []), (29, .node [])]
theorem tree7880 : Closed state7880 := by
  apply closeTree state7880 [] cert7880
  · simp
  · decide
def state7902 := stateFrom [23, 8, 1, 0] 4366272642 42239232
def cert7902 : SearchTree := .node [(9, .node []), (19, .node []), (24, .node []), (30, .node [])]
theorem tree7902 : Closed state7902 := by
  apply closeTree state7902 [] cert7902
  · simp
  · decide
def state7928 := stateFrom [24, 8, 1, 0] 4370465922 50529024
def cert7928 : SearchTree := .node [(9, .node []), (18, .node []), (31, .node [])]
theorem tree7928 : Closed state7928 := by
  apply closeTree state7928 [] cert7928
  · simp
  · decide
def state7954 := stateFrom [25, 8, 1, 0] 4378854018 33751296
def cert7954 : SearchTree := .node [(15, .node []), (18, .node [])]
theorem tree7954 : Closed state7954 := by
  apply closeTree state7954 [] cert7954
  · simp
  · decide
def state8026 := stateFrom [15, 27, 8, 1, 0] 4364177538 168608064
def cert8026 : SearchTree := .node [(20, .node []), (28, .node [(12, .node [(19, .node []), (25, .node [])]), (32, .node [(19, .node [])])])]
theorem tree8026 : Closed state8026 := by
  apply closeTree state8026 [] cert8026
  · simp
  · decide
def state8049 := stateFrom [20, 27, 8, 1, 0] 4364177538 169369920
def cert8049 : SearchTree := .node []
theorem tree8049 : Closed state8049 := by
  apply closeTree state8049 [] cert8049
  · simp
  · decide
def state8052 := stateFrom [23, 27, 8, 1, 0] 4899242130 180899136
def cert8052 : SearchTree := .node []
theorem tree8052 : Closed state8052 := by
  apply closeTree state8052 [] cert8052
  · simp
  · decide
def state8055 := stateFrom [25, 27, 8, 1, 0] 6509756550 185090880
def cert8055 : SearchTree := .node []
theorem tree8055 : Closed state8055 := by
  apply closeTree state8055 [] cert8055
  · simp
  · decide
def state8057 := stateFrom [28, 27, 8, 1, 0] 4363133058 436748640
def cert8057 : SearchTree := .node []
theorem tree8057 : Closed state8057 := by
  apply closeTree state8057 [] cert8057
  · simp
  · decide
def state8058 := stateFrom [29, 27, 8, 1, 0] 6511661190 973619568
def cert8058 : SearchTree := .node []
theorem tree8058 : Closed state8058 := by
  apply closeTree state8058 [] cert8058
  · simp
  · decide
def state8059 := stateFrom [31, 27, 8, 1, 0] 4907336850 3389538636
def cert8059 : SearchTree := .node []
theorem tree8059 : Closed state8059 := by
  apply closeTree state8059 [] cert8059
  · simp
  · decide
def state8060 := stateFrom [27, 8, 1, 0] 4362076290 168313152
def cert8060 : SearchTree := .node [(5, .node []), (6, .node []), (9, .node []), (10, .node []), (12, .node []), (15, .hole 0), (17, .node [(18, .node [])]), (18, .node []), (20, .hole 1), (23, .hole 2), (25, .hole 3), (28, .hole 4), (29, .hole 5), (31, .hole 6)]
theorem tree8060 : Closed state8060 := by
  apply closeTree state8060 [state8026, state8049, state8052, state8055, state8057, state8058, state8059] cert8060
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree8026
    · exact tree8049
    · exact tree8052
    · exact tree8055
    · exact tree8057
    · exact tree8058
    · exact tree8059
  · decide
def state8083 := stateFrom [28, 8, 1, 0] 4496294082 303046944
def cert8083 : SearchTree := .node [(9, .node []), (22, .node []), (29, .node [])]
theorem tree8083 : Closed state8083 := by
  apply closeTree state8083 [] cert8083
  · simp
  · decide
def state8109 := stateFrom [29, 8, 1, 0] 4630511778 572526864
def cert8109 : SearchTree := .node [(3, .node []), (9, .node [])]
theorem tree8109 : Closed state8109 := by
  apply closeTree state8109 [] cert8109
  · simp
  · decide
def state8139 := stateFrom [30, 8, 1, 0] 4898947218 1111492872
def cert8139 : SearchTree := .node [(9, .node []), (12, .node []), (23, .node []), (31, .node [])]
theorem tree8139 : Closed state8139 := by
  apply closeTree state8139 [] cert8139
  · simp
  · decide
def state8172 := stateFrom [31, 8, 1, 0] 5435818122 2189427972
def cert8172 : SearchTree := .node [(5, .node []), (11, .node []), (15, .node []), (24, .node []), (28, .node [])]
theorem tree8172 : Closed state8172 := by
  apply closeTree state8172 [] cert8172
  · simp
  · decide
def state8173 := stateFrom [8, 1, 0] 4362076290 33554688
def cert8173 : SearchTree := .node [(10, .node [(3, .node []), (17, .node []), (19, .node [])]), (11, .node [(9, .node []), (18, .node []), (31, .node [])]), (12, .hole 0), (13, .hole 1), (14, .hole 2), (16, .hole 3), (18, .hole 4), (19, .hole 5), (20, .hole 6), (22, .hole 7), (23, .hole 8), (24, .hole 9), (25, .hole 10), (27, .hole 11), (28, .hole 12), (29, .hole 13), (30, .hole 14), (31, .hole 15)]
theorem tree8173 : Closed state8173 := by
  apply closeTree state8173 [state7598, state7643, state7671, state7723, state7769, state7800, state7834, state7880, state7902, state7928, state7954, state8060, state8083, state8109, state8139, state8172] cert8173
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree7598
    · exact tree7643
    · exact tree7671
    · exact tree7723
    · exact tree7769
    · exact tree7800
    · exact tree7834
    · exact tree7880
    · exact tree7902
    · exact tree7928
    · exact tree7954
    · exact tree8060
    · exact tree8083
    · exact tree8109
    · exact tree8139
    · exact tree8172
  · decide
def state8247 := stateFrom [13, 9, 1, 0] 4330623234 554705424
def cert8247 : SearchTree := .node [(10, .node []), (11, .node []), (14, .node []), (30, .node [])]
theorem tree8247 : Closed state8247 := by
  apply closeTree state8247 [] cert8247
  · simp
  · decide
def state8277 := stateFrom [14, 9, 1, 0] 4329578754 285753888
def cert8277 : SearchTree := .node [(10, .node []), (15, .node [(22, .node [])]), (22, .node []), (30, .node [])]
theorem tree8277 : Closed state8277 := by
  apply closeTree state8277 [] cert8277
  · simp
  · decide
def state8311 := stateFrom [15, 9, 1, 0] 4329062658 151290432
def cert8311 : SearchTree := .node [(10, .node []), (16, .node [(23, .node [])]), (22, .node []), (23, .node []), (28, .node []), (29, .node [])]
theorem tree8311 : Closed state8311 := by
  apply closeTree state8311 [] cert8311
  · simp
  · decide
def state8350 := stateFrom [16, 9, 1, 0] 4328816898 84083328
def cert8350 : SearchTree := .node [(10, .node []), (17, .node []), (24, .node []), (27, .node [])]
theorem tree8350 : Closed state8350 := by
  apply closeTree state8350 [] cert8350
  · simp
  · decide
def state8402 := stateFrom [18, 9, 1, 0] 4328718594 17072640
def cert8402 : SearchTree := .node [(10, .node [(11, .node [])]), (11, .node []), (13, .node []), (14, .node []), (19, .node []), (22, .node []), (30, .node [])]
theorem tree8402 : Closed state8402 := by
  apply closeTree state8402 [] cert8402
  · simp
  · decide
def state8426 := stateFrom [19, 9, 1, 0] 4328816898 25708032
def cert8426 : SearchTree := .node [(17, .node []), (24, .node []), (27, .node [])]
theorem tree8426 : Closed state8426 := by
  apply closeTree state8426 [] cert8426
  · simp
  · decide
def state8450 := stateFrom [20, 9, 1, 0] 4329062658 22030848
def cert8450 : SearchTree := .node [(6, .node []), (12, .node []), (17, .node []), (23, .node []), (28, .node [])]
theorem tree8450 : Closed state8450 := by
  apply closeTree state8450 [] cert8450
  · simp
  · decide
def state8498 := stateFrom [28, 21, 9, 1, 0] 4397228418 421532256
def cert8498 : SearchTree := .node []
theorem tree8498 : Closed state8498 := by
  apply closeTree state8498 [] cert8498
  · simp
  · decide
def state8499 := stateFrom [29, 21, 9, 1, 0] 4329578754 824185392
def cert8499 : SearchTree := .node []
theorem tree8499 : Closed state8499 := by
  apply closeTree state8499 [] cert8499
  · simp
  · decide
end E34C.Sorted33
