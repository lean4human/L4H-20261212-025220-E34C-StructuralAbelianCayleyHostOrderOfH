import Sorted8x4Compact4Bundle

namespace E34C.Sorted8x4
set_option maxRecDepth 10000
def state3852 := stateFrom [13, 5, 4, 0] 402653722 2172657952
def cert3852 : SearchTree := .node [(11, .node []), (14, .node []), (22, .node [])]
theorem tree3852 : Closed state3852 := by
  apply closeTree state3852 [] cert3852
  · simp
  · decide
def state3906 := stateFrom [15, 5, 4, 0] 301991962 2216723488
def cert3906 : SearchTree := .node [(9, .node []), (12, .node []), (19, .node [])]
theorem tree3906 : Closed state3906 := by
  apply closeTree state3906 [] cert3906
  · simp
  · decide
def state3926 := stateFrom [16, 5, 4, 0] 269488154 2149679136
def cert3926 : SearchTree := .node [(17, .node [])]
theorem tree3926 : Closed state3926 := by
  apply closeTree state3926 [] cert3926
  · simp
  · decide
def state3952 := stateFrom [17, 5, 4, 0] 276832282 2149191712
def cert3952 : SearchTree := .node [(9, .node []), (18, .node []), (21, .node [])]
theorem tree3952 : Closed state3952 := by
  apply closeTree state3952 [] cert3952
  · simp
  · decide
def state3965 := stateFrom [18, 5, 4, 0] 272646170 2156142624
def cert3965 : SearchTree := .node [(19, .node [])]
theorem tree3965 : Closed state3965 := by
  apply closeTree state3965 [] cert3965
  · simp
  · decide
def state3990 := stateFrom [19, 5, 4, 0] 270565402 2152349728
def cert3990 : SearchTree := .node [(9, .node []), (16, .node []), (23, .node []), (26, .node []), (30, .node [])]
theorem tree3990 : Closed state3990 := by
  apply closeTree state3990 [] cert3990
  · simp
  · decide
def state4037 := stateFrom [21, 20, 5, 4, 0] 268501018 2151321632
def cert4037 : SearchTree := .node [(23, .node [(2, .node []), (3, .node [(31, .node [])]), (18, .node [(14, .node [])])])]
theorem tree4037 : Closed state4037 := by
  apply closeTree state4037 [] cert4037
  · simp
  · decide
def state4050 := stateFrom [20, 5, 4, 0] 268501018 2149191712
def cert4050 : SearchTree := .node [(6, .node []), (9, .node []), (21, .hole 0), (23, .node []), (24, .node []), (29, .node [])]
theorem tree4050 : Closed state4050 := by
  apply closeTree state4050 [state4037] cert4050
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4037
  · decide
def state4095 := stateFrom [9, 21, 5, 4, 0] 270143514 2283897376
def cert4095 : SearchTree := .node []
theorem tree4095 : Closed state4095 := by
  apply closeTree state4095 [] cert4095
  · simp
  · decide
def state4103 := stateFrom [13, 21, 5, 4, 0] 285868314 2292294176
def cert4103 : SearchTree := .node []
theorem tree4103 : Closed state4103 := by
  apply closeTree state4103 [] cert4103
  · simp
  · decide
def state4135 := stateFrom [20, 21, 5, 4, 0] 269090842 2150731808
def cert4135 : SearchTree := .node [(22, .node [(2, .node [(30, .node [])]), (3, .node [(31, .node [])]), (19, .node [(15, .node [])])])]
theorem tree4135 : Closed state4135 := by
  apply closeTree state4135 [] cert4135
  · simp
  · decide
def state4139 := stateFrom [22, 21, 5, 4, 0] 269090842 2154151968
def cert4139 : SearchTree := .node []
theorem tree4139 : Closed state4139 := by
  apply closeTree state4139 [] cert4139
  · simp
  · decide
def state4144 := stateFrom [25, 21, 5, 4, 0] 270143514 2183235616
def cert4144 : SearchTree := .node []
theorem tree4144 : Closed state4144 := by
  apply closeTree state4144 [] cert4144
  · simp
  · decide
def state4147 := stateFrom [29, 21, 5, 4, 0] 285868314 2720106656
def cert4147 : SearchTree := .node []
theorem tree4147 : Closed state4147 := by
  apply closeTree state4147 [] cert4147
  · simp
  · decide
def state4150 := stateFrom [21, 5, 4, 0] 269090842 2149679136
def cert4150 : SearchTree := .node [(6, .node [(20, .node [(3, .node [(31, .node [])]), (18, .node [(14, .node [])]), (19, .node [(15, .node [])])])]), (9, .hole 0), (13, .hole 1), (20, .hole 2), (22, .hole 3), (25, .hole 4), (29, .hole 5)]
theorem tree4150 : Closed state4150 := by
  apply closeTree state4150 [state4095, state4103, state4135, state4139, state4144, state4147] cert4150
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree4095
    · exact tree4103
    · exact tree4135
    · exact tree4139
    · exact tree4144
    · exact tree4147
  · decide
def state4194 := stateFrom [21, 22, 5, 4, 0] 268763162 2154479648
def cert4194 : SearchTree := .node [(23, .node [(2, .node [(30, .node [])]), (3, .node [(31, .node [])]), (16, .node [(12, .node [])])])]
theorem tree4194 : Closed state4194 := by
  apply closeTree state4194 [] cert4194
  · simp
  · decide
def state4204 := stateFrom [22, 5, 4, 0] 268697626 2152349728
def cert4204 : SearchTree := .node [(6, .node []), (9, .node []), (21, .hole 0), (23, .node []), (26, .node [])]
theorem tree4204 : Closed state4204 := by
  apply closeTree state4204 [state4194] cert4204
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4194
  · decide
def state4253 := stateFrom [9, 23, 5, 4, 0] 273301530 2290360864
def cert4253 : SearchTree := .node []
theorem tree4253 : Closed state4253 := by
  apply closeTree state4253 [] cert4253
  · simp
  · decide
def state4261 := stateFrom [14, 23, 5, 4, 0] 403309082 2227463200
def cert4261 : SearchTree := .node []
theorem tree4261 : Closed state4261 := by
  apply closeTree state4261 [] cert4261
  · simp
  · decide
def state4291 := stateFrom [20, 23, 5, 4, 0] 269090842 2157260832
def cert4291 : SearchTree := .node [(22, .node [(2, .node [(30, .node [])]), (3, .node [(31, .node [])]), (17, .node [(13, .node [])])])]
theorem tree4291 : Closed state4291 := by
  apply closeTree state4291 [] cert4291
  · simp
  · decide
def state4295 := stateFrom [22, 23, 5, 4, 0] 269090842 2160353312
def cert4295 : SearchTree := .node []
theorem tree4295 : Closed state4295 := by
  apply closeTree state4295 [] cert4295
  · simp
  · decide
def state4301 := stateFrom [27, 23, 5, 4, 0] 273301530 2290360864
def cert4301 : SearchTree := .node []
theorem tree4301 : Closed state4301 := by
  apply closeTree state4301 [] cert4301
  · simp
  · decide
def state4305 := stateFrom [23, 5, 4, 0] 269090842 2156142624
def cert4305 : SearchTree := .node [(6, .node [(22, .node [(3, .node [(31, .node [])]), (16, .node [(12, .node [])]), (17, .node [(13, .node [])])])]), (9, .hole 0), (14, .hole 1), (20, .hole 2), (22, .hole 3), (27, .hole 4)]
theorem tree4305 : Closed state4305 := by
  apply closeTree state4305 [state4253, state4261, state4291, state4295, state4301] cert4305
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree4253
    · exact tree4261
    · exact tree4291
    · exact tree4295
    · exact tree4301
  · decide
def state4327 := stateFrom [24, 5, 4, 0] 269488154 2172657952
def cert4327 : SearchTree := .node [(6, .node []), (21, .node []), (25, .node [])]
theorem tree4327 : Closed state4327 := by
  apply closeTree state4327 [] cert4327
  · simp
  · decide
def state4349 := stateFrom [25, 5, 4, 0] 270565402 2182092832
def cert4349 : SearchTree := .node [(9, .node []), (26, .node []), (29, .node [])]
theorem tree4349 : Closed state4349 := by
  apply closeTree state4349 [] cert4349
  · simp
  · decide
def state4367 := stateFrom [26, 5, 4, 0] 272646170 2216723488
def cert4367 : SearchTree := .node [(19, .node []), (27, .node [])]
theorem tree4367 : Closed state4367 := by
  apply closeTree state4367 [] cert4367
  · simp
  · decide
def state4396 := stateFrom [27, 5, 4, 0] 276832282 2285912608
def cert4396 : SearchTree := .node [(9, .node []), (24, .node []), (31, .node [])]
theorem tree4396 : Closed state4396 := by
  apply closeTree state4396 [] cert4396
  · simp
  · decide
def state4420 := stateFrom [29, 5, 4, 0] 301991962 2701132192
def cert4420 : SearchTree := .node [(6, .node []), (19, .node []), (30, .node [])]
theorem tree4420 : Closed state4420 := by
  apply closeTree state4420 [] cert4420
  · simp
  · decide
def state4467 := stateFrom [30, 5, 4, 0] 335545370 3254782048
def cert4467 : SearchTree := .node [(2, .node [(31, .node [(10, .node [])])]), (6, .node []), (9, .node []), (31, .node [])]
theorem tree4467 : Closed state4467 := by
  apply closeTree state4467 [] cert4467
  · simp
  · decide
def state4511 := stateFrom [31, 5, 4, 0] 402653722 2214593568
def cert4511 : SearchTree := .node [(2, .node []), (6, .node []), (18, .node []), (22, .node []), (23, .node []), (29, .node [])]
theorem tree4511 : Closed state4511 := by
  apply closeTree state4511 [] cert4511
  · simp
  · decide
end E34C.Sorted8x4

namespace E34C.Sorted8x4
set_option maxRecDepth 10000
def state4512 := stateFrom [5, 4, 0] 268435482 2147483680
def cert4512 : SearchTree := .node [(7, .hole 0), (8, .hole 1), (10, .hole 2), (11, .node [(2, .node []), (9, .node []), (14, .node []), (15, .node [])]), (12, .hole 3), (13, .hole 4), (14, .node [(6, .node []), (15, .node [])]), (15, .hole 5), (16, .hole 6), (17, .hole 7), (18, .hole 8), (19, .hole 9), (20, .hole 10), (21, .hole 11), (22, .hole 12), (23, .hole 13), (24, .hole 14), (25, .hole 15), (26, .hole 16), (27, .hole 17), (29, .hole 18), (30, .hole 19), (31, .hole 20)]
theorem tree4512 : Closed state4512 := by
  apply closeTree state4512 [state3544, state3635, state3725, state3828, state3852, state3906, state3926, state3952, state3965, state3990, state4050, state4150, state4204, state4305, state4327, state4349, state4367, state4396, state4420, state4467, state4511] cert4512
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree3544
    · exact tree3635
    · exact tree3725
    · exact tree3828
    · exact tree3852
    · exact tree3906
    · exact tree3926
    · exact tree3952
    · exact tree3965
    · exact tree3990
    · exact tree4050
    · exact tree4150
    · exact tree4204
    · exact tree4305
    · exact tree4327
    · exact tree4349
    · exact tree4367
    · exact tree4396
    · exact tree4420
    · exact tree4467
    · exact tree4511
  · decide
def state4541 := stateFrom [31, 28, 10, 9, 8, 6, 4, 0] 805306526 3488677728
def cert4541 : SearchTree := .node []
theorem tree4541 : Closed state4541 := by
  apply closeTree state4541 [] cert4541
  · simp
  · decide
def state4542 := stateFrom [28, 10, 9, 8, 6, 4, 0] 805306526 3452991328
def cert4542 : SearchTree := .node [(24, .node [(30, .node [(27, .node [])])]), (25, .node [(30, .node [(26, .node [])]), (31, .node [])]), (30, .node []), (31, .hole 0)]
theorem tree4542 : Closed state4542 := by
  apply closeTree state4542 [state4541] cert4542
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4541
  · decide
def state4556 := stateFrom [31, 29, 10, 9, 8, 6, 4, 0] 805306526 3488677728
def cert4556 : SearchTree := .node []
theorem tree4556 : Closed state4556 := by
  apply closeTree state4556 [] cert4556
  · simp
  · decide
def state4557 := stateFrom [29, 10, 9, 8, 6, 4, 0] 805306526 3484467040
def cert4557 : SearchTree := .node [(25, .node [(30, .node []), (31, .node [(24, .node [])])]), (26, .node [(31, .node [(27, .node [])])]), (30, .node []), (31, .hole 0)]
theorem tree4557 : Closed state4557 := by
  apply closeTree state4557 [state4556] cert4557
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4556
  · decide
def state4558 := stateFrom [10, 9, 8, 6, 4, 0] 805306526 3439331168
def cert4558 : SearchTree := .node [(28, .hole 0), (29, .hole 1)]
theorem tree4558 : Closed state4558 := by
  apply closeTree state4558 [state4542, state4557] cert4558
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree4542
    · exact tree4557
  · decide
def state4572 := stateFrom [9, 8, 6, 4, 0] 805306526 3372221280
def cert4572 : SearchTree := .node [(10, .hole 0), (12, .node [])]
theorem tree4572 : Closed state4572 := by
  apply closeTree state4572 [state4558] cert4572
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4558
  · decide
def state4605 := stateFrom [26, 8, 6, 4, 0] 269750292 1161839936
def cert4605 : SearchTree := .node []
theorem tree4605 : Closed state4605 := by
  apply closeTree state4605 [] cert4605
  · simp
  · decide
def state4606 := stateFrom [8, 6, 4, 0] 268435476 1090519360
def cert4606 : SearchTree := .node [(1, .node []), (9, .hole 0), (10, .node [(24, .node []), (26, .node [])]), (12, .node []), (13, .node []), (18, .node []), (24, .node []), (26, .hole 1)]
theorem tree4606 : Closed state4606 := by
  apply closeTree state4606 [state4572, state4605] cert4606
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree4572
    · exact tree4605
  · decide
def state4638 := stateFrom [30, 28, 11, 10, 9, 6, 4, 0] 2415919166 1878065088
def cert4638 : SearchTree := .node []
theorem tree4638 : Closed state4638 := by
  apply closeTree state4638 [] cert4638
  · simp
  · decide
def state4639 := stateFrom [28, 11, 10, 9, 6, 4, 0] 2415919166 1877012416
def cert4639 : SearchTree := .node [(24, .node [(30, .node [(25, .node [])])]), (27, .node [(29, .node []), (30, .node [(26, .node [])])]), (29, .node []), (30, .hole 0)]
theorem tree4639 : Closed state4639 := by
  apply closeTree state4639 [state4638] cert4639
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4638
  · decide
def state4655 := stateFrom [30, 31, 11, 10, 9, 6, 4, 0] 2415919166 1878065088
def cert4655 : SearchTree := .node []
theorem tree4655 : Closed state4655 := by
  apply closeTree state4655 [] cert4655
  · simp
  · decide
def state4656 := stateFrom [31, 11, 10, 9, 6, 4, 0] 2415919166 1852890816
def cert4656 : SearchTree := .node [(26, .node [(29, .node [(25, .node [])])]), (27, .node [(29, .node [(24, .node [])]), (30, .node [])]), (29, .node []), (30, .hole 0)]
theorem tree4656 : Closed state4656 := by
  apply closeTree state4656 [state4655] cert4656
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4655
  · decide
def state4657 := stateFrom [11, 10, 9, 6, 4, 0] 2415919166 1845497536
def cert4657 : SearchTree := .node [(28, .hole 0), (31, .hole 1)]
theorem tree4657 : Closed state4657 := by
  apply closeTree state4657 [state4639, state4656] cert4657
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree4639
    · exact tree4656
  · decide
def state4672 := stateFrom [10, 9, 6, 4, 0] 2415919166 1811941056
def cert4672 : SearchTree := .node [(11, .hole 0), (14, .node [])]
theorem tree4672 : Closed state4672 := by
  apply closeTree state4672 [state4657] cert4672
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4657
  · decide
def state4704 := stateFrom [9, 6, 4, 0] 2415919156 1744831168
def cert4704 : SearchTree := .node [(1, .node []), (10, .hole 0), (11, .node []), (13, .node []), (14, .node [])]
theorem tree4704 : Closed state4704 := by
  apply closeTree state4704 [state4672] cert4704
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4672
  · decide
def state4786 := stateFrom [30, 12, 6, 4, 0] 285475092 1141904448
def cert4786 : SearchTree := .node []
theorem tree4786 : Closed state4786 := by
  apply closeTree state4786 [] cert4786
  · simp
  · decide
def state4787 := stateFrom [12, 6, 4, 0] 285212948 1141904448
def cert4787 : SearchTree := .node [(9, .node []), (14, .node [(30, .node [(24, .node [])])]), (16, .node [(20, .node []), (30, .node [])]), (20, .node []), (30, .hole 0)]
theorem tree4787 : Closed state4787 := by
  apply closeTree state4787 [state4786] cert4787
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4786
  · decide
def state4825 := stateFrom [15, 13, 6, 4, 0] 402653716 1117825088
def cert4825 : SearchTree := .node [(29, .node [(16, .node [(12, .node [])]), (18, .node [(14, .node [])]), (27, .node [(23, .node [])])])]
theorem tree4825 : Closed state4825 := by
  apply closeTree state4825 [] cert4825
  · simp
  · decide
def state4838 := stateFrom [13, 6, 4, 0] 402653716 1115695168
def cert4838 : SearchTree := .node [(10, .node []), (15, .hole 0), (17, .node []), (22, .node []), (29, .node [])]
theorem tree4838 : Closed state4838 := by
  apply closeTree state4838 [state4825] cert4838
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4825
  · decide
def state4857 := stateFrom [18, 6, 4, 0] 272646164 1075056704
def cert4857 : SearchTree := .node [(10, .node []), (16, .node []), (24, .node [])]
theorem tree4857 : Closed state4857 := by
  apply closeTree state4857 [] cert4857
  · simp
  · decide
def state4868 := stateFrom [20, 6, 4, 0] 268501012 1075056704
def cert4868 : SearchTree := .node [(10, .node []), (13, .node []), (22, .node []), (24, .node [])]
theorem tree4868 : Closed state4868 := by
  apply closeTree state4868 [] cert4868
  · simp
  · decide
def state4927 := stateFrom [26, 22, 6, 4, 0] 269750292 1145128000
def cert4927 : SearchTree := .node [(30, .node [])]
theorem tree4927 : Closed state4927 := by
  apply closeTree state4927 [] cert4927
  · simp
  · decide
def state4929 := stateFrom [22, 6, 4, 0] 268697620 1078018112
def cert4929 : SearchTree := .node [(10, .node [(14, .node []), (30, .node [])]), (12, .node []), (14, .node [(26, .node [])]), (20, .node []), (26, .hole 0), (30, .node [])]
theorem tree4929 : Closed state4929 := by
  apply closeTree state4929 [state4927] cert4929
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4927
  · decide
def state4946 := stateFrom [24, 6, 4, 0] 269488148 1094730048
def cert4946 : SearchTree := .node [(10, .node [(26, .node [])]), (18, .node []), (26, .node [])]
theorem tree4946 : Closed state4946 := by
  apply closeTree state4946 [] cert4946
  · simp
  · decide
def state4961 := stateFrom [26, 6, 4, 0] 272646164 1141904448
def cert4961 : SearchTree := .node [(10, .node [(24, .node [])]), (24, .node []), (30, .node [])]
theorem tree4961 : Closed state4961 := by
  apply closeTree state4961 [] cert4961
  · simp
  · decide
end E34C.Sorted8x4
