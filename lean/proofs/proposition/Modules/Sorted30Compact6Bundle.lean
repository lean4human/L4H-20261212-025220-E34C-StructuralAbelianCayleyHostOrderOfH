import Sorted30Compact4Bundle

namespace E34C.Sorted30
set_option maxRecDepth 10000
def state4240 := stateFrom [28, 10, 1, 0] 673186314 269751300
def cert4240 : SearchTree := .node [(7, .node []), (13, .node []), (19, .node []), (25, .node [])]
theorem tree4240 : Closed state4240 := by
  apply closeTree state4240 [] cert4240
  · simp
  · decide
def state4241 := stateFrom [10, 1, 0] 538968578 1049600
def cert4241 : SearchTree := .node [(12, .node []), (13, .node [(11, .node []), (25, .node []), (28, .node [])]), (14, .node [(23, .node []), (27, .node [])]), (15, .hole 0), (16, .hole 1), (17, .hole 2), (18, .hole 3), (20, .hole 4), (22, .hole 5), (23, .hole 6), (24, .hole 7), (25, .hole 8), (26, .hole 9), (27, .hole 10), (28, .hole 11)]
theorem tree4241 : Closed state4241 := by
  apply closeTree state4241 [state4005, state4041, state4053, state4066, state4083, state4112, state4135, state4156, state4186, state4203, state4220, state4240] cert4241
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree4005
    · exact tree4041
    · exact tree4053
    · exact tree4066
    · exact tree4083
    · exact tree4112
    · exact tree4135
    · exact tree4156
    · exact tree4186
    · exact tree4203
    · exact tree4220
    · exact tree4240
  · decide
def state4284 := stateFrom [15, 11, 1, 0] 538002434 67667984
def cert4284 : SearchTree := .node [(5, .node []), (13, .node []), (25, .node []), (28, .node [])]
theorem tree4284 : Closed state4284 := by
  apply closeTree state4284 [] cert4284
  · simp
  · decide
def state4305 := stateFrom [16, 11, 1, 0] 537953282 34162720
def cert4305 : SearchTree := .node [(12, .node []), (17, .node []), (26, .node [])]
theorem tree4305 : Closed state4305 := by
  apply closeTree state4305 [] cert4305
  · simp
  · decide
def state4327 := stateFrom [18, 11, 1, 0] 538059778 9181312
def cert4327 : SearchTree := .node [(28, .node [])]
theorem tree4327 : Closed state4327 := by
  apply closeTree state4327 [] cert4327
  · simp
  · decide
def state4346 := stateFrom [19, 11, 1, 0] 538186754 4720896
def cert4346 : SearchTree := .node [(9, .node [])]
theorem tree4346 : Closed state4346 := by
  apply closeTree state4346 [] cert4346
  · simp
  · decide
def state4384 := stateFrom [22, 11, 1, 0] 540018178 4720896
def cert4384 : SearchTree := .node [(12, .node [(13, .node [])]), (13, .node []), (23, .node [])]
theorem tree4384 : Closed state4384 := by
  apply closeTree state4384 [] cert4384
  · simp
  · decide
def state4404 := stateFrom [23, 11, 1, 0] 542115074 9181312
def cert4404 : SearchTree := .node [(3, .node []), (13, .node [])]
theorem tree4404 : Closed state4404 := by
  apply closeTree state4404 [] cert4404
  · simp
  · decide
def state4419 := stateFrom [24, 11, 1, 0] 546309250 17442880
def cert4419 : SearchTree := .node [(4, .node [])]
theorem tree4419 : Closed state4419 := by
  apply closeTree state4419 [] cert4419
  · simp
  · decide
def state4436 := stateFrom [25, 11, 1, 0] 554697794 34162720
def cert4436 : SearchTree := .node [(5, .node []), (26, .node [])]
theorem tree4436 : Closed state4436 := by
  apply closeTree state4436 [] cert4436
  · simp
  · decide
def state4456 := stateFrom [26, 11, 1, 0] 571474978 67667984
def cert4456 : SearchTree := .node [(12, .node []), (16, .node []), (27, .node [])]
theorem tree4456 : Closed state4456 := by
  apply closeTree state4456 [] cert4456
  · simp
  · decide
def state4474 := stateFrom [27, 11, 1, 0] 605029394 134825992
def cert4474 : SearchTree := .node [(7, .node []), (12, .node [])]
theorem tree4474 : Closed state4474 := by
  apply closeTree state4474 [] cert4474
  · simp
  · decide
def state4486 := stateFrom [28, 11, 1, 0] 672138250 269101060
def cert4486 : SearchTree := .node [(8, .node [])]
theorem tree4486 : Closed state4486 := by
  apply closeTree state4486 [] cert4486
  · simp
  · decide
def state4487 := stateFrom [11, 1, 0] 537920514 526336
def cert4487 : SearchTree := .node [(13, .node [(3, .node []), (23, .node [])]), (14, .node [(24, .node [])]), (15, .hole 0), (16, .hole 1), (17, .node [(27, .node [])]), (18, .hole 2), (19, .hole 3), (22, .hole 4), (23, .hole 5), (24, .hole 6), (25, .hole 7), (26, .hole 8), (27, .hole 9), (28, .hole 10)]
theorem tree4487 : Closed state4487 := by
  apply closeTree state4487 [state4284, state4305, state4327, state4346, state4384, state4404, state4419, state4436, state4456, state4474, state4486] cert4487
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree4284
    · exact tree4305
    · exact tree4327
    · exact tree4346
    · exact tree4384
    · exact tree4404
    · exact tree4419
    · exact tree4436
    · exact tree4456
    · exact tree4474
    · exact tree4486
  · decide
def state4528 := stateFrom [16, 12, 1, 0] 537430018 67457040
def cert4528 : SearchTree := .node [(5, .node []), (13, .node []), (14, .node []), (27, .node [])]
theorem tree4528 : Closed state4528 := by
  apply closeTree state4528 [] cert4528
  · simp
  · decide
def state4538 := stateFrom [17, 12, 1, 0] 537479170 33959968
def cert4538 : SearchTree := .node [(28, .node [])]
theorem tree4538 : Closed state4538 := by
  apply closeTree state4538 [] cert4538
  · simp
  · decide
def state4563 := stateFrom [18, 12, 1, 0] 537536514 17043520
def cert4563 : SearchTree := .node [(7, .node []), (25, .node [])]
theorem tree4563 : Closed state4563 := by
  apply closeTree state4563 [] cert4563
  · simp
  · decide
def state4594 := stateFrom [20, 12, 1, 0] 537397250 5510400
def cert4594 : SearchTree := .node [(5, .node []), (9, .node []), (13, .node []), (16, .node []), (23, .node []), (27, .node [])]
theorem tree4594 : Closed state4594 := by
  apply closeTree state4594 [] cert4594
  · simp
  · decide
def state4628 := stateFrom [21, 12, 1, 0] 538446850 2363904
def cert4628 : SearchTree := .node [(13, .node []), (22, .node [(23, .node [])]), (23, .node [])]
theorem tree4628 : Closed state4628 := by
  apply closeTree state4628 [] cert4628
  · simp
  · decide
def state4656 := stateFrom [22, 12, 1, 0] 539494914 5510400
def cert4656 : SearchTree := .node [(3, .node []), (13, .node []), (23, .node [])]
theorem tree4656 : Closed state4656 := by
  apply closeTree state4656 [] cert4656
  · simp
  · decide
def state4683 := stateFrom [24, 12, 1, 0] 545785986 17043520
def cert4683 : SearchTree := .node [(5, .node []), (13, .node []), (25, .node [])]
theorem tree4683 : Closed state4683 := by
  apply closeTree state4683 [] cert4683
  · simp
  · decide
def state4700 := stateFrom [25, 12, 1, 0] 554174530 33959968
def cert4700 : SearchTree := .node [(18, .node [])]
theorem tree4700 : Closed state4700 := by
  apply closeTree state4700 [] cert4700
  · simp
  · decide
def state4714 := stateFrom [26, 12, 1, 0] 570951714 67457040
def cert4714 : SearchTree := .node [(7, .node [])]
theorem tree4714 : Closed state4714 := by
  apply closeTree state4714 [] cert4714
  · simp
  · decide
def state4742 := stateFrom [27, 12, 1, 0] 604506130 134516744
def cert4742 : SearchTree := .node [(8, .node []), (13, .node []), (16, .node []), (23, .node []), (28, .node [])]
theorem tree4742 : Closed state4742 := by
  apply closeTree state4742 [] cert4742
  · simp
  · decide
def state4762 := stateFrom [28, 12, 1, 0] 671614986 268783620
def cert4762 : SearchTree := .node [(9, .node []), (13, .node []), (15, .node [])]
theorem tree4762 : Closed state4762 := by
  apply closeTree state4762 [] cert4762
  · simp
  · decide
def state4763 := stateFrom [12, 1, 0] 537397250 266240
def cert4763 : SearchTree := .node [(14, .node [(25, .node []), (27, .node [])]), (15, .node [(13, .node []), (26, .node []), (28, .node [])]), (16, .hole 0), (17, .hole 1), (18, .hole 2), (20, .hole 3), (21, .hole 4), (22, .hole 5), (24, .hole 6), (25, .hole 7), (26, .hole 8), (27, .hole 9), (28, .hole 10)]
theorem tree4763 : Closed state4763 := by
  apply closeTree state4763 [state4528, state4538, state4563, state4594, state4628, state4656, state4683, state4700, state4714, state4742, state4762] cert4763
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree4528
    · exact tree4538
    · exact tree4563
    · exact tree4594
    · exact tree4628
    · exact tree4656
    · exact tree4683
    · exact tree4700
    · exact tree4714
    · exact tree4742
    · exact tree4762
  · decide
def state4807 := stateFrom [16, 13, 1, 0] 537169922 134438920
def cert4807 : SearchTree := .node [(4, .node []), (14, .node []), (17, .node []), (25, .node []), (28, .node [])]
theorem tree4807 : Closed state4807 := by
  apply closeTree state4807 [] cert4807
  · simp
  · decide
def state4850 := stateFrom [19, 13, 1, 0] 537137154 17442880
def cert4850 : SearchTree := .node [(4, .node []), (14, .node []), (16, .node []), (20, .node []), (28, .node [])]
theorem tree4850 : Closed state4850 := by
  apply closeTree state4850 [] cert4850
  · simp
  · decide
def state4885 := stateFrom [21, 13, 1, 0] 538186754 6431488
def cert4885 : SearchTree := .node [(3, .node []), (23, .node [])]
theorem tree4885 : Closed state4885 := by
  apply closeTree state4885 [] cert4885
  · simp
  · decide
def state4902 := stateFrom [23, 13, 1, 0] 541331714 9577600
def cert4902 : SearchTree := .node [(11, .node []), (21, .node [])]
theorem tree4902 : Closed state4902 := by
  apply closeTree state4902 [] cert4902
  · simp
  · decide
end E34C.Sorted30

namespace E34C.Sorted30
set_option maxRecDepth 10000
def state4924 := stateFrom [24, 13, 1, 0] 545525890 17442880
def cert4924 : SearchTree := .node [(6, .node []), (25, .node [])]
theorem tree4924 : Closed state4924 := by
  apply closeTree state4924 [] cert4924
  · simp
  · decide
def state4958 := stateFrom [26, 13, 1, 0] 570691618 67248144
def cert4958 : SearchTree := .node [(8, .node [(14, .node [(24, .node [])])]), (14, .node []), (20, .node [])]
theorem tree4958 : Closed state4958 := by
  apply closeTree state4958 [] cert4958
  · simp
  · decide
def state4976 := stateFrom [27, 13, 1, 0] 604246034 134438920
def cert4976 : SearchTree := .node [(9, .node []), (15, .node []), (28, .node [])]
theorem tree4976 : Closed state4976 := by
  apply closeTree state4976 [] cert4976
  · simp
  · decide
def state4998 := stateFrom [28, 13, 1, 0] 671354890 268607492
def cert4998 : SearchTree := .node [(10, .node []), (16, .node []), (25, .node [])]
theorem tree4998 : Closed state4998 := by
  apply closeTree state4998 [] cert4998
  · simp
  · decide
def state4999 := stateFrom [13, 1, 0] 537137154 139264
def cert4999 : SearchTree := .node [(15, .node [(3, .node []), (27, .node [])]), (16, .hole 0), (17, .node []), (19, .hole 1), (20, .node [(14, .node []), (21, .node [])]), (21, .hole 2), (23, .hole 3), (24, .hole 4), (26, .hole 5), (27, .hole 6), (28, .hole 7)]
theorem tree4999 : Closed state4999 := by
  apply closeTree state4999 [state4807, state4850, state4885, state4902, state4924, state4958, state4976, state4998] cert4999
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree4807
    · exact tree4850
    · exact tree4885
    · exact tree4902
    · exact tree4924
    · exact tree4958
    · exact tree4976
    · exact tree4998
  · decide
def state5066 := stateFrom [27, 18, 14, 1, 0] 539107842 201674776
def cert5066 : SearchTree := .node []
theorem tree5066 : Closed state5066 := by
  apply closeTree state5066 [] cert5066
  · simp
  · decide
def state5067 := stateFrom [18, 14, 1, 0] 537010178 67457040
def cert5067 : SearchTree := .node [(3, .node []), (5, .node [(27, .node [])]), (15, .node [(16, .node [])]), (16, .node []), (19, .node []), (23, .node []), (27, .hole 0)]
theorem tree5067 : Closed state5067 := by
  apply closeTree state5067 [state5066] cert5067
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5066
  · decide
def state5110 := stateFrom [21, 14, 1, 0] 538059778 10568320
def cert5110 : SearchTree := .node [(4, .node [])]
theorem tree5110 : Closed state5110 := by
  apply closeTree state5110 [] cert5110
  · simp
  · decide
def state5132 := stateFrom [22, 14, 1, 0] 539107842 4276480
def cert5132 : SearchTree := .node [(5, .node []), (23, .node []), (27, .node [])]
theorem tree5132 : Closed state5132 := by
  apply closeTree state5132 [] cert5132
  · simp
  · decide
def state5155 := stateFrom [23, 14, 1, 0] 541204738 10568320
def cert5155 : SearchTree := .node [(6, .node []), (10, .node []), (15, .node [])]
theorem tree5155 : Closed state5155 := by
  apply closeTree state5155 [] cert5155
  · simp
  · decide
def state5172 := stateFrom [24, 14, 1, 0] 545398914 17908800
def cert5172 : SearchTree := .node [(11, .node []), (21, .node [])]
theorem tree5172 : Closed state5172 := by
  apply closeTree state5172 [] cert5172
  · simp
  · decide
def state5196 := stateFrom [25, 14, 1, 0] 553787458 34162720
def cert5196 : SearchTree := .node [(8, .node [(26, .node [(6, .node [])])]), (26, .node [])]
theorem tree5196 : Closed state5196 := by
  apply closeTree state5196 [] cert5196
  · simp
  · decide
def state5217 := stateFrom [26, 14, 1, 0] 570564642 67457040
def cert5217 : SearchTree := .node [(9, .node []), (20, .node []), (27, .node [])]
theorem tree5217 : Closed state5217 := by
  apply closeTree state5217 [] cert5217
  · simp
  · decide
def state5240 := stateFrom [28, 14, 1, 0] 671227914 268517380
def cert5240 : SearchTree := .node [(11, .node []), (15, .node [])]
theorem tree5240 : Closed state5240 := by
  apply closeTree state5240 [] cert5240
  · simp
  · decide
def state5241 := stateFrom [14, 1, 0] 537010178 81920
def cert5241 : SearchTree := .node [(16, .node [(3, .node []), (27, .node [])]), (18, .hole 0), (19, .node [(20, .node [])]), (20, .node [(3, .node [])]), (21, .hole 1), (22, .hole 2), (23, .hole 3), (24, .hole 4), (25, .hole 5), (26, .hole 6), (28, .hole 7)]
theorem tree5241 : Closed state5241 := by
  apply closeTree state5241 [state5067, state5110, state5132, state5155, state5172, state5196, state5217, state5240] cert5241
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree5067
    · exact tree5110
    · exact tree5132
    · exact tree5155
    · exact tree5172
    · exact tree5196
    · exact tree5217
    · exact tree5240
  · decide
def state5308 := stateFrom [19, 15, 1, 0] 537219074 67667984
def cert5308 : SearchTree := .node [(3, .node [])]
theorem tree5308 : Closed state5308 := by
  apply closeTree state5308 [] cert5308
  · simp
  · decide
def state5330 := stateFrom [20, 15, 1, 0] 537479170 34636832
def cert5330 : SearchTree := .node [(4, .node []), (26, .node [])]
theorem tree5330 : Closed state5330 := by
  apply closeTree state5330 [] cert5330
  · simp
  · decide
def state5345 := stateFrom [21, 15, 1, 0] 538002434 18907712
def cert5345 : SearchTree := .node [(5, .node []), (25, .node [])]
theorem tree5345 : Closed state5345 := by
  apply closeTree state5345 [] cert5345
  · simp
  · decide
def state5363 := stateFrom [22, 15, 1, 0] 539050498 12616064
def cert5363 : SearchTree := .node [(6, .node []), (24, .node [])]
theorem tree5363 : Closed state5363 := by
  apply closeTree state5363 [] cert5363
  · simp
  · decide
def state5376 := stateFrom [24, 15, 1, 0] 545341570 18907712
def cert5376 : SearchTree := .node [(22, .node [])]
theorem tree5376 : Closed state5376 := by
  apply closeTree state5376 [] cert5376
  · simp
  · decide
def state5398 := stateFrom [25, 15, 1, 0] 553730114 34636832
def cert5398 : SearchTree := .node [(9, .node []), (11, .node []), (21, .node [])]
theorem tree5398 : Closed state5398 := by
  apply closeTree state5398 [] cert5398
  · simp
  · decide
def state5414 := stateFrom [26, 15, 1, 0] 570507298 67667984
def cert5414 : SearchTree := .node [(10, .node []), (20, .node []), (21, .node [])]
theorem tree5414 : Closed state5414 := by
  apply closeTree state5414 [] cert5414
  · simp
  · decide
def state5433 := stateFrom [27, 15, 1, 0] 604061714 134516744
def cert5433 : SearchTree := .node [(11, .node []), (13, .node []), (28, .node [])]
theorem tree5433 : Closed state5433 := by
  apply closeTree state5433 [] cert5433
  · simp
  · decide
def state5454 := stateFrom [28, 15, 1, 0] 671170570 268607492
def cert5454 : SearchTree := .node [(12, .node []), (18, .node [])]
theorem tree5454 : Closed state5454 := by
  apply closeTree state5454 [] cert5454
  · simp
  · decide
def state5455 := stateFrom [15, 1, 0] 536952834 32768
def cert5455 : SearchTree := .node [(17, .node [(3, .node []), (18, .node [])]), (18, .node [(4, .node []), (5, .node []), (19, .node []), (28, .node [])]), (19, .hole 0), (20, .hole 1), (21, .hole 2), (22, .hole 3), (24, .hole 4), (25, .hole 5), (26, .hole 6), (27, .hole 7), (28, .hole 8)]
theorem tree5455 : Closed state5455 := by
  apply closeTree state5455 [state5308, state5330, state5345, state5363, state5376, state5398, state5414, state5433, state5454] cert5455
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree5308
    · exact tree5330
    · exact tree5345
    · exact tree5363
    · exact tree5376
    · exact tree5398
    · exact tree5414
    · exact tree5433
    · exact tree5454
  · decide
def state5512 := stateFrom [19, 16, 1, 0] 537169922 134825992
def cert5512 : SearchTree := .node [(4, .node []), (7, .node []), (17, .node []), (20, .node []), (28, .node [])]
theorem tree5512 : Closed state5512 := by
  apply closeTree state5512 [] cert5512
  · simp
  · decide
def state5545 := stateFrom [20, 16, 1, 0] 537430018 68240400
def cert5545 : SearchTree := .node [(3, .node []), (5, .node []), (9, .node []), (18, .node []), (21, .node [])]
theorem tree5545 : Closed state5545 := by
  apply closeTree state5545 [] cert5545
  · simp
  · decide
def state5595 := stateFrom [22, 16, 1, 0] 539001346 21053760
def cert5595 : SearchTree := .node [(4, .node []), (7, .node []), (13, .node []), (19, .node []), (25, .node [])]
theorem tree5595 : Closed state5595 := by
  apply closeTree state5595 [] cert5595
  · simp
  · decide
def state5622 := stateFrom [23, 16, 1, 0] 541098242 8470656
def cert5622 : SearchTree := .node [(17, .node []), (24, .node [])]
theorem tree5622 : Closed state5622 := by
  apply closeTree state5622 [] cert5622
  · simp
  · decide
end E34C.Sorted30
