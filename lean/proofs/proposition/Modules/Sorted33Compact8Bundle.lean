import Sorted33Compact6Bundle

namespace E34C.Sorted33
set_option maxRecDepth 10000
def state4641 := stateFrom [20, 4, 1, 0] 5369249802 538124304
def cert4641 : SearchTree := .node [(5, .node [(6, .node []), (23, .node [(32, .node [])])]), (6, .node []), (18, .node []), (22, .node []), (23, .node [])]
theorem tree4641 : Closed state4641 := by
  apply closeTree state4641 [] cert4641
  · simp
  · decide
def state4659 := stateFrom [21, 4, 1, 0] 5369765898 539168784
def cert4659 : SearchTree := .node [(18, .node []), (24, .node [])]
theorem tree4659 : Closed state4659 := by
  apply closeTree state4659 [] cert4659
  · simp
  · decide
def state4690 := stateFrom [22, 4, 1, 0] 5370810378 541362192
def cert4690 : SearchTree := .node [(5, .node []), (10, .node []), (16, .node []), (20, .node []), (25, .node [])]
theorem tree4690 : Closed state4690 := by
  apply closeTree state4690 [] cert4690
  · simp
  · decide
def state4722 := stateFrom [23, 4, 1, 0] 5372905482 545801232
def cert4722 : SearchTree := .node [(5, .node []), (15, .node []), (20, .node []), (24, .node []), (26, .node [])]
theorem tree4722 : Closed state4722 := by
  apply closeTree state4722 [] cert4722
  · simp
  · decide
def state4756 := stateFrom [24, 4, 1, 0] 5377098762 554705424
def cert4756 : SearchTree := .node [(5, .node []), (7, .node []), (14, .node []), (21, .node []), (25, .node []), (27, .node [])]
theorem tree4756 : Closed state4756 := by
  apply closeTree state4756 [] cert4756
  · simp
  · decide
def state4776 := stateFrom [25, 4, 1, 0] 5385486858 572526864
def cert4776 : SearchTree := .node [(7, .node []), (22, .node []), (28, .node [])]
theorem tree4776 : Closed state4776 := by
  apply closeTree state4776 [] cert4776
  · simp
  · decide
def state4801 := stateFrom [26, 4, 1, 0] 5402263818 608176272
def cert4801 : SearchTree := .node [(12, .node []), (23, .node []), (29, .node [])]
theorem tree4801 : Closed state4801 := by
  apply closeTree state4801 [] cert4801
  · simp
  · decide
def state4838 := stateFrom [27, 4, 1, 0] 5435818122 679478352
def cert4838 : SearchTree := .node [(5, .node []), (11, .node []), (20, .node []), (24, .node []), (28, .node [])]
theorem tree4838 : Closed state4838 := by
  apply closeTree state4838 [] cert4838
  · simp
  · decide
def state4876 := stateFrom [28, 4, 1, 0] 5502926922 822084144
def cert4876 : SearchTree := .node [(5, .node []), (10, .node []), (16, .node []), (22, .node []), (25, .node []), (29, .node [])]
theorem tree4876 : Closed state4876 := by
  apply closeTree state4876 [] cert4876
  · simp
  · decide
def state4900 := stateFrom [29, 4, 1, 0] 5637144618 570425616
def cert4900 : SearchTree := .node [(7, .node []), (26, .node []), (27, .node [])]
theorem tree4900 : Closed state4900 := by
  apply closeTree state4900 [] cert4900
  · simp
  · decide
def state4950 := stateFrom [28, 7, 31, 4, 1, 0] 5387588106 3154116852
def cert4950 : SearchTree := .node [(9, .node [(18, .node [])]), (24, .node [(15, .node [])])]
theorem tree4950 : Closed state4950 := by
  apply closeTree state4950 [] cert4950
  · simp
  · decide
def state4951 := stateFrom [7, 31, 4, 1, 0] 5385486858 2885681364
def cert4951 : SearchTree := .node [(22, .node [(9, .node [(12, .node []), (27, .node [])]), (15, .node []), (18, .node []), (24, .node [(27, .node [])])]), (28, .hole 0)]
theorem tree4951 : Closed state4951 := by
  apply closeTree state4951 [state4950] cert4951
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4950
  · decide
def state4981 := stateFrom [22, 13, 31, 4, 1, 0] 5385781770 2825926740
def cert4981 : SearchTree := .node [(15, .node [(6, .node [])]), (18, .node [(27, .node [])]), (24, .node [(6, .node [(27, .node [])]), (27, .node [])])]
theorem tree4981 : Closed state4981 := by
  apply closeTree state4981 [] cert4981
  · simp
  · decide
def state4998 := stateFrom [13, 31, 4, 1, 0] 5385781770 2821730388
def cert4998 : SearchTree := .node [(22, .hole 0), (28, .node [(9, .node [(6, .node [])]), (15, .node [(6, .node [])]), (18, .node [])])]
theorem tree4998 : Closed state4998 := by
  apply closeTree state4998 [state4981] cert4998
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree4981
  · decide
def state5024 := stateFrom [20, 31, 4, 1, 0] 5373102090 2820169812
def cert5024 : SearchTree := .node []
theorem tree5024 : Closed state5024 := by
  apply closeTree state5024 [] cert5024
  · simp
  · decide
def state5028 := stateFrom [21, 31, 4, 1, 0] 5377295370 2821730388
def cert5028 : SearchTree := .node []
theorem tree5028 : Closed state5028 := by
  apply closeTree state5028 [] cert5028
  · simp
  · decide
def state5030 := stateFrom [22, 31, 4, 1, 0] 5385781770 2824869972
def cert5030 : SearchTree := .node []
theorem tree5030 : Closed state5030 := by
  apply closeTree state5030 [] cert5030
  · simp
  · decide
def state5032 := stateFrom [24, 31, 4, 1, 0] 5436874890 2843739732
def cert5032 : SearchTree := .node []
theorem tree5032 : Closed state5032 := by
  apply closeTree state5032 [] cert5032
  · simp
  · decide
def state5033 := stateFrom [26, 31, 4, 1, 0] 5641340970 2919236052
def cert5033 : SearchTree := .node []
theorem tree5033 : Closed state5033 := by
  apply closeTree state5033 [] cert5033
  · simp
  · decide
def state5034 := stateFrom [28, 31, 4, 1, 0] 5385486858 3087007860
def cert5034 : SearchTree := .node []
theorem tree5034 : Closed state5034 := by
  apply closeTree state5034 [] cert5034
  · simp
  · decide
def state5035 := stateFrom [31, 4, 1, 0] 5368709130 2818572372
def cert5035 : SearchTree := .node [(5, .node []), (7, .hole 0), (9, .node []), (11, .node []), (13, .hole 1), (14, .node []), (15, .node []), (17, .node [(18, .node [])]), (18, .node []), (20, .hole 2), (21, .hole 3), (22, .hole 4), (24, .hole 5), (26, .hole 6), (28, .hole 7)]
theorem tree5035 : Closed state5035 := by
  apply closeTree state5035 [state4951, state4998, state5024, state5028, state5030, state5032, state5033, state5034] cert5035
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree4951
    · exact tree4998
    · exact tree5024
    · exact tree5028
    · exact tree5030
    · exact tree5032
    · exact tree5033
    · exact tree5034
  · decide
def state5036 := stateFrom [4, 1, 0] 5368709130 536870928
def cert5036 : SearchTree := .node [(6, .node [(7, .node []), (9, .node []), (11, .node [])]), (8, .hole 0), (9, .hole 1), (10, .node [(7, .node []), (13, .node []), (28, .node [])]), (11, .hole 2), (12, .hole 3), (13, .hole 4), (14, .hole 5), (15, .hole 6), (16, .hole 7), (18, .hole 8), (20, .hole 9), (21, .hole 10), (22, .hole 11), (23, .hole 12), (24, .hole 13), (25, .hole 14), (26, .hole 15), (27, .hole 16), (28, .hole 17), (29, .hole 18), (31, .hole 19)]
theorem tree5036 : Closed state5036 := by
  apply closeTree state5036 [state4276, state4330, state4384, state4418, state4451, state4471, state4499, state4542, state4593, state4641, state4659, state4690, state4722, state4756, state4776, state4801, state4838, state4876, state4900, state5035] cert5036
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree4276
    · exact tree4330
    · exact tree4384
    · exact tree4418
    · exact tree4451
    · exact tree4471
    · exact tree4499
    · exact tree4542
    · exact tree4593
    · exact tree4641
    · exact tree4659
    · exact tree4690
    · exact tree4722
    · exact tree4756
    · exact tree4776
    · exact tree4801
    · exact tree4838
    · exact tree4876
    · exact tree4900
    · exact tree5035
  · decide
def state5120 := stateFrom [8, 5, 1, 0] 4898947218 1375732008
def cert5120 : SearchTree := .node [(6, .node []), (9, .node []), (12, .node []), (23, .node []), (31, .node [])]
theorem tree5120 : Closed state5120 := by
  apply closeTree state5120 [] cert5120
  · simp
  · decide
def state5183 := stateFrom [14, 10, 5, 1, 0] 4848615954 278422560
def cert5183 : SearchTree := .node []
theorem tree5183 : Closed state5183 := by
  apply closeTree state5183 [] cert5183
  · simp
  · decide
def state5192 := stateFrom [10, 5, 1, 0] 4848615954 276825120
def cert5192 : SearchTree := .node [(6, .node [(7, .node []), (8, .node []), (14, .node [])]), (7, .node [(8, .node [])]), (8, .node []), (11, .node []), (14, .hole 0)]
theorem tree5192 : Closed state5192 := by
  apply closeTree state5192 [state5183] cert5192
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5183
  · decide
def state5222 := stateFrom [9, 11, 5, 1, 0] 6987711510 457182048
def cert5222 : SearchTree := .node []
theorem tree5222 : Closed state5222 := by
  apply closeTree state5222 [] cert5222
  · simp
  · decide
def state5229 := stateFrom [15, 11, 5, 1, 0] 4840227858 407685216
def cert5229 : SearchTree := .node []
theorem tree5229 : Closed state5229 := by
  apply closeTree state5229 [] cert5229
  · simp
  · decide
end E34C.Sorted33

namespace E34C.Sorted33
set_option maxRecDepth 10000
def state5235 := stateFrom [28, 11, 5, 1, 0] 4840424466 406849632
def cert5235 : SearchTree := .node []
theorem tree5235 : Closed state5235 := by
  apply closeTree state5235 [] cert5235
  · simp
  · decide
def state5237 := stateFrom [11, 5, 1, 0] 4840227858 406849632
def cert5237 : SearchTree := .node [(7, .node [(9, .node [(29, .node [(25, .node []), (27, .node [])]), (31, .node [(27, .node [])])])]), (8, .node []), (9, .hole 0), (15, .hole 1), (28, .hole 2)]
theorem tree5237 : Closed state5237 := by
  apply closeTree state5237 [state5222, state5229, state5235] cert5237
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree5222
    · exact tree5229
    · exact tree5235
  · decide
def state5284 := stateFrom [27, 12, 5, 1, 0] 4836329490 471863520
def cert5284 : SearchTree := .node []
theorem tree5284 : Closed state5284 := by
  apply closeTree state5284 [] cert5284
  · simp
  · decide
def state5286 := stateFrom [12, 5, 1, 0] 4836034578 337645728
def cert5286 : SearchTree := .node [(8, .node [(9, .node [(3, .node [(14, .node [])]), (32, .node [])])]), (9, .node []), (13, .node []), (16, .node []), (27, .hole 0)]
theorem tree5286 : Closed state5286 := by
  apply closeTree state5286 [state5284] cert5286
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5284
  · decide
def state5323 := stateFrom [13, 5, 1, 0] 4833939474 303046944
def cert5323 : SearchTree := .node [(6, .node []), (9, .node []), (14, .node []), (17, .node [])]
theorem tree5323 : Closed state5323 := by
  apply closeTree state5323 [] cert5323
  · simp
  · decide
def state5353 := stateFrom [14, 5, 1, 0] 4832894994 285753888
def cert5353 : SearchTree := .node [(6, .node []), (15, .node []), (18, .node []), (26, .node [])]
theorem tree5353 : Closed state5353 := by
  apply closeTree state5353 [] cert5353
  · simp
  · decide
def state5379 := stateFrom [15, 5, 1, 0] 4832378898 277120032
def cert5379 : SearchTree := .node [(6, .node []), (16, .node [])]
theorem tree5379 : Closed state5379 := by
  apply closeTree state5379 [] cert5379
  · simp
  · decide
def state5402 := stateFrom [16, 5, 1, 0] 4832133138 272828448
def cert5402 : SearchTree := .node [(12, .node []), (20, .node []), (23, .node []), (31, .node [])]
theorem tree5402 : Closed state5402 := by
  apply closeTree state5402 [] cert5402
  · simp
  · decide
def state5428 := stateFrom [18, 5, 1, 0] 4832034834 269787168
def cert5428 : SearchTree := .node [(6, .node []), (14, .node []), (21, .node []), (22, .node [])]
theorem tree5428 : Closed state5428 := by
  apply closeTree state5428 [] cert5428
  · simp
  · decide
def state5481 := stateFrom [20, 19, 5, 1, 0] 4832133138 270032928
def cert5481 : SearchTree := .node [(21, .node []), (23, .node [(3, .node [(7, .node [])])])]
theorem tree5481 : Closed state5481 := by
  apply closeTree state5481 [] cert5481
  · simp
  · decide
def state5496 := stateFrom [19, 5, 1, 0] 4832133138 268976160
def cert5496 : SearchTree := .node [(6, .node []), (8, .node []), (9, .node []), (12, .node []), (20, .hole 0), (21, .node []), (22, .node []), (23, .node [])]
theorem tree5496 : Closed state5496 := by
  apply closeTree state5496 [state5481] cert5496
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree5481
  · decide
def state5529 := stateFrom [20, 5, 1, 0] 4832378898 269787168
def cert5529 : SearchTree := .node [(6, .node []), (16, .node []), (21, .node []), (24, .node [])]
theorem tree5529 : Closed state5529 := by
  apply closeTree state5529 [] cert5529
  · simp
  · decide
def state5546 := stateFrom [21, 5, 1, 0] 4832894994 270733344
def cert5546 : SearchTree := .node [(18, .node []), (25, .node [])]
theorem tree5546 : Closed state5546 := by
  apply closeTree state5546 [] cert5546
  · simp
  · decide
def state5568 := stateFrom [22, 5, 1, 0] 4833939474 272828448
def cert5568 : SearchTree := .node [(9, .node []), (14, .node []), (18, .node []), (26, .node [])]
theorem tree5568 : Closed state5568 := by
  apply closeTree state5568 [] cert5568
  · simp
  · decide
def state5594 := stateFrom [23, 5, 1, 0] 4836034578 277120032
def cert5594 : SearchTree := .node [(6, .node []), (16, .node []), (24, .node []), (27, .node [])]
theorem tree5594 : Closed state5594 := by
  apply closeTree state5594 [] cert5594
  · simp
  · decide
def state5637 := stateFrom [24, 5, 1, 0] 4840227858 285753888
def cert5637 : SearchTree := .node [(6, .node []), (9, .node []), (20, .node []), (25, .node []), (28, .node [])]
theorem tree5637 : Closed state5637 := by
  apply closeTree state5637 [] cert5637
  · simp
  · decide
def state5672 := stateFrom [25, 5, 1, 0] 4848615954 303046944
def cert5672 : SearchTree := .node [(6, .node []), (15, .node []), (21, .node []), (26, .node [])]
theorem tree5672 : Closed state5672 := by
  apply closeTree state5672 [] cert5672
  · simp
  · decide
def state5698 := stateFrom [26, 5, 1, 0] 4865392914 337645728
def cert5698 : SearchTree := .node [(6, .node []), (18, .node []), (22, .node []), (27, .node [])]
theorem tree5698 : Closed state5698 := by
  apply closeTree state5698 [] cert5698
  · simp
  · decide
def state5720 := stateFrom [27, 5, 1, 0] 4898947218 406849632
def cert5720 : SearchTree := .node [(12, .node []), (23, .node []), (31, .node [])]
theorem tree5720 : Closed state5720 := by
  apply closeTree state5720 [] cert5720
  · simp
  · decide
def state5742 := stateFrom [28, 5, 1, 0] 4966056018 276825120
def cert5742 : SearchTree := .node [(11, .node []), (22, .node [])]
theorem tree5742 : Closed state5742 := by
  apply closeTree state5742 [] cert5742
  · simp
  · decide
def state5794 := stateFrom [16, 30, 5, 1, 0] 4836575250 1376223528
def cert5794 : SearchTree := .node []
theorem tree5794 : Closed state5794 := by
  apply closeTree state5794 [] cert5794
  · simp
  · decide
def state5818 := stateFrom [17, 30, 5, 1, 0] 4834996242 1375928616
def cert5818 : SearchTree := .node [(18, .node [(12, .node []), (20, .node [(8, .node [])])])]
theorem tree5818 : Closed state5818 := by
  apply closeTree state5818 [] cert5818
  · simp
  · decide
def state5822 := stateFrom [18, 30, 5, 1, 0] 4834996242 1376223528
def cert5822 : SearchTree := .node []
theorem tree5822 : Closed state5822 := by
  apply closeTree state5822 [] cert5822
  · simp
  · decide
def state5826 := stateFrom [20, 30, 5, 1, 0] 4840522770 1377329448
def cert5826 : SearchTree := .node []
theorem tree5826 : Closed state5826 := by
  apply closeTree state5826 [] cert5826
  · simp
  · decide
def state5830 := stateFrom [21, 30, 5, 1, 0] 4848812562 1378890024
def cert5830 : SearchTree := .node []
theorem tree5830 : Closed state5830 := by
  apply closeTree state5830 [] cert5830
  · simp
  · decide
def state5832 := stateFrom [23, 30, 5, 1, 0] 4899242130 1388317992
def cert5832 : SearchTree := .node []
theorem tree5832 : Closed state5832 := by
  apply closeTree state5832 [] cert5832
  · simp
  · decide
def state5835 := stateFrom [26, 30, 5, 1, 0] 4833939474 1442841000
def cert5835 : SearchTree := .node []
theorem tree5835 : Closed state5835 := by
  apply closeTree state5835 [] cert5835
  · simp
  · decide
def state5836 := stateFrom [28, 30, 5, 1, 0] 6987711510 1509949800
def cert5836 : SearchTree := .node []
theorem tree5836 : Closed state5836 := by
  apply closeTree state5836 [] cert5836
  · simp
  · decide
def state5837 := stateFrom [31, 30, 5, 1, 0] 4898947218 3523215660
def cert5837 : SearchTree := .node []
theorem tree5837 : Closed state5837 := by
  apply closeTree state5837 [] cert5837
  · simp
  · decide
def state5838 := stateFrom [30, 5, 1, 0] 4831838226 1375732008
def cert5838 : SearchTree := .node [(6, .node []), (7, .node []), (9, .node [(26, .node [(12, .node [(28, .node [])])])]), (12, .node []), (14, .node []), (16, .hole 0), (17, .hole 1), (18, .hole 2), (20, .hole 3), (21, .hole 4), (23, .hole 5), (26, .hole 6), (28, .hole 7), (31, .hole 8)]
theorem tree5838 : Closed state5838 := by
  apply closeTree state5838 [state5794, state5818, state5822, state5826, state5830, state5832, state5835, state5836, state5837] cert5838
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree5794
    · exact tree5818
    · exact tree5822
    · exact tree5826
    · exact tree5830
    · exact tree5832
    · exact tree5835
    · exact tree5836
    · exact tree5837
  · decide
def state5879 := stateFrom [31, 5, 1, 0] 5905580058 2483028132
def cert5879 : SearchTree := .node [(6, .node []), (8, .node []), (9, .node []), (27, .node []), (28, .node [])]
theorem tree5879 : Closed state5879 := by
  apply closeTree state5879 [] cert5879
  · simp
  · decide
end E34C.Sorted33
