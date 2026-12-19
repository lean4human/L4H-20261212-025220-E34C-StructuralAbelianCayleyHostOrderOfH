import Sorted34CompactBase

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state45 := stateFrom [5, 4, 2, 1, 0] 10737418250 5905580084
def cert45 : SearchTree := .node [(21, .node [(15, .node [(14, .node []), (30, .node [])]), (31, .node [(13, .node []), (14, .node [])])]), (22, .node [])]
theorem tree45 : Closed state45 := by
  apply closeTree state45 [] cert45
  · simp
  · decide
def state115 := stateFrom [14, 4, 2, 1, 0] 10758394890 5371879444
def cert115 : SearchTree := .node [(26, .node [(10, .node []), (22, .node [])])]
theorem tree115 : Closed state115 := by
  apply closeTree state115 [] cert115
  · simp
  · decide
def state135 := stateFrom [17, 4, 2, 1, 0] 10740080650 5369167892
def cert135 : SearchTree := .node []
theorem tree135 : Closed state135 := by
  apply closeTree state135 [] cert135
  · simp
  · decide
def state141 := stateFrom [20, 4, 2, 1, 0] 10737745930 5370331156
def cert141 : SearchTree := .node []
theorem tree141 : Closed state141 := by
  apply closeTree state141 [] cert141
  · simp
  · decide
def state146 := stateFrom [21, 4, 2, 1, 0] 10738106378 5371879444
def cert146 : SearchTree := .node []
theorem tree146 : Closed state146 := by
  apply closeTree state146 [] cert146
  · simp
  · decide
def state150 := stateFrom [22, 4, 2, 1, 0] 10738810890 5375012884
def cert150 : SearchTree := .node []
theorem tree150 : Closed state150 := by
  apply closeTree state150 [] cert150
  · simp
  · decide
def state153 := stateFrom [23, 4, 2, 1, 0] 10740080650 5381298196
def cert153 : SearchTree := .node []
theorem tree153 : Closed state153 := by
  apply closeTree state153 [] cert153
  · simp
  · decide
def state155 := stateFrom [24, 4, 2, 1, 0] 10742681610 5393878036
def cert155 : SearchTree := .node []
theorem tree155 : Closed state155 := by
  apply closeTree state155 [] cert155
  · simp
  · decide
def state156 := stateFrom [25, 4, 2, 1, 0] 10747914250 5419042324
def cert156 : SearchTree := .node []
theorem tree156 : Closed state156 := by
  apply closeTree state156 [] cert156
  · simp
  · decide
def state157 := stateFrom [26, 4, 2, 1, 0] 10758394890 5469373204
def cert157 : SearchTree := .node []
theorem tree157 : Closed state157 := by
  apply closeTree state157 [] cert157
  · simp
  · decide
def state158 := stateFrom [27, 4, 2, 1, 0] 10779363850 5570036116
def cert158 : SearchTree := .node []
theorem tree158 : Closed state158 := by
  apply closeTree state158 [] cert158
  · simp
  · decide
def state159 := stateFrom [28, 4, 2, 1, 0] 10821305610 5771362516
def cert159 : SearchTree := .node []
theorem tree159 : Closed state159 := by
  apply closeTree state159 [] cert159
  · simp
  · decide
def state160 := stateFrom [29, 4, 2, 1, 0] 10905191050 6174015604
def cert160 : SearchTree := .node []
theorem tree160 : Closed state160 := by
  apply closeTree state160 [] cert160
  · simp
  · decide
def state161 := stateFrom [30, 4, 2, 1, 0] 11072962890 5905580084
def cert161 : SearchTree := .node []
theorem tree161 : Closed state161 := by
  apply closeTree state161 [] cert161
  · simp
  · decide
def state162 := stateFrom [4, 2, 1, 0] 10737418250 5368709140
def cert162 : SearchTree := .node [(5, .hole 0), (7, .node []), (9, .node []), (10, .node []), (11, .node []), (12, .node []), (13, .node []), (14, .hole 1), (15, .node []), (16, .node []), (17, .hole 2), (20, .hole 3), (21, .hole 4), (22, .hole 5), (23, .hole 6), (24, .hole 7), (25, .hole 8), (26, .hole 9), (27, .hole 10), (28, .hole 11), (29, .hole 12), (30, .hole 13)]
theorem tree162 : Closed state162 := by
  apply closeTree state162 [state45, state115, state135, state141, state146, state150, state153, state155, state156, state157, state158, state159, state160, state161] cert162
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree45
    · exact tree115
    · exact tree135
    · exact tree141
    · exact tree146
    · exact tree150
    · exact tree153
    · exact tree155
    · exact tree156
    · exact tree157
    · exact tree158
    · exact tree159
    · exact tree160
    · exact tree161
  · decide
def state212 := stateFrom [32, 6, 5, 2, 1, 0] 9865003410 7247757420
def cert212 : SearchTree := .node [(26, .node [(18, .node [])]), (30, .node [(22, .node []), (23, .node [])])]
theorem tree212 : Closed state212 := by
  apply closeTree state212 [] cert212
  · simp
  · decide
def state213 := stateFrom [6, 5, 2, 1, 0] 9663676434 7247757420
def cert213 : SearchTree := .node [(21, .node [(15, .node [(14, .node [])]), (33, .node [(14, .node [])])]), (32, .hole 0)]
theorem tree213 : Closed state213 := by
  apply closeTree state213 [state212] cert213
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree212
  · decide
def state261 := stateFrom [5, 2, 1, 0] 9663676434 6979321900
def cert261 : SearchTree := .node [(6, .hole 0), (9, .node []), (11, .node []), (14, .node []), (19, .node []), (21, .node []), (22, .node []), (29, .node []), (32, .node [])]
theorem tree261 : Closed state261 := by
  apply closeTree state261 [state213] cert261
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree213
  · decide
def state338 := stateFrom [16, 6, 2, 1, 0] 9144648738 5638029396
def cert338 : SearchTree := .node [(26, .node [(10, .node []), (24, .node []), (29, .node [(19, .node [])])])]
theorem tree338 : Closed state338 := by
  apply closeTree state338 [] cert338
  · simp
  · decide
def state346 := stateFrom [21, 6, 2, 1, 0] 9127362594 5640314964
def cert346 : SearchTree := .node []
theorem tree346 : Closed state346 := by
  apply closeTree state346 [] cert346
  · simp
  · decide
def state350 := stateFrom [23, 6, 2, 1, 0] 9129041954 5649733716
def cert350 : SearchTree := .node []
theorem tree350 : Closed state350 := by
  apply closeTree state350 [] cert350
  · simp
  · decide
def state353 := stateFrom [24, 6, 2, 1, 0] 9131331618 5662313556
def cert353 : SearchTree := .node []
theorem tree353 : Closed state353 := by
  apply closeTree state353 [] cert353
  · simp
  · decide
def state355 := stateFrom [25, 6, 2, 1, 0] 9135753250 5687477844
def cert355 : SearchTree := .node []
theorem tree355 : Closed state355 := by
  apply closeTree state355 [] cert355
  · simp
  · decide
def state356 := stateFrom [26, 6, 2, 1, 0] 9144648738 5737808724
def cert356 : SearchTree := .node []
theorem tree356 : Closed state356 := by
  apply closeTree state356 [] cert356
  · simp
  · decide
def state359 := stateFrom [31, 6, 2, 1, 0] 9160360482 7784628316
def cert359 : SearchTree := .node []
theorem tree359 : Closed state359 := by
  apply closeTree state359 [] cert359
  · simp
  · decide
def state360 := stateFrom [6, 2, 1, 0] 9126805538 5637144660
def cert360 : SearchTree := .node [(7, .node [(24, .node []), (31, .node [])]), (9, .node []), (11, .node [(31, .node [])]), (13, .node []), (16, .hole 0), (19, .node []), (21, .hole 1), (23, .hole 2), (24, .hole 3), (25, .hole 4), (26, .hole 5), (31, .hole 6)]
theorem tree360 : Closed state360 := by
  apply closeTree state360 [state338, state346, state350, state353, state355, state356, state359] cert360
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree338
    · exact tree346
    · exact tree350
    · exact tree353
    · exact tree355
    · exact tree356
    · exact tree359
  · decide
def state414 := stateFrom [24, 8, 7, 2, 1, 0] 8863027266 5058334116
def cert414 : SearchTree := .node [(28, .node [(10, .node []), (11, .node [])])]
theorem tree414 : Closed state414 := by
  apply closeTree state414 [] cert414
  · simp
  · decide
def state421 := stateFrom [25, 8, 7, 2, 1, 0] 8867219522 5083498404
def cert421 : SearchTree := .node []
theorem tree421 : Closed state421 := by
  apply closeTree state421 [] cert421
  · simp
  · decide
def state449 := stateFrom [28, 30, 8, 7, 2, 1, 0] 8870959170 6110077364
def cert449 : SearchTree := .node [(5, .node []), (17, .node [])]
theorem tree449 : Closed state449 := by
  apply closeTree state449 [] cert449
  · simp
  · decide
def state451 := stateFrom [30, 8, 7, 2, 1, 0] 8870959170 6106907060
def cert451 : SearchTree := .node [(11, .node [(17, .node [])]), (17, .node [(5, .node [])]), (22, .node [(10, .node [])]), (28, .hole 0)]
theorem tree451 : Closed state451 := by
  apply closeTree state451 [state449] cert451
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree449
  · decide
def state453 := stateFrom [8, 7, 2, 1, 0] 8858370114 5033165220
def cert453 : SearchTree := .node [(19, .node [(11, .node []), (17, .node [(5, .node [])]), (28, .node [(5, .node [])])]), (22, .node [(33, .node [])]), (24, .hole 0), (25, .hole 1), (30, .hole 2)]
theorem tree453 : Closed state453 := by
  apply closeTree state453 [state414, state421, state451] cert453
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree414
    · exact tree421
    · exact tree451
  · decide
def state490 := stateFrom [23, 30, 13, 7, 2, 1, 0] 8866891842 6063207604
def cert490 : SearchTree := .node [(22, .node [])]
theorem tree490 : Closed state490 := by
  apply closeTree state490 [] cert490
  · simp
  · decide
def state503 := stateFrom [28, 30, 13, 7, 2, 1, 0] 8866891842 6113767860
def cert503 : SearchTree := .node [(5, .node [(27, .node [])]), (22, .node []), (27, .node [])]
theorem tree503 : Closed state503 := by
  apply closeTree state503 [] cert503
  · simp
  · decide
def state520 := stateFrom [33, 30, 13, 7, 2, 1, 0] 8866891842 8261759420
def cert520 : SearchTree := .node [(5, .node []), (16, .node []), (22, .node [])]
theorem tree520 : Closed state520 := by
  apply closeTree state520 [] cert520
  · simp
  · decide
def state521 := stateFrom [30, 13, 7, 2, 1, 0] 8866891842 6046101684
def cert521 : SearchTree := .node [(11, .node [(5, .node [(10, .node [])]), (10, .node []), (22, .node [])]), (17, .node [(16, .node [])]), (23, .hole 0), (28, .hole 1), (33, .hole 2)]
theorem tree521 : Closed state521 := by
  apply closeTree state521 [state490, state503, state520] cert521
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree490
    · exact tree503
    · exact tree520
  · decide
def state523 := stateFrom [13, 7, 2, 1, 0] 8866760770 4972359844
def cert523 : SearchTree := .node [(30, .hole 0)]
theorem tree523 : Closed state523 := by
  apply closeTree state523 [state521] cert523
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree521
  · decide
end E34C.Sorted34

namespace E34C.Sorted34
set_option maxRecDepth 10000
def state560 := stateFrom [19, 7, 2, 1, 0] 8862699586 4966940836
def cert560 : SearchTree := .node [(30, .node [(11, .node [(5, .node [])]), (17, .node [(5, .node [])]), (22, .node []), (28, .node [(5, .node [])])])]
theorem tree560 : Closed state560 := by
  apply closeTree state560 [] cert560
  · simp
  · decide
def state578 := stateFrom [25, 7, 2, 1, 0] 8867088450 5016389284
def cert578 : SearchTree := .node []
theorem tree578 : Closed state578 := by
  apply closeTree state578 [] cert578
  · simp
  · decide
def state581 := stateFrom [27, 7, 2, 1, 0] 8892990018 5033165220
def cert581 : SearchTree := .node []
theorem tree581 : Closed state581 := by
  apply closeTree state581 [] cert581
  · simp
  · decide
def state582 := stateFrom [30, 7, 2, 1, 0] 8866760770 6039797940
def cert582 : SearchTree := .node []
theorem tree582 : Closed state582 := by
  apply closeTree state582 [] cert582
  · simp
  · decide
def state583 := stateFrom [32, 7, 2, 1, 0] 9965666898 7113539756
def cert583 : SearchTree := .node []
theorem tree583 : Closed state583 := by
  apply closeTree state583 [] cert583
  · simp
  · decide
def state584 := stateFrom [7, 2, 1, 0] 8858370114 4966056100
def cert584 : SearchTree := .node [(3, .node []), (8, .hole 0), (10, .node []), (13, .hole 1), (15, .node []), (16, .node []), (19, .hole 2), (20, .node []), (22, .node []), (23, .node []), (24, .node []), (25, .hole 3), (27, .hole 4), (30, .hole 5), (32, .hole 6)]
theorem tree584 : Closed state584 := by
  apply closeTree state584 [state453, state523, state560, state578, state581, state582, state583] cert584
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree453
    · exact tree523
    · exact tree560
    · exact tree578
    · exact tree581
    · exact tree582
    · exact tree583
  · decide
def state654 := stateFrom [27, 29, 9, 8, 2, 1, 0] 8727322754 5201822564
def cert654 : SearchTree := .node [(6, .node []), (26, .node [])]
theorem tree654 : Closed state654 := by
  apply closeTree state654 [] cert654
  · simp
  · decide
def state671 := stateFrom [33, 29, 9, 8, 2, 1, 0] 8727322754 8438941564
def cert671 : SearchTree := .node [(6, .node [(12, .node [])]), (12, .node []), (19, .node []), (26, .node [])]
theorem tree671 : Closed state671 := by
  apply closeTree state671 [] cert671
  · simp
  · decide
def state672 := stateFrom [29, 9, 8, 2, 1, 0] 8727322754 5200937828
def cert672 : SearchTree := .node [(13, .node [(6, .node [(12, .node [])]), (12, .node []), (26, .node [])]), (20, .node [(6, .node []), (19, .node [])]), (27, .hole 0), (33, .hole 1)]
theorem tree672 : Closed state672 := by
  apply closeTree state672 [state654, state671] cert672
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree654
    · exact tree671
  · decide
def state675 := stateFrom [9, 8, 2, 1, 0] 8724152450 4664066884
def cert675 : SearchTree := .node [(23, .node []), (26, .node []), (29, .hole 0)]
theorem tree675 : Closed state675 := by
  apply closeTree state675 [state672] cert675
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree672
  · decide
def state712 := stateFrom [23, 8, 2, 1, 0] 8726814850 4643100996
def cert712 : SearchTree := .node []
theorem tree712 : Closed state712 := by
  apply closeTree state712 [] cert712
  · simp
  · decide
def state715 := stateFrom [25, 8, 2, 1, 0] 8732674178 4680845124
def cert715 : SearchTree := .node []
theorem tree715 : Closed state715 := by
  apply closeTree state715 [] cert715
  · simp
  · decide
def state718 := stateFrom [26, 8, 2, 1, 0] 8741258370 4664066884
def cert718 : SearchTree := .node []
theorem tree718 : Closed state718 := by
  apply closeTree state718 [] cert718
  · simp
  · decide
def state719 := stateFrom [29, 8, 2, 1, 0] 8726257794 5167382884
def cert719 : SearchTree := .node []
theorem tree719 : Closed state719 := by
  apply closeTree state719 [] cert719
  · simp
  · decide
def state721 := stateFrom [32, 8, 2, 1, 0] 9814672530 6777995596
def cert721 : SearchTree := .node []
theorem tree721 : Closed state721 := by
  apply closeTree state721 [] cert721
  · simp
  · decide
def state722 := stateFrom [8, 2, 1, 0] 8724152450 4630511940
def cert722 : SearchTree := .node [(3, .node []), (5, .node []), (9, .hole 0), (11, .node []), (13, .node []), (15, .node []), (17, .node []), (19, .node []), (22, .node []), (23, .hole 1), (25, .hole 2), (26, .hole 3), (29, .hole 4), (32, .hole 5)]
theorem tree722 : Closed state722 := by
  apply closeTree state722 [state675, state712, state715, state718, state719, state721] cert722
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree675
    · exact tree712
    · exact tree715
    · exact tree718
    · exact tree719
    · exact tree721
  · decide
def state784 := stateFrom [10, 9, 2, 1, 0] 8657043714 4479518340
def cert784 : SearchTree := .node [(23, .node [(13, .node [])]), (28, .node [(33, .node [(32, .node [])])])]
theorem tree784 : Closed state784 := by
  apply closeTree state784 [] cert784
  · simp
  · decide
def state808 := stateFrom [19, 9, 2, 1, 0] 8673953026 4463624836
def cert808 : SearchTree := .node []
theorem tree808 : Closed state808 := by
  apply closeTree state808 [] cert808
  · simp
  · decide
def state813 := stateFrom [20, 9, 2, 1, 0] 8665762050 4464362116
def cert813 : SearchTree := .node []
theorem tree813 : Closed state813 := by
  apply closeTree state813 [] cert813
  · simp
  · decide
def state818 := stateFrom [21, 9, 2, 1, 0] 8661799170 4465910404
def cert818 : SearchTree := .node []
theorem tree818 : Closed state818 := by
  apply closeTree state818 [] cert818
  · simp
  · decide
def state820 := stateFrom [23, 9, 2, 1, 0] 8660214018 4475329156
def cert820 : SearchTree := .node []
theorem tree820 : Closed state820 := by
  apply closeTree state820 [] cert820
  · simp
  · decide
def state824 := stateFrom [25, 9, 2, 1, 0] 8665762050 4479518340
def cert824 : SearchTree := .node []
theorem tree824 : Closed state824 := by
  apply closeTree state824 [] cert824
  · simp
  · decide
def state826 := stateFrom [28, 9, 2, 1, 0] 8657600770 4731175620
def cert826 : SearchTree := .node []
theorem tree826 : Closed state826 := by
  apply closeTree state826 [] cert826
  · simp
  · decide
def state827 := stateFrom [30, 9, 2, 1, 0] 8927584578 6073352884
def cert827 : SearchTree := .node []
theorem tree827 : Closed state827 := by
  apply closeTree state827 [] cert827
  · simp
  · decide
def state829 := stateFrom [32, 9, 2, 1, 0] 9739176210 6610223756
def cert829 : SearchTree := .node []
theorem tree829 : Closed state829 := by
  apply closeTree state829 [] cert829
  · simp
  · decide
def state830 := stateFrom [9, 2, 1, 0] 8657043714 4462740100
def cert830 : SearchTree := .node [(3, .node []), (6, .node [(10, .node [(30, .node [(29, .node [])])])]), (10, .hole 0), (12, .node []), (15, .node []), (17, .node []), (19, .hole 1), (20, .hole 2), (21, .hole 3), (23, .hole 4), (25, .hole 5), (28, .hole 6), (30, .hole 7), (32, .hole 8)]
theorem tree830 : Closed state830 := by
  apply closeTree state830 [state784, state808, state813, state818, state820, state824, state826, state827, state829] cert830
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree784
    · exact tree808
    · exact tree813
    · exact tree818
    · exact tree820
    · exact tree824
    · exact tree826
    · exact tree827
    · exact tree829
  · decide
def state885 := stateFrom [25, 27, 11, 10, 2, 1, 0] 8623948290 4523085188
def cert885 : SearchTree := .node [(7, .node []), (8, .node []), (24, .node [])]
theorem tree885 : Closed state885 := by
  apply closeTree state885 [] cert885
  · simp
  · decide
def state900 := stateFrom [32, 33, 27, 11, 10, 2, 1, 0] 8623948290 8554298876
def cert900 : SearchTree := .node []
theorem tree900 : Closed state900 := by
  apply closeTree state900 [] cert900
  · simp
  · decide
def state901 := stateFrom [33, 27, 11, 10, 2, 1, 0] 8623948290 6941580748
def cert901 : SearchTree := .node [(8, .node [(15, .node []), (32, .node [(7, .node [])])]), (15, .node []), (24, .node [(32, .node [(7, .node [])])]), (32, .hole 0)]
theorem tree901 : Closed state901 := by
  apply closeTree state901 [state900] cert901
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree900
  · decide
def state902 := stateFrom [27, 11, 10, 2, 1, 0] 8623948290 4521463172
def cert902 : SearchTree := .node [(16, .node [(7, .node [(15, .node [(24, .node [])])]), (15, .node []), (32, .node [])]), (25, .hole 0), (33, .hole 1)]
theorem tree902 : Closed state902 := by
  apply closeTree state902 [state885, state901] cert902
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree885
    · exact tree901
  · decide
def state907 := stateFrom [11, 10, 2, 1, 0] 8623489538 4387245316
def cert907 : SearchTree := .node [(27, .hole 0)]
theorem tree907 : Closed state907 := by
  apply closeTree state907 [state902] cert907
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree902
  · decide
def state942 := stateFrom [23, 10, 2, 1, 0] 8625594882 4391443716
def cert942 : SearchTree := .node []
theorem tree942 : Closed state942 := by
  apply closeTree state942 [] cert942
  · simp
  · decide
def state946 := stateFrom [24, 10, 2, 1, 0] 8628752898 4387245316
def cert946 : SearchTree := .node []
theorem tree946 : Closed state946 := by
  apply closeTree state946 [] cert946
  · simp
  · decide
def state949 := stateFrom [27, 10, 2, 1, 0] 8623620610 4513072516
def cert949 : SearchTree := .node []
theorem tree949 : Closed state949 := by
  apply closeTree state949 [] cert949
  · simp
  · decide
def state950 := stateFrom [29, 10, 2, 1, 0] 8758264450 5184161124
def cert950 : SearchTree := .node []
theorem tree950 : Closed state950 := by
  apply closeTree state950 [] cert950
  · simp
  · decide
def state952 := stateFrom [31, 10, 2, 1, 0] 9162465826 7600080156
def cert952 : SearchTree := .node []
theorem tree952 : Closed state952 := by
  apply closeTree state952 [] cert952
  · simp
  · decide
def state954 := stateFrom [10, 2, 1, 0] 8623489538 4378854660
def cert954 : SearchTree := .node [(3, .node []), (6, .node []), (7, .node []), (11, .hole 0), (13, .node []), (14, .node []), (17, .node []), (19, .node []), (21, .node []), (23, .hole 1), (24, .hole 2), (27, .hole 3), (29, .hole 4), (31, .hole 5)]
theorem tree954 : Closed state954 := by
  apply closeTree state954 [state907, state942, state946, state949, state950, state952] cert954
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree907
    · exact tree942
    · exact tree946
    · exact tree949
    · exact tree950
    · exact tree952
  · decide
def state1030 := stateFrom [12, 11, 2, 1, 0] 8606712834 4341111300
def cert1030 : SearchTree := .node [(19, .node [(17, .node [])]), (26, .node []), (28, .node [(8, .node [])])]
theorem tree1030 : Closed state1030 := by
  apply closeTree state1030 [] cert1030
  · simp
  · decide
def state1045 := stateFrom [19, 11, 2, 1, 0] 8673953026 4337797636
def cert1045 : SearchTree := .node []
theorem tree1045 : Closed state1045 := by
  apply closeTree state1045 [] cert1045
  · simp
  · decide
end E34C.Sorted34
