import Sorted12x2Compact2Bundle

namespace E34C.Sorted12x2
set_option maxRecDepth 10000
def state809 := stateFrom [6, 0] 262208 0
def cert809 : SearchTree := .node [(1, .node [(12, .node []), (13, .node [])]), (2, .hole 0), (3, .hole 1), (4, .hole 2), (5, .hole 3), (7, .hole 4), (8, .hole 5), (12, .node [(14, .node [(20, .node [])])]), (14, .node [])]
theorem tree809 : Closed state809 := by
  apply closeTree state809 [state700, state731, state750, state782, state795, state804] cert809
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree700
    · exact tree731
    · exact tree750
    · exact tree782
    · exact tree795
    · exact tree804
  · decide
def state823 := stateFrom [13, 1, 8, 0] 2294560 12290
def cert823 : SearchTree := .node [(4, .node [(20, .node [])]), (20, .node [])]
theorem tree823 : Closed state823 := by
  apply closeTree state823 [] cert823
  · simp
  · decide
def state825 := stateFrom [20, 1, 8, 0] 201472 3145778
def cert825 : SearchTree := .node [(13, .node [])]
theorem tree825 : Closed state825 := by
  apply closeTree state825 [] cert825
  · simp
  · decide
def state827 := stateFrom [21, 1, 8, 0] 205568 3145778
def cert827 : SearchTree := .node [(12, .node [])]
theorem tree827 : Closed state827 := by
  apply closeTree state827 [] cert827
  · simp
  · decide
def state828 := stateFrom [1, 8, 0] 197376 2
def cert828 : SearchTree := .node [(2, .node []), (6, .node []), (10, .node []), (12, .node [(5, .node [(21, .node [])]), (21, .node [])]), (13, .hole 0), (20, .hole 1), (21, .hole 2)]
theorem tree828 : Closed state828 := by
  apply closeTree state828 [state823, state825, state827] cert828
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree823
    · exact tree825
    · exact tree827
  · decide
def state847 := stateFrom [22, 2, 8, 0] 345408 5242900
def cert847 : SearchTree := .node [(12, .node [])]
theorem tree847 : Closed state847 := by
  apply closeTree state847 [] cert847
  · simp
  · decide
def state848 := stateFrom [2, 8, 0] 328000 4194308
def cert848 : SearchTree := .node [(3, .node []), (9, .node []), (12, .node []), (14, .node [(10, .node []), (20, .node []), (22, .node [])]), (22, .hole 0)]
theorem tree848 : Closed state848 := by
  apply closeTree state848 [state847] cert848
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree847
  · decide
def state864 := stateFrom [18, 6, 8, 0] 4277508 266304
def cert864 : SearchTree := .node [(4, .node [(20, .node [])]), (20, .node [])]
theorem tree864 : Closed state864 := by
  apply closeTree state864 [] cert864
  · simp
  · decide
def state867 := stateFrom [20, 6, 8, 0] 4264196 1328208
def cert867 : SearchTree := .node [(4, .node []), (18, .node [])]
theorem tree867 : Closed state867 := by
  apply closeTree state867 [] cert867
  · simp
  · decide
def state868 := stateFrom [6, 8, 0] 4260100 262208
def cert868 : SearchTree := .node [(7, .node []), (9, .node []), (10, .node [(18, .node [])]), (12, .node [(14, .node [])]), (18, .hole 0), (20, .hole 1)]
theorem tree868 : Closed state868 := by
  apply closeTree state868 [state864, state867] cert868
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree864
    · exact tree867
  · decide
def state878 := stateFrom [20, 9, 8, 0] 69890 1188368
def cert878 : SearchTree := .node [(4, .node []), (17, .node []), (21, .node [])]
theorem tree878 : Closed state878 := by
  apply closeTree state878 [] cert878
  · simp
  · decide
def state883 := stateFrom [21, 9, 8, 0] 73986 2232864
def cert883 : SearchTree := .node [(5, .node []), (17, .node []), (20, .node [])]
theorem tree883 : Closed state883 := by
  apply closeTree state883 [] cert883
  · simp
  · decide
def state884 := stateFrom [9, 8, 0] 65794 131584
def cert884 : SearchTree := .node [(10, .node []), (12, .node [(13, .node [])]), (13, .node [(12, .node [])]), (20, .hole 0), (21, .hole 1)]
theorem tree884 : Closed state884 := by
  apply closeTree state884 [state878, state883] cert884
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree878
    · exact tree883
  · decide
def state896 := stateFrom [8, 0] 65792 0
def cert896 : SearchTree := .node [(1, .hole 0), (2, .hole 1), (6, .hole 2), (9, .hole 3), (10, .node [(11, .node []), (14, .node [(12, .node [])]), (20, .node [(18, .node [])])]), (12, .node []), (20, .node [])]
theorem tree896 : Closed state896 := by
  apply closeTree state896 [state828, state848, state868, state884] cert896
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree828
    · exact tree848
    · exact tree868
    · exact tree884
  · decide
def state910 := stateFrom [9, 1, 12, 0] 2109472 197378
def cert910 : SearchTree := .node [(4, .node []), (20, .node [])]
theorem tree910 : Closed state910 := by
  apply closeTree state910 [] cert910
  · simp
  · decide
def state911 := stateFrom [1, 12, 0] 12288 2
def cert911 : SearchTree := .node [(2, .node [(15, .node [])]), (4, .node [(17, .node [])]), (5, .node [(16, .node [])]), (8, .node [(21, .node [])]), (9, .hole 0)]
theorem tree911 : Closed state911 := by
  apply closeTree state911 [state910] cert911
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree910
  · decide
def state924 := stateFrom [9, 2, 12, 0] 2118688 4850308
def cert924 : SearchTree := .node []
theorem tree924 : Closed state924 := by
  apply closeTree state924 [] cert924
  · simp
  · decide
def state926 := stateFrom [11, 2, 12, 0] 8410120 4360708
def cert926 : SearchTree := .node [(1, .node [])]
theorem tree926 : Closed state926 := by
  apply closeTree state926 [] cert926
  · simp
  · decide
def state927 := stateFrom [20, 2, 12, 0] 87296 5505108
def cert927 : SearchTree := .node []
theorem tree927 : Closed state927 := by
  apply closeTree state927 [] cert927
  · simp
  · decide
def state933 := stateFrom [22, 2, 12, 0] 21504 5242900
def cert933 : SearchTree := .node [(1, .node []), (8, .node []), (16, .node [])]
theorem tree933 : Closed state933 := by
  apply closeTree state933 [] cert933
  · simp
  · decide
def state934 := stateFrom [2, 12, 0] 21504 4194308
def cert934 : SearchTree := .node [(3, .node [(13, .node []), (16, .node []), (17, .node [])]), (4, .node [(18, .node [])]), (5, .node []), (8, .node []), (9, .hole 0), (11, .hole 1), (20, .hole 2), (22, .hole 3)]
theorem tree934 : Closed state934 := by
  apply closeTree state934 [state924, state926, state927, state933] cert934
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree924
    · exact tree926
    · exact tree927
    · exact tree933
  · decide
def state951 := stateFrom [21, 5, 12, 0] 135680 2162976
def cert951 : SearchTree := .node [(1, .node []), (4, .node []), (20, .node [])]
theorem tree951 : Closed state951 := by
  apply closeTree state951 [] cert951
  · simp
  · decide
def state952 := stateFrom [5, 12, 0] 135680 2097184
def cert952 : SearchTree := .node [(8, .node [(1, .node [])]), (10, .node []), (13, .node [(4, .node []), (20, .node [])]), (16, .node [(1, .node [])]), (21, .hole 0)]
theorem tree952 : Closed state952 := by
  apply closeTree state952 [state951] cert952
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree951
  · decide
def state957 := stateFrom [8, 12, 0] 1052688 65792
def cert957 : SearchTree := .node [(9, .node [(13, .node [])]), (16, .node [(1, .node [])])]
theorem tree957 : Closed state957 := by
  apply closeTree state957 [] cert957
  · simp
  · decide
def state958 := stateFrom [12, 0] 4096 0
def cert958 : SearchTree := .node [(1, .hole 0), (2, .hole 1), (4, .node [(5, .node [(13, .node [])]), (10, .node [])]), (5, .hole 2), (8, .hole 3)]
theorem tree958 : Closed state958 := by
  apply closeTree state958 [state911, state934, state952, state957] cert958
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tree911
    · exact tree934
    · exact tree952
    · exact tree957
  · decide
def state959 := stateFrom [0] 0 0
def cert959 : SearchTree := .node [(1, .hole 0), (2, .hole 1), (4, .hole 2), (5, .hole 3), (6, .hole 4), (8, .hole 5), (12, .hole 6)]
theorem tree959 : Closed state959 := by
  apply closeTree state959 [state138, state409, state498, state676, state809, state896, state958] cert959
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree138
    · exact tree409
    · exact tree498
    · exact tree676
    · exact tree809
    · exact tree896
    · exact tree958
  · decide
end E34C.Sorted12x2
