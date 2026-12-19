import Sorted35Compact78Bundle

namespace E34C.Sorted35
set_option maxRecDepth 10000
def state45565 := stateFrom [25, 5, 7, 0] 8858763396 1108378656
def cert45565 : SearchTree := .node [(3, .node []), (4, .node []), (8, .node []), (12, .node []), (22, .node []), (23, .node []), (26, .node []), (27, .node []), (29, .hole 0), (32, .hole 1)]
theorem tree45565 : Closed state45565 := by
  apply closeTree state45565 [state45561, state45563] cert45565
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree45561
    · exact tree45563
  · decide
def state45591 := stateFrom [26, 5, 7, 0] 8858960004 1142964768
def cert45591 : SearchTree := .node [(3, .node []), (24, .node [])]
theorem tree45591 : Closed state45591 := by
  apply closeTree state45591 [] cert45591
  · simp
  · decide
def state45635 := stateFrom [25, 27, 5, 7, 0] 8859451524 1246111008
def cert45635 : SearchTree := .node []
theorem tree45635 : Closed state45635 := by
  apply closeTree state45635 [] cert45635
  · simp
  · decide
def state45638 := stateFrom [26, 27, 5, 7, 0] 26041434246 1279861536
def cert45638 : SearchTree := .node []
theorem tree45638 : Closed state45638 := by
  apply closeTree state45638 [] cert45638
  · simp
  · decide
def state45640 := stateFrom [29, 27, 5, 7, 0] 8876230788 1749033312
def cert45640 : SearchTree := .node []
theorem tree45640 : Closed state45640 := by
  apply closeTree state45640 [] cert45640
  · simp
  · decide
def state45642 := stateFrom [30, 27, 5, 7, 0] 13187974284 1220555040
def cert45642 : SearchTree := .node []
theorem tree45642 : Closed state45642 := by
  apply closeTree state45642 [] cert45642
  · simp
  · decide
def state45643 := stateFrom [34, 27, 5, 7, 0] 9396322500 18392031522
def cert45643 : SearchTree := .node []
theorem tree45643 : Closed state45643 := by
  apply closeTree state45643 [] cert45643
  · simp
  · decide
def state45644 := stateFrom [27, 5, 7, 0] 8859451524 1212162336
def cert45644 : SearchTree := .node [(3, .node [(29, .node [(11, .node [(13, .node [])]), (24, .node [(13, .node [])])])]), (12, .node []), (16, .node []), (25, .hole 0), (26, .hole 1), (29, .hole 2), (30, .hole 3), (34, .hole 4)]
theorem tree45644 : Closed state45644 := by
  apply closeTree state45644 [state45635, state45638, state45640, state45642, state45643] cert45644
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree45635
    · exact tree45638
    · exact tree45640
    · exact tree45642
    · exact tree45643
  · decide
def state45686 := stateFrom [13, 31, 3, 29, 5, 7, 0] 8929682052 8238599544
def cert45686 : SearchTree := .node [(4, .node []), (6, .node []), (11, .node [(15, .node [])]), (15, .node [])]
theorem tree45686 : Closed state45686 := by
  apply closeTree state45686 [] cert45686
  · simp
  · decide
def state45697 := stateFrom [26, 31, 3, 29, 5, 7, 0] 8929682052 8080939128
def cert45697 : SearchTree := .node [(4, .node []), (17, .node []), (19, .node [])]
theorem tree45697 : Closed state45697 := by
  apply closeTree state45697 [] cert45697
  · simp
  · decide
def state45708 := stateFrom [28, 31, 3, 29, 5, 7, 0] 8929682052 25293773946
def cert45708 : SearchTree := .node [(15, .node []), (19, .node []), (21, .node [])]
theorem tree45708 : Closed state45708 := by
  apply closeTree state45708 [] cert45708
  · simp
  · decide
def state45710 := stateFrom [31, 3, 29, 5, 7, 0] 8929682052 8069843064
def cert45710 : SearchTree := .node [(2, .node [(4, .node []), (11, .node [(15, .node [])]), (15, .node [])]), (13, .hole 0), (26, .hole 1), (28, .hole 2)]
theorem tree45710 : Closed state45710 := by
  apply closeTree state45710 [state45686, state45697, state45708] cert45710
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree45686
    · exact tree45697
    · exact tree45708
  · decide
def state45711 := stateFrom [3, 29, 5, 7, 0] 8929682052 8069843064
def cert45711 : SearchTree := .node [(31, .hole 0)]
theorem tree45711 : Closed state45711 := by
  apply closeTree state45711 [state45710] cert45711
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree45710
  · decide
def state45726 := stateFrom [29, 5, 7, 0] 8862572676 1627392096
def cert45726 : SearchTree := .node [(1, .node []), (3, .hole 0), (25, .node []), (27, .node []), (31, .node [])]
theorem tree45726 : Closed state45726 := by
  apply closeTree state45726 [state45711] cert45726
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree45711
  · decide
def state45780 := stateFrom [30, 5, 7, 0] 8866762884 1107297312
def cert45780 : SearchTree := .node [(3, .node []), (16, .node []), (17, .node []), (18, .node []), (21, .node []), (26, .node []), (32, .node [])]
theorem tree45780 : Closed state45780 := by
  apply closeTree state45780 [] cert45780
  · simp
  · decide
def state45832 := stateFrom [29, 31, 5, 7, 0] 8875149444 3829408368
def cert45832 : SearchTree := .node []
theorem tree45832 : Closed state45832 := by
  apply closeTree state45832 [] cert45832
  · simp
  · decide
def state45836 := stateFrom [31, 5, 7, 0] 8875149444 3288334896
def cert45836 : SearchTree := .node [(3, .node [(16, .node [(2, .node []), (13, .node [(26, .node [])])])]), (12, .node []), (16, .node []), (17, .node []), (29, .hole 0)]
theorem tree45836 : Closed state45836 := by
  apply closeTree state45836 [state45832] cert45836
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree45832
  · decide
def state45908 := stateFrom [18, 22, 15, 32, 5, 7, 0] 8892318852 7674587448
def cert45908 : SearchTree := .node [(1, .node []), (11, .node []), (16, .node [])]
theorem tree45908 : Closed state45908 := by
  apply closeTree state45908 [] cert45908
  · simp
  · decide
def state45920 := stateFrom [28, 22, 15, 32, 5, 7, 0] 8892318852 8203071864
def cert45920 : SearchTree := .node [(11, .node []), (21, .node [])]
theorem tree45920 : Closed state45920 := by
  apply closeTree state45920 [] cert45920
  · simp
  · decide
def state45922 := stateFrom [22, 15, 32, 5, 7, 0] 8892318852 5508210984
def cert45922 : SearchTree := .node [(2, .node [(19, .node [(27, .node [])]), (27, .node [])]), (10, .node [(27, .node [])]), (18, .hole 0), (28, .hole 1)]
theorem tree45922 : Closed state45922 := by
  apply closeTree state45922 [state45908, state45920] cert45922
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree45908
    · exact tree45920
  · decide
def state45926 := stateFrom [15, 32, 5, 7, 0] 8892318852 5504008488
def cert45926 : SearchTree := .node [(22, .hole 0)]
theorem tree45926 : Closed state45926 := by
  apply closeTree state45926 [state45922] cert45926
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree45922
  · decide
def state45942 := stateFrom [32, 5, 7, 0] 8891925636 5502927144
def cert45942 : SearchTree := .node [(1, .node []), (3, .node []), (4, .node []), (12, .node []), (15, .hole 0), (22, .node []), (30, .node []), (34, .node [])]
theorem tree45942 : Closed state45942 := by
  apply closeTree state45942 [state45926] cert45942
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    exact tree45926
  · decide
def state45992 := stateFrom [26, 34, 5, 7, 0] 8994701700 18858181218
def cert45992 : SearchTree := .node []
theorem tree45992 : Closed state45992 := by
  apply closeTree state45992 [] cert45992
  · simp
  · decide
def state45995 := stateFrom [32, 34, 5, 7, 0] 8992588164 23119004778
def cert45995 : SearchTree := .node []
theorem tree45995 : Closed state45995 := by
  apply closeTree state45995 [] cert45995
  · simp
  · decide
def state45996 := stateFrom [34, 5, 7, 0] 8992588164 18790482018
def cert45996 : SearchTree := .node [(1, .node [(32, .node [(2, .node [(10, .node [])]), (31, .node [(23, .node [])])])]), (13, .node []), (19, .node []), (26, .hole 0), (32, .hole 1)]
theorem tree45996 : Closed state45996 := by
  apply closeTree state45996 [state45992, state45995] cert45996
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact tree45992
    · exact tree45995
  · decide
def state45997 := stateFrom [5, 7, 0] 8858370180 1073741856
def cert45997 : SearchTree := .node [(8, .node [(12, .node []), (15, .node [])]), (9, .hole 0), (10, .hole 1), (11, .hole 2), (13, .hole 3), (14, .hole 4), (15, .hole 5), (16, .hole 6), (17, .hole 7), (18, .hole 8), (19, .node [(17, .node []), (31, .node [])]), (20, .hole 9), (22, .hole 10), (23, .hole 11), (24, .hole 12), (25, .hole 13), (26, .hole 14), (27, .hole 15), (29, .hole 16), (30, .hole 17), (31, .hole 18), (32, .hole 19), (34, .hole 20)]
theorem tree45997 : Closed state45997 := by
  apply closeTree state45997 [state44362, state44506, state44563, state44635, state44903, state44971, state45091, state45124, state45188, state45340, state45384, state45425, state45504, state45565, state45591, state45644, state45726, state45780, state45836, state45942, state45996] cert45997
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tree44362
    · exact tree44506
    · exact tree44563
    · exact tree44635
    · exact tree44903
    · exact tree44971
    · exact tree45091
    · exact tree45124
    · exact tree45188
    · exact tree45340
    · exact tree45384
    · exact tree45425
    · exact tree45504
    · exact tree45565
    · exact tree45591
    · exact tree45644
    · exact tree45726
    · exact tree45780
    · exact tree45836
    · exact tree45942
    · exact tree45996
  · decide
def state45999 := stateFrom [7, 0] 268435584 0
def cert45999 : SearchTree := .node [(1, .hole 0), (2, .hole 1), (3, .hole 2), (4, .hole 3), (5, .hole 4), (14, .node [])]
theorem tree45999 : Closed state45999 := by
  apply closeTree state45999 [state39682, state41235, state42732, state44228, state45997] cert45999
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tree39682
    · exact tree41235
    · exact tree42732
    · exact tree44228
    · exact tree45997
  · decide
def state46000 := stateFrom [0] 0 0
def cert46000 : SearchTree := .node [(1, .hole 0), (5, .hole 1), (7, .hole 2)]
theorem tree46000 : Closed state46000 := by
  apply closeTree state46000 [state27850, state38048, state45999] cert46000
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact tree27850
    · exact tree38048
    · exact tree45999
  · decide
end E34C.Sorted35
