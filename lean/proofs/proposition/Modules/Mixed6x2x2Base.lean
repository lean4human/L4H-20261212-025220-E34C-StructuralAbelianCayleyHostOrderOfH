import MixedGroup
import EncodedSplit

namespace E34C.Mixed6x2x2
def factors : List ℕ := [6, 2, 2]
instance factorNonZero (i : Fin factors.length) : NeZero (factors.get i) :=
  factor_pos_neZero factors (by simp [factors]) i
abbrev A := MixedGroup factors
def vs : List A := mixedValues factors
def decode := mixedDecode factors
def code := mixedCode factors
def diff := mixedDiff factors
def all := List.range 24
theorem all_mem : ∀ x : A, x ∈ vs := by decide
theorem nodup : vs.Nodup := by decide
theorem code_inj : Function.Injective code := by intro x y; revert x y; decide
theorem code_bound : ∀ a : A, code a < 24 := by decide
theorem decode_code : ∀ a : Fin 24, code (decode a) = a := by decide
theorem diff_code : ∀ a b : A, diff (code a) (code b) = code (a-b) := by decide
theorem vs_code : vs.map code = all := by decide
theorem zero_code : code (0 : A) = 0 := by decide
def amap0 : List ℕ := [0, 14, 1, 15, 18, 4, 19, 5, 8, 22, 9, 23, 2, 12, 3, 13, 16, 6, 17, 7, 10, 20, 11, 21]
theorem ok0 : ValidCode 24 diff (listCode amap0) := by decide
def amap1 : List ℕ := [0, 3, 1, 2, 4, 7, 5, 6, 8, 11, 9, 10, 12, 15, 13, 14, 16, 19, 17, 18, 20, 23, 21, 22]
theorem ok1 : ValidCode 24 diff (listCode amap1) := by decide
def amap2 : List ℕ := [0, 12, 2, 14, 9, 21, 11, 23, 16, 4, 18, 6, 1, 13, 3, 15, 8, 20, 10, 22, 17, 5, 19, 7]
theorem ok2 : ValidCode 24 diff (listCode amap2) := by decide
def amap3 : List ℕ := [0, 1, 14, 15, 10, 11, 20, 21, 16, 17, 6, 7, 2, 3, 12, 13, 8, 9, 22, 23, 18, 19, 4, 5]
theorem ok3 : ValidCode 24 diff (listCode amap3) := by decide
def amap4 : List ℕ := [0, 1, 3, 2, 6, 7, 5, 4, 8, 9, 11, 10, 14, 15, 13, 12, 16, 17, 19, 18, 22, 23, 21, 20]
theorem ok4 : ValidCode 24 diff (listCode amap4) := by decide
def amap5 : List ℕ := [0, 1, 14, 15, 5, 4, 19, 18, 8, 9, 22, 23, 13, 12, 3, 2, 16, 17, 6, 7, 21, 20, 11, 10]
theorem ok5 : ValidCode 24 diff (listCode amap5) := by decide
def amap6 : List ℕ := [0, 1, 2, 3, 21, 20, 23, 22, 16, 17, 18, 19, 13, 12, 15, 14, 8, 9, 10, 11, 5, 4, 7, 6]
theorem ok6 : ValidCode 24 diff (listCode amap6) := by decide
def amap7 : List ℕ := [0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11, 14, 15, 12, 13, 16, 17, 18, 19, 22, 23, 20, 21]
theorem ok7 : ValidCode 24 diff (listCode amap7) := by decide
def amap8 : List ℕ := [0, 1, 2, 3, 5, 4, 7, 6, 8, 9, 10, 11, 13, 12, 15, 14, 16, 17, 18, 19, 21, 20, 23, 22]
theorem ok8 : ValidCode 24 diff (listCode amap8) := by decide
def amap9 : List ℕ := [0, 1, 2, 3, 20, 21, 22, 23, 16, 17, 18, 19, 12, 13, 14, 15, 8, 9, 10, 11, 4, 5, 6, 7]
theorem ok9 : ValidCode 24 diff (listCode amap9) := by decide
def amap10 : List ℕ := [0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 11, 10, 12, 13, 15, 14, 16, 17, 19, 18, 20, 21, 23, 22]
theorem ok10 : ValidCode 24 diff (listCode amap10) := by decide
def amap11 : List ℕ := [0, 1, 14, 15, 4, 5, 18, 19, 8, 9, 22, 23, 12, 13, 2, 3, 16, 17, 6, 7, 20, 21, 10, 11]
theorem ok11 : ValidCode 24 diff (listCode amap11) := by decide
def amap12 : List ℕ := [0, 1, 14, 15, 18, 19, 4, 5, 8, 9, 22, 23, 2, 3, 12, 13, 16, 17, 6, 7, 10, 11, 20, 21]
theorem ok12 : ValidCode 24 diff (listCode amap12) := by decide
def amap13 : List ℕ := [0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 11, 10, 13, 12, 14, 15, 16, 17, 19, 18, 21, 20, 22, 23]
theorem ok13 : ValidCode 24 diff (listCode amap13) := by decide
def amap14 : List ℕ := [0, 14, 1, 15, 4, 18, 5, 19, 8, 22, 9, 23, 12, 2, 13, 3, 16, 6, 17, 7, 20, 10, 21, 11]
theorem ok14 : ValidCode 24 diff (listCode amap14) := by decide
def mapTable : List (ℕ × List ℕ) := [(0, amap0), (1, amap1), (2, amap2), (3, amap3), (4, amap4), (5, amap5), (6, amap6), (7, amap7), (8, amap8), (9, amap9), (10, amap10), (11, amap11), (12, amap12), (13, amap13), (14, amap14)]
theorem mapTable_valid (p : ℕ × List ℕ) (hp : p ∈ mapTable) : ValidCode 24 diff (listCode p.2) := by
  simp only [mapTable,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok0
  · exact ok1
  · exact ok2
  · exact ok3
  · exact ok4
  · exact ok5
  · exact ok6
  · exact ok7
  · exact ok8
  · exact ok9
  · exact ok10
  · exact ok11
  · exact ok12
  · exact ok13
  · exact ok14
def autTable : List (List ℕ × List ℕ) := [
  ([0], [0, 1, 2]),
  ([1, 0], [3, 4, 5]),
  ([2, 1, 0], [6, 7, 8]),
  ([8, 2, 1, 0], [8, 7]),
  ([11, 8, 2, 1, 0], [8, 7]),
  ([9, 2, 1, 0], [8, 7]),
  ([10, 9, 2, 1, 0], [8, 7]),
  ([10, 2, 1, 0], [8, 7]),
  ([9, 10, 2, 1, 0], [8, 7]),
  ([17, 10, 2, 1, 0], [8, 7]),
  ([11, 2, 1, 0], [8, 7]),
  ([8, 11, 2, 1, 0], [8, 7]),
  ([12, 2, 1, 0], [9]),
  ([15, 12, 2, 1, 0], [9]),
  ([4, 1, 0], [10, 11]),
  ([8, 4, 1, 0], [10, 11]),
  ([13, 8, 4, 1, 0], [10, 11]),
  ([12, 4, 1, 0], [10, 11]),
  ([9, 12, 4, 1, 0], [10, 11]),
  ([17, 12, 4, 1, 0], [10, 11]),
  ([13, 4, 1, 0], [10, 11]),
  ([16, 13, 4, 1, 0], [10, 11]),
  ([16, 4, 1, 0], [10, 11]),
  ([13, 16, 4, 1, 0], [10, 11]),
  ([17, 4, 1, 0], [10, 11]),
  ([12, 17, 4, 1, 0], [10, 11]),
  ([20, 4, 1, 0], [10, 11]),
  ([9, 20, 4, 1, 0], [10, 11]),
  ([13, 20, 4, 1, 0], [10, 11]),
  ([17, 20, 4, 1, 0], [10, 11]),
  ([8, 1, 0], [12, 13]),
  ([2, 8, 1, 0], [8, 7]),
  ([11, 2, 8, 1, 0], [8, 7]),
  ([4, 8, 1, 0], [10, 11]),
  ([13, 4, 8, 1, 0], [10, 11]),
  ([10, 8, 1, 0], [8, 7]),
  ([3, 10, 8, 1, 0], [8, 7]),
  ([16, 8, 1, 0], [12, 13]),
  ([2, 16, 8, 1, 0], [8, 7]),
  ([9, 1, 0], [12, 13]),
  ([2, 9, 1, 0], [8, 7]),
  ([10, 2, 9, 1, 0], [8, 7]),
  ([10, 9, 1, 0], [8, 7]),
  ([2, 10, 9, 1, 0], [8, 7]),
  ([4, 0], [1, 14]),
  ([1, 4, 0], [10, 11]),
  ([8, 1, 4, 0], [10, 11]),
  ([12, 8, 1, 4, 0], [10, 11]),
  ([13, 8, 1, 4, 0], [10, 11]),
  ([9, 1, 4, 0], [10, 11]),
  ([12, 9, 1, 4, 0], [10, 11]),
  ([13, 9, 1, 4, 0], [10, 11]),
  ([12, 1, 4, 0], [10, 11]),
  ([17, 12, 1, 4, 0], [10, 11]),
  ([13, 1, 4, 0], [10, 11]),
  ([16, 13, 1, 4, 0], [10, 11]),
  ([16, 1, 4, 0], [10, 11]),
  ([13, 16, 1, 4, 0], [10, 11]),
  ([17, 1, 4, 0], [10, 11]),
  ([12, 17, 1, 4, 0], [10, 11]),
  ([5, 4, 0], [10, 11]),
  ([8, 5, 4, 0], [10, 11]),
  ([9, 8, 5, 4, 0], [10, 11]),
  ([12, 8, 5, 4, 0], [10, 11]),
  ([12, 5, 4, 0], [10, 11]),
  ([13, 12, 5, 4, 0], [10, 11]),
  ([13, 5, 4, 0], [10, 11]),
  ([12, 13, 5, 4, 0], [10, 11]),
  ([16, 5, 4, 0], [10, 11]),
  ([17, 16, 5, 4, 0], [10, 11]),
  ([17, 5, 4, 0], [10, 11]),
  ([9, 17, 5, 4, 0], [10, 11]),
  ([16, 17, 5, 4, 0], [10, 11]),
  ([21, 17, 5, 4, 0], [10, 11]),
  ([21, 5, 4, 0], [10, 11]),
  ([12, 21, 5, 4, 0], [10, 11]),
  ([8, 4, 0], [1, 14]),
  ([1, 8, 4, 0], [10, 11]),
  ([12, 1, 8, 4, 0], [10, 11]),
  ([13, 1, 8, 4, 0], [10, 11]),
  ([5, 8, 4, 0], [10, 11]),
  ([9, 5, 8, 4, 0], [10, 11]),
  ([12, 5, 8, 4, 0], [10, 11]),
  ([9, 8, 4, 0], [10, 11]),
  ([12, 9, 8, 4, 0], [10, 11]),
  ([13, 9, 8, 4, 0], [10, 11]),
  ([16, 8, 4, 0], [1, 14]),
  ([1, 16, 8, 4, 0], [10, 11]),
  ([9, 4, 0], [10, 11]),
  ([1, 9, 4, 0], [10, 11]),
  ([12, 1, 9, 4, 0], [10, 11]),
  ([13, 1, 9, 4, 0], [10, 11]),
  ([8, 9, 4, 0], [10, 11]),
  ([12, 8, 9, 4, 0], [10, 11]),
  ([13, 8, 9, 4, 0], [10, 11]),
  ([16, 9, 4, 0], [10, 11]),
  ([13, 16, 9, 4, 0], [10, 11]),
  ([17, 9, 4, 0], [10, 11]),
  ([12, 17, 9, 4, 0], [10, 11]),
  ([12, 4, 0], [1, 14]),
  ([1, 12, 4, 0], [10, 11]),
  ([17, 1, 12, 4, 0], [10, 11]),
  ([5, 12, 4, 0], [10, 11]),
  ([13, 5, 12, 4, 0], [10, 11]),
  ([16, 4, 0], [1, 14]),
  ([1, 16, 4, 0], [10, 11]),
  ([13, 1, 16, 4, 0], [10, 11]),
  ([5, 16, 4, 0], [10, 11]),
  ([17, 5, 16, 4, 0], [10, 11]),
  ([8, 16, 4, 0], [1, 14]),
  ([1, 8, 16, 4, 0], [10, 11]),
  ([9, 16, 4, 0], [10, 11]),
  ([13, 9, 16, 4, 0], [10, 11]),
  ([8, 0], [0, 1]),
  ([1, 8, 0], [12, 13]),
  ([2, 1, 8, 0], [8, 7]),
  ([11, 2, 1, 8, 0], [8, 7]),
  ([19, 2, 1, 8, 0], [8, 7]),
  ([10, 1, 8, 0], [8, 7]),
  ([3, 10, 1, 8, 0], [8, 7]),
  ([9, 8, 0], [12, 13]),
  ([2, 9, 8, 0], [8, 7]),
  ([3, 2, 9, 8, 0], [8, 7]),
  ([10, 9, 8, 0], [8, 7]),
  ([11, 10, 9, 8, 0], [8, 7]),
  ([17, 10, 9, 8, 0], [8, 7]),
  ([18, 10, 9, 8, 0], [8, 7]),
]
def actionIds (p : MaskPartial ℕ) : List ℕ :=
  (autTable.lookup (p.labels.map Prod.snd)).getD []
def actions (p : MaskPartial ℕ) : List (ℕ → ℕ) :=
  (mapTable.filter fun a => (actionIds p).contains a.1).map fun a => listCode a.2
theorem actions_valid (p : MaskPartial ℕ) (g : ℕ → ℕ) (hg : g ∈ actions p) :
    ∃ e : A ≃+ A, ∀ a, g (code a) = code (e a) := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
  exact equiv_of_code 24 code decode code_inj code_bound decode_code diff diff_code _
    (mapTable_valid a (List.mem_filter.mp ha).1)
def choices := encodedMinChoices all actions
end E34C.Mixed6x2x2
