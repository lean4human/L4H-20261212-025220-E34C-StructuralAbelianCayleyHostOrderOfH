import MixedGroup
import EncodedSplit

namespace E34C.Mixed3x3x3
def factors : List ℕ := [3, 3, 3]
instance factorNonZero (i : Fin factors.length) : NeZero (factors.get i) :=
  factor_pos_neZero factors (by simp [factors]) i
abbrev A := MixedGroup factors
def vs : List A := mixedValues factors
def decode := mixedDecode factors
def code := mixedCode factors
def diff := mixedDiff factors
def all := List.range 27
theorem all_mem : ∀ x : A, x ∈ vs := by decide
theorem nodup : vs.Nodup := by decide
theorem code_inj : Function.Injective code := by intro x y; revert x y; decide
theorem code_bound : ∀ a : A, code a < 27 := by decide
theorem decode_code : ∀ a : Fin 27, code (decode a) = a := by decide
theorem diff_code : ∀ a b : A, diff (code a) (code b) = code (a-b) := by decide
theorem vs_code : vs.map code = all := by decide
theorem zero_code : code (0 : A) = 0 := by decide
def amap0 : List ℕ := [0, 15, 21, 1, 16, 22, 2, 17, 23, 3, 9, 24, 4, 10, 25, 5, 11, 26, 6, 12, 18, 7, 13, 19, 8, 14, 20]
theorem ok0 : ValidCode 27 diff (listCode amap0) := by decide
def amap1 : List ℕ := [0, 2, 1, 3, 5, 4, 6, 8, 7, 9, 11, 10, 12, 14, 13, 15, 17, 16, 18, 20, 19, 21, 23, 22, 24, 26, 25]
theorem ok1 : ValidCode 27 diff (listCode amap1) := by decide
def amap2 : List ℕ := [0, 5, 7, 1, 3, 8, 2, 4, 6, 9, 14, 16, 10, 12, 17, 11, 13, 15, 18, 23, 25, 19, 21, 26, 20, 22, 24]
theorem ok2 : ValidCode 27 diff (listCode amap2) := by decide
def amap3 : List ℕ := [0, 1, 2, 15, 16, 17, 21, 22, 23, 3, 4, 5, 9, 10, 11, 24, 25, 26, 6, 7, 8, 12, 13, 14, 18, 19, 20]
theorem ok3 : ValidCode 27 diff (listCode amap3) := by decide
def amap4 : List ℕ := [0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 10, 11, 15, 16, 17, 12, 13, 14, 18, 19, 20, 24, 25, 26, 21, 22, 23]
theorem ok4 : ValidCode 27 diff (listCode amap4) := by decide
def amap5 : List ℕ := [0, 1, 2, 5, 3, 4, 7, 8, 6, 9, 10, 11, 14, 12, 13, 16, 17, 15, 18, 19, 20, 23, 21, 22, 25, 26, 24]
theorem ok5 : ValidCode 27 diff (listCode amap5) := by decide
def amap6 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 9, 13, 14, 12, 16, 17, 15, 20, 18, 19, 23, 21, 22, 26, 24, 25]
theorem ok6 : ValidCode 27 diff (listCode amap6) := by decide
def amap7 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 15, 16, 17, 9, 10, 11, 12, 13, 14, 21, 22, 23, 24, 25, 26, 18, 19, 20]
theorem ok7 : ValidCode 27 diff (listCode amap7) := by decide
def amap8 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 18, 19, 20, 21, 22, 23, 24, 25, 26, 9, 10, 11, 12, 13, 14, 15, 16, 17]
theorem ok8 : ValidCode 27 diff (listCode amap8) := by decide
def amap9 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 9, 10, 14, 12, 13, 17, 15, 16, 19, 20, 18, 22, 23, 21, 25, 26, 24]
theorem ok9 : ValidCode 27 diff (listCode amap9) := by decide
def mapTable : List (ℕ × List ℕ) := [(0, amap0), (1, amap1), (2, amap2), (3, amap3), (4, amap4), (5, amap5), (6, amap6), (7, amap7), (8, amap8), (9, amap9)]
theorem mapTable_valid (p : ℕ × List ℕ) (hp : p ∈ mapTable) : ValidCode 27 diff (listCode p.2) := by
  simp only [mapTable,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
def autTable : List (List ℕ × List ℕ) := [
  ([0], [0, 1, 2]),
  ([1, 0], [3, 4, 5]),
  ([3, 1, 0], [6, 7, 8, 9]),
  ([6, 3, 1, 0], [6, 7, 8, 9]),
]
def actionIds (p : MaskPartial ℕ) : List ℕ :=
  (autTable.lookup (p.labels.map Prod.snd)).getD []
def actions (p : MaskPartial ℕ) : List (ℕ → ℕ) :=
  (mapTable.filter fun a => (actionIds p).contains a.1).map fun a => listCode a.2
theorem actions_valid (p : MaskPartial ℕ) (g : ℕ → ℕ) (hg : g ∈ actions p) :
    ∃ e : A ≃+ A, ∀ a, g (code a) = code (e a) := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
  exact equiv_of_code 27 code decode code_inj code_bound decode_code diff diff_code _
    (mapTable_valid a (List.mem_filter.mp ha).1)
def choices := encodedMinChoices all actions
end E34C.Mixed3x3x3
