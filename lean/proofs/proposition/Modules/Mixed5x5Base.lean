import MixedGroup
import EncodedSplit

namespace E34C.Mixed5x5
def factors : List ℕ := [5, 5]
instance factorNonZero (i : Fin factors.length) : NeZero (factors.get i) :=
  factor_pos_neZero factors (by simp [factors]) i
abbrev A := MixedGroup factors
def vs : List A := mixedValues factors
def decode := mixedDecode factors
def code := mixedCode factors
def diff := mixedDiff factors
def all := List.range 25
theorem all_mem : ∀ x : A, x ∈ vs := by decide
theorem nodup : vs.Nodup := by decide
theorem code_inj : Function.Injective code := by intro x y; revert x y; decide
theorem code_bound : ∀ a : A, code a < 25 := by decide
theorem decode_code : ∀ a : Fin 25, code (decode a) = a := by decide
theorem diff_code : ∀ a b : A, diff (code a) (code b) = code (a-b) := by decide
theorem vs_code : vs.map code = all := by decide
theorem zero_code : code (0 : A) = 0 := by decide
def amap0 : List ℕ := [0, 9, 13, 17, 21, 1, 5, 14, 18, 22, 2, 6, 10, 19, 23, 3, 7, 11, 15, 24, 4, 8, 12, 16, 20]
theorem ok0 : ValidCode 25 diff (listCode amap0) := by decide
def amap1 : List ℕ := [0, 2, 4, 1, 3, 5, 7, 9, 6, 8, 10, 12, 14, 11, 13, 15, 17, 19, 16, 18, 20, 22, 24, 21, 23]
theorem ok1 : ValidCode 25 diff (listCode amap1) := by decide
def amap2 : List ℕ := [0, 3, 1, 4, 2, 5, 8, 6, 9, 7, 10, 13, 11, 14, 12, 15, 18, 16, 19, 17, 20, 23, 21, 24, 22]
theorem ok2 : ValidCode 25 diff (listCode amap2) := by decide
def amap3 : List ℕ := [0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 12, 13, 14, 10, 11, 18, 19, 15, 16, 17, 24, 20, 21, 22, 23]
theorem ok3 : ValidCode 25 diff (listCode amap3) := by decide
def amap4 : List ℕ := [0, 1, 2, 3, 4, 9, 5, 6, 7, 8, 13, 14, 10, 11, 12, 17, 18, 19, 15, 16, 21, 22, 23, 24, 20]
theorem ok4 : ValidCode 25 diff (listCode amap4) := by decide
def amap5 : List ℕ := [0, 1, 2, 3, 4, 10, 11, 12, 13, 14, 20, 21, 22, 23, 24, 5, 6, 7, 8, 9, 15, 16, 17, 18, 19]
theorem ok5 : ValidCode 25 diff (listCode amap5) := by decide
def amap6 : List ℕ := [0, 1, 2, 3, 4, 15, 16, 17, 18, 19, 5, 6, 7, 8, 9, 20, 21, 22, 23, 24, 10, 11, 12, 13, 14]
theorem ok6 : ValidCode 25 diff (listCode amap6) := by decide
def mapTable : List (ℕ × List ℕ) := [(0, amap0), (1, amap1), (2, amap2), (3, amap3), (4, amap4), (5, amap5), (6, amap6)]
theorem mapTable_valid (p : ℕ × List ℕ) (hp : p ∈ mapTable) : ValidCode 25 diff (listCode p.2) := by
  simp only [mapTable,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok0
  · exact ok1
  · exact ok2
  · exact ok3
  · exact ok4
  · exact ok5
  · exact ok6
def autTable : List (List ℕ × List ℕ) := [
  ([0], [0, 1, 2]),
  ([1, 0], [3, 4, 5, 6]),
  ([2, 1, 0], [3, 4, 5, 6]),
]
def actionIds (p : MaskPartial ℕ) : List ℕ :=
  (autTable.lookup (p.labels.map Prod.snd)).getD []
def actions (p : MaskPartial ℕ) : List (ℕ → ℕ) :=
  (mapTable.filter fun a => (actionIds p).contains a.1).map fun a => listCode a.2
theorem actions_valid (p : MaskPartial ℕ) (g : ℕ → ℕ) (hg : g ∈ actions p) :
    ∃ e : A ≃+ A, ∀ a, g (code a) = code (e a) := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
  exact equiv_of_code 25 code decode code_inj code_bound decode_code diff diff_code _
    (mapTable_valid a (List.mem_filter.mp ha).1)
def choices := encodedMinChoices all actions
end E34C.Mixed5x5
