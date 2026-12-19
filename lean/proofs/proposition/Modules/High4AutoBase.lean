import NumericAutos
import HighEncoding
import EncodedSplit

namespace E34C.High4Auto
abbrev A := ZMod 4 × Binary 3
def vs : List A := productValues 4 3
def decode (x : ℕ) : A := (((x / 8 : ℕ) : ZMod 4), codeVector 3 (x % 8))
def diff := highDiff 4 3
def all := List.range 32
theorem all_mem : ∀ x : A, x ∈ vs := by decide
theorem nodup : vs.Nodup := by decide
theorem code_inj : Function.Injective (productCode : A → ℕ) := by
  intro x y; revert x y; decide
theorem code_bound : ∀ a : A, productCode a < 32 := by decide
theorem decode_code : ∀ a : Fin 32, productCode (decode a) = a := by decide
theorem diff_code : ∀ a b : A, diff (productCode a) (productCode b) = productCode (a-b) := by decide
theorem vs_code : vs.map productCode = all := by decide
theorem zero_code : productCode (0 : A) = 0 := by decide
def amap0 : List ℕ := [0, 20, 1, 21, 2, 22, 3, 23, 28, 8, 29, 9, 30, 10, 31, 11, 16, 4, 17, 5, 18, 6, 19, 7, 12, 24, 13, 25, 14, 26, 15, 27]
theorem ok0 : ValidCode 32 diff (listCode amap0) := by decide
def amap1 : List ℕ := [0, 7, 5, 2, 4, 3, 1, 6, 12, 11, 9, 14, 8, 15, 13, 10, 16, 23, 21, 18, 20, 19, 17, 22, 28, 27, 25, 30, 24, 31, 29, 26]
theorem ok1 : ValidCode 32 diff (listCode amap1) := by decide
def amap2 : List ℕ := [0, 1, 20, 21, 2, 3, 22, 23, 28, 29, 8, 9, 30, 31, 10, 11, 16, 17, 4, 5, 18, 19, 6, 7, 12, 13, 24, 25, 14, 15, 26, 27]
theorem ok2 : ValidCode 32 diff (listCode amap2) := by decide
def amap3 : List ℕ := [0, 1, 6, 7, 2, 3, 4, 5, 9, 8, 15, 14, 11, 10, 13, 12, 16, 17, 22, 23, 18, 19, 20, 21, 25, 24, 31, 30, 27, 26, 29, 28]
theorem ok3 : ValidCode 32 diff (listCode amap3) := by decide
def amap4 : List ℕ := [0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 11, 10, 12, 13, 15, 14, 16, 17, 19, 18, 20, 21, 23, 22, 24, 25, 27, 26, 28, 29, 31, 30]
theorem ok4 : ValidCode 32 diff (listCode amap4) := by decide
def amap5 : List ℕ := [0, 1, 2, 3, 20, 21, 22, 23, 28, 29, 30, 31, 8, 9, 10, 11, 16, 17, 18, 19, 4, 5, 6, 7, 12, 13, 14, 15, 24, 25, 26, 27]
theorem ok5 : ValidCode 32 diff (listCode amap5) := by decide
def amap6 : List ℕ := [0, 1, 2, 3, 5, 4, 7, 6, 9, 8, 11, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 20, 23, 22, 25, 24, 27, 26, 28, 29, 30, 31]
theorem ok6 : ValidCode 32 diff (listCode amap6) := by decide
def amap7 : List ℕ := [0, 1, 2, 3, 6, 7, 4, 5, 10, 11, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 20, 21, 26, 27, 24, 25, 28, 29, 30, 31]
theorem ok7 : ValidCode 32 diff (listCode amap7) := by decide
def amap8 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10, 13, 12, 15, 14, 16, 17, 18, 19, 20, 21, 22, 23, 25, 24, 27, 26, 29, 28, 31, 30]
theorem ok8 : ValidCode 32 diff (listCode amap8) := by decide
def amap9 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 8, 9, 14, 15, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 24, 25, 30, 31, 28, 29]
theorem ok9 : ValidCode 32 diff (listCode amap9) := by decide
def amap10 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 8, 9, 10, 11, 16, 17, 18, 19, 20, 21, 22, 23, 28, 29, 30, 31, 24, 25, 26, 27]
theorem ok10 : ValidCode 32 diff (listCode amap10) := by decide
def amap11 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 24, 25, 26, 27, 28, 29, 30, 31, 16, 17, 18, 19, 20, 21, 22, 23, 8, 9, 10, 11, 12, 13, 14, 15]
theorem ok11 : ValidCode 32 diff (listCode amap11) := by decide
def amap12 : List ℕ := [0, 1, 2, 3, 5, 4, 7, 6, 8, 9, 10, 11, 13, 12, 15, 14, 16, 17, 18, 19, 21, 20, 23, 22, 24, 25, 26, 27, 29, 28, 31, 30]
theorem ok12 : ValidCode 32 diff (listCode amap12) := by decide
def amap13 : List ℕ := [0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11, 14, 15, 12, 13, 16, 17, 18, 19, 22, 23, 20, 21, 24, 25, 26, 27, 30, 31, 28, 29]
theorem ok13 : ValidCode 32 diff (listCode amap13) := by decide
def amap14 : List ℕ := [0, 1, 2, 3, 20, 21, 22, 23, 8, 9, 10, 11, 28, 29, 30, 31, 16, 17, 18, 19, 4, 5, 6, 7, 24, 25, 26, 27, 12, 13, 14, 15]
theorem ok14 : ValidCode 32 diff (listCode amap14) := by decide
def amap15 : List ℕ := [0, 1, 6, 7, 2, 3, 4, 5, 8, 9, 14, 15, 10, 11, 12, 13, 16, 17, 22, 23, 18, 19, 20, 21, 24, 25, 30, 31, 26, 27, 28, 29]
theorem ok15 : ValidCode 32 diff (listCode amap15) := by decide
def amap16 : List ℕ := [0, 1, 18, 19, 4, 5, 22, 23, 8, 9, 26, 27, 12, 13, 30, 31, 16, 17, 2, 3, 20, 21, 6, 7, 24, 25, 10, 11, 28, 29, 14, 15]
theorem ok16 : ValidCode 32 diff (listCode amap16) := by decide
def amap17 : List ℕ := [0, 6, 1, 7, 2, 4, 3, 5, 8, 14, 9, 15, 10, 12, 11, 13, 16, 22, 17, 23, 18, 20, 19, 21, 24, 30, 25, 31, 26, 28, 27, 29]
theorem ok17 : ValidCode 32 diff (listCode amap17) := by decide
def amap18 : List ℕ := [0, 17, 19, 2, 4, 21, 23, 6, 8, 25, 27, 10, 12, 29, 31, 14, 16, 1, 3, 18, 20, 5, 7, 22, 24, 9, 11, 26, 28, 13, 15, 30]
theorem ok18 : ValidCode 32 diff (listCode amap18) := by decide
def mapTable : List (ℕ × List ℕ) := [(0, amap0), (1, amap1), (2, amap2), (3, amap3), (4, amap4), (5, amap5), (6, amap6), (7, amap7), (8, amap8), (9, amap9), (10, amap10), (11, amap11), (12, amap12), (13, amap13), (14, amap14), (15, amap15), (16, amap16), (17, amap17), (18, amap18)]
theorem mapTable_valid (p : ℕ × List ℕ) (hp : p ∈ mapTable) : ValidCode 32 diff (listCode p.2) := by
  simp only [mapTable,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact ok15
  · exact ok16
  · exact ok17
  · exact ok18
def autTable : List (List ℕ × List ℕ) := [
  ([0], [0, 1]),
  ([1, 0], [2, 3, 4]),
  ([2, 1, 0], [5, 6, 7]),
  ([4, 2, 1, 0], [8, 9, 10, 11]),
  ([7, 4, 2, 1, 0], [8, 9, 10, 11]),
  ([16, 4, 2, 1, 0], [8, 9, 10, 11]),
  ([17, 4, 2, 1, 0], [8, 9, 10, 11]),
  ([18, 4, 2, 1, 0], [8, 9, 10, 11]),
  ([19, 4, 2, 1, 0], [8, 9, 10, 11]),
  ([20, 4, 2, 1, 0], [8, 9, 10, 11]),
  ([21, 4, 2, 1, 0], [8, 9, 10, 11]),
  ([22, 4, 2, 1, 0], [8, 9, 10, 11]),
  ([23, 4, 2, 1, 0], [8, 9, 10, 11]),
  ([8, 2, 1, 0], [12, 13, 14]),
  ([11, 8, 2, 1, 0], [12, 13, 14]),
  ([17, 8, 2, 1, 0], [12, 13, 14]),
  ([19, 8, 2, 1, 0], [12, 13, 14]),
  ([27, 8, 2, 1, 0], [12, 13, 14]),
  ([16, 2, 1, 0], [5, 6, 7]),
  ([4, 16, 2, 1, 0], [8, 9, 10, 11]),
  ([19, 16, 2, 1, 0], [5, 6, 7]),
  ([17, 2, 1, 0], [5, 6, 7]),
  ([4, 17, 2, 1, 0], [8, 9, 10, 11]),
  ([18, 17, 2, 1, 0], [5, 6, 7]),
  ([18, 2, 1, 0], [5, 6, 7]),
  ([4, 18, 2, 1, 0], [8, 9, 10, 11]),
  ([8, 18, 2, 1, 0], [12, 13, 14]),
  ([17, 18, 2, 1, 0], [5, 6, 7]),
  ([19, 2, 1, 0], [5, 6, 7]),
  ([4, 19, 2, 1, 0], [8, 9, 10, 11]),
  ([8, 19, 2, 1, 0], [12, 13, 14]),
  ([16, 19, 2, 1, 0], [5, 6, 7]),
  ([8, 1, 0], [15, 4, 16]),
  ([2, 8, 1, 0], [12, 13, 14]),
  ([11, 2, 8, 1, 0], [12, 13, 14]),
  ([17, 2, 8, 1, 0], [12, 13, 14]),
  ([19, 2, 8, 1, 0], [12, 13, 14]),
  ([27, 2, 8, 1, 0], [12, 13, 14]),
  ([10, 8, 1, 0], [12, 13, 14]),
  ([3, 10, 8, 1, 0], [12, 13, 14]),
  ([17, 10, 8, 1, 0], [12, 13, 14]),
  ([19, 10, 8, 1, 0], [12, 13, 14]),
  ([16, 8, 1, 0], [15, 4, 16]),
  ([2, 16, 8, 1, 0], [12, 13, 14]),
  ([24, 8, 1, 0], [15, 4, 16]),
  ([2, 24, 8, 1, 0], [12, 13, 14]),
  ([10, 24, 8, 1, 0], [12, 13, 14]),
  ([17, 24, 8, 1, 0], [15, 4, 16]),
  ([16, 1, 0], [2, 3, 4]),
  ([2, 16, 1, 0], [5, 6, 7]),
  ([4, 2, 16, 1, 0], [8, 9, 10, 11]),
  ([19, 2, 16, 1, 0], [5, 6, 7]),
  ([8, 16, 1, 0], [15, 4, 16]),
  ([2, 8, 16, 1, 0], [12, 13, 14]),
  ([17, 1, 0], [2, 3, 4]),
  ([2, 17, 1, 0], [5, 6, 7]),
  ([4, 2, 17, 1, 0], [8, 9, 10, 11]),
  ([18, 2, 17, 1, 0], [5, 6, 7]),
  ([8, 0], [17, 18]),
  ([1, 8, 0], [15, 4, 16]),
  ([2, 1, 8, 0], [12, 13, 14]),
  ([11, 2, 1, 8, 0], [12, 13, 14]),
  ([19, 2, 1, 8, 0], [12, 13, 14]),
  ([27, 2, 1, 8, 0], [12, 13, 14]),
  ([10, 1, 8, 0], [12, 13, 14]),
  ([3, 10, 1, 8, 0], [12, 13, 14]),
  ([18, 10, 1, 8, 0], [12, 13, 14]),
  ([19, 10, 1, 8, 0], [12, 13, 14]),
  ([16, 1, 8, 0], [15, 4, 16]),
  ([2, 16, 1, 8, 0], [12, 13, 14]),
  ([17, 1, 8, 0], [15, 4, 16]),
  ([2, 17, 1, 8, 0], [12, 13, 14]),
  ([10, 17, 1, 8, 0], [12, 13, 14]),
  ([9, 8, 0], [15, 4, 16]),
  ([2, 9, 8, 0], [12, 13, 14]),
  ([3, 2, 9, 8, 0], [12, 13, 14]),
  ([17, 2, 9, 8, 0], [12, 13, 14]),
  ([19, 2, 9, 8, 0], [12, 13, 14]),
  ([10, 9, 8, 0], [12, 13, 14]),
  ([11, 10, 9, 8, 0], [12, 13, 14]),
  ([17, 10, 9, 8, 0], [12, 13, 14]),
  ([18, 10, 9, 8, 0], [12, 13, 14]),
  ([25, 10, 9, 8, 0], [12, 13, 14]),
  ([26, 10, 9, 8, 0], [12, 13, 14]),
  ([27, 10, 9, 8, 0], [12, 13, 14]),
  ([16, 9, 8, 0], [15, 4, 16]),
  ([2, 16, 9, 8, 0], [12, 13, 14]),
  ([17, 16, 9, 8, 0], [15, 4, 16]),
  ([25, 9, 8, 0], [15, 4, 16]),
  ([2, 25, 9, 8, 0], [12, 13, 14]),
  ([10, 25, 9, 8, 0], [12, 13, 14]),
  ([16, 8, 0], [17, 18]),
  ([1, 16, 8, 0], [15, 4, 16]),
  ([2, 1, 16, 8, 0], [12, 13, 14]),
  ([9, 16, 8, 0], [15, 4, 16]),
  ([2, 9, 16, 8, 0], [12, 13, 14]),
  ([17, 9, 16, 8, 0], [15, 4, 16]),
  ([16, 0], [0, 1]),
  ([1, 16, 0], [2, 3, 4]),
  ([2, 1, 16, 0], [5, 6, 7]),
  ([4, 2, 1, 16, 0], [8, 9, 10, 11]),
  ([8, 2, 1, 16, 0], [12, 13, 14]),
  ([19, 2, 1, 16, 0], [5, 6, 7]),
]
def actionIds (p : MaskPartial ℕ) : List ℕ :=
  (autTable.lookup (p.labels.map Prod.snd)).getD []
def actions (p : MaskPartial ℕ) : List (ℕ → ℕ) :=
  (mapTable.filter fun a => (actionIds p).contains a.1).map fun a => listCode a.2
theorem actions_valid (p : MaskPartial ℕ) (g : ℕ → ℕ) (hg : g ∈ actions p) :
    ∃ e : A ≃+ A, ∀ a, g (productCode a) = productCode (e a) := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
  exact equiv_of_code 32 productCode decode code_inj code_bound decode_code diff diff_code _
    (mapTable_valid a (List.mem_filter.mp ha).1)
def choices := encodedMinChoices all actions
end E34C.High4Auto
