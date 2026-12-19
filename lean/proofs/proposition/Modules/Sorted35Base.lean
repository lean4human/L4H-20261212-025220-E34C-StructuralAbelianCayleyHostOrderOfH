import MixedGroup
import EncodedSplit
import TreeCertificate
import SortedMin

namespace E34C.Sorted35
def factors : List ℕ := [35]
instance factorNonZero (i : Fin factors.length) : NeZero (factors.get i) :=
  factor_pos_neZero factors (by simp [factors]) i
abbrev A := MixedGroup factors
def vs : List A := mixedValues factors
def decode := mixedDecode factors
def code := mixedCode factors
def diff (a b : ℕ) : ℕ := (a + 35 - b) % 35
def all := List.range 35
theorem all_mem : ∀ x : A, x ∈ vs := by decide
theorem nodup : vs.Nodup := by decide
theorem code_inj : Function.Injective code := by intro x y; revert x y; decide
theorem code_bound : ∀ a : A, code a < 35 := by decide
theorem decode_code : ∀ a : Fin 35, code (decode a) = a := by decide
theorem diff_code : ∀ a b : A, diff (code a) (code b) = code (a-b) := by decide
theorem vs_code : vs.map code = all := by decide
theorem zero_code : code (0 : A) = 0 := by decide
def amap0 : List ℕ := [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33]
theorem ok0 : ValidCode 35 diff (listCode amap0) := by decide
def amap1 : List ℕ := [0, 18, 1, 19, 2, 20, 3, 21, 4, 22, 5, 23, 6, 24, 7, 25, 8, 26, 9, 27, 10, 28, 11, 29, 12, 30, 13, 31, 14, 32, 15, 33, 16, 34, 17]
theorem ok1 : ValidCode 35 diff (listCode amap1) := by decide
def amap2 : List ℕ := [0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 1, 4, 7, 10, 13, 16, 19, 22, 25, 28, 31, 34, 2, 5, 8, 11, 14, 17, 20, 23, 26, 29, 32]
theorem ok2 : ValidCode 35 diff (listCode amap2) := by decide
def amap3 : List ℕ := [0, 4, 8, 12, 16, 20, 24, 28, 32, 1, 5, 9, 13, 17, 21, 25, 29, 33, 2, 6, 10, 14, 18, 22, 26, 30, 34, 3, 7, 11, 15, 19, 23, 27, 31]
theorem ok3 : ValidCode 35 diff (listCode amap3) := by decide
def amap4 : List ℕ := [0, 12, 24, 1, 13, 25, 2, 14, 26, 3, 15, 27, 4, 16, 28, 5, 17, 29, 6, 18, 30, 7, 19, 31, 8, 20, 32, 9, 21, 33, 10, 22, 34, 11, 23]
theorem ok4 : ValidCode 35 diff (listCode amap4) := by decide
def amap5 : List ℕ := [0, 8, 16, 24, 32, 5, 13, 21, 29, 2, 10, 18, 26, 34, 7, 15, 23, 31, 4, 12, 20, 28, 1, 9, 17, 25, 33, 6, 14, 22, 30, 3, 11, 19, 27]
theorem ok5 : ValidCode 35 diff (listCode amap5) := by decide
def amap6 : List ℕ := [0, 22, 9, 31, 18, 5, 27, 14, 1, 23, 10, 32, 19, 6, 28, 15, 2, 24, 11, 33, 20, 7, 29, 16, 3, 25, 12, 34, 21, 8, 30, 17, 4, 26, 13]
theorem ok6 : ValidCode 35 diff (listCode amap6) := by decide
def amap7 : List ℕ := [0, 29, 23, 17, 11, 5, 34, 28, 22, 16, 10, 4, 33, 27, 21, 15, 9, 3, 32, 26, 20, 14, 8, 2, 31, 25, 19, 13, 7, 1, 30, 24, 18, 12, 6]
theorem ok7 : ValidCode 35 diff (listCode amap7) := by decide
def amap8 : List ℕ := [0, 6, 12, 18, 24, 30, 1, 7, 13, 19, 25, 31, 2, 8, 14, 20, 26, 32, 3, 9, 15, 21, 27, 33, 4, 10, 16, 22, 28, 34, 5, 11, 17, 23, 29]
theorem ok8 : ValidCode 35 diff (listCode amap8) := by decide
def amap9 : List ℕ := [0, 31, 27, 23, 19, 15, 11, 7, 3, 34, 30, 26, 22, 18, 14, 10, 6, 2, 33, 29, 25, 21, 17, 13, 9, 5, 1, 32, 28, 24, 20, 16, 12, 8, 4]
theorem ok9 : ValidCode 35 diff (listCode amap9) := by decide
def amap10 : List ℕ := [0, 16, 32, 13, 29, 10, 26, 7, 23, 4, 20, 1, 17, 33, 14, 30, 11, 27, 8, 24, 5, 21, 2, 18, 34, 15, 31, 12, 28, 9, 25, 6, 22, 3, 19]
theorem ok10 : ValidCode 35 diff (listCode amap10) := by decide
def amap11 : List ℕ := [0, 11, 22, 33, 9, 20, 31, 7, 18, 29, 5, 16, 27, 3, 14, 25, 1, 12, 23, 34, 10, 21, 32, 8, 19, 30, 6, 17, 28, 4, 15, 26, 2, 13, 24]
theorem ok11 : ValidCode 35 diff (listCode amap11) := by decide
def mapTable : List (ℕ × List ℕ) := [(0, amap0), (1, amap1), (2, amap2), (3, amap3), (4, amap4), (5, amap5), (6, amap6), (7, amap7), (8, amap8), (9, amap9), (10, amap10), (11, amap11)]
theorem mapTable_valid (p : ℕ × List ℕ) (hp : p ∈ mapTable) : ValidCode 35 diff (listCode p.2) := by
  simp only [mapTable,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
def lookupIds (k : ℕ) : List ℕ := if k < 303424 then (if k < 4416 then (if k = 64 then [0, 1, 2, 3, 4] else []) else (if k < 4544 then (if k = 4416 then [5, 6, 7] else []) else (if k = 4544 then [8, 9, 10, 11] else []))) else (if k < 323904 then (if k < 319936 then (if k = 303424 then [5, 6, 7] else []) else (if k = 319936 then [8, 9, 10, 11] else [])) else (if k < 364864 then (if k = 323904 then [5, 6, 7] else []) else (if k = 364864 then [5, 6, 7] else [])))
def actionIds (p : MaskPartial ℕ) : List ℕ :=
  lookupIds (p.labels.foldl (fun k x => 64*k+x.2) 1)
def actions (p : MaskPartial ℕ) : List (ℕ → ℕ) :=
  (mapTable.filter fun a => (actionIds p).contains a.1).map fun a => listCode a.2
theorem actions_valid (p : MaskPartial ℕ) (g : ℕ → ℕ) (hg : g ∈ actions p) :
    ∃ e : A ≃+ A, ∀ a, g (code a) = code (e a) := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
  exact equiv_of_code 35 code decode code_inj code_bound decode_code diff diff_code _
    (mapTable_valid a (List.mem_filter.mp ha).1)
def choices := encodedSortedMinChoices all actions

def shiftTable : Array (List ShiftRule) := (
  [
  [⟨false, 0, 34359738367⟩],
  [⟨true, 34, 17179869184⟩, ⟨false, 1, 17179869183⟩],
  [⟨true, 33, 25769803776⟩, ⟨false, 2, 8589934591⟩],
  [⟨true, 32, 30064771072⟩, ⟨false, 3, 4294967295⟩],
  [⟨true, 31, 32212254720⟩, ⟨false, 4, 2147483647⟩],
  [⟨true, 30, 33285996544⟩, ⟨false, 5, 1073741823⟩],
  [⟨true, 29, 33822867456⟩, ⟨false, 6, 536870911⟩],
  [⟨true, 28, 34091302912⟩, ⟨false, 7, 268435455⟩],
  [⟨true, 27, 34225520640⟩, ⟨false, 8, 134217727⟩],
  [⟨true, 26, 34292629504⟩, ⟨false, 9, 67108863⟩],
  [⟨true, 25, 34326183936⟩, ⟨false, 10, 33554431⟩],
  [⟨true, 24, 34342961152⟩, ⟨false, 11, 16777215⟩],
  [⟨true, 23, 34351349760⟩, ⟨false, 12, 8388607⟩],
  [⟨true, 22, 34355544064⟩, ⟨false, 13, 4194303⟩],
  [⟨true, 21, 34357641216⟩, ⟨false, 14, 2097151⟩],
  [⟨true, 20, 34358689792⟩, ⟨false, 15, 1048575⟩],
  [⟨true, 19, 34359214080⟩, ⟨false, 16, 524287⟩],
  [⟨true, 18, 34359476224⟩, ⟨false, 17, 262143⟩],
  [⟨true, 17, 34359607296⟩, ⟨false, 18, 131071⟩],
  [⟨true, 16, 34359672832⟩, ⟨false, 19, 65535⟩],
  [⟨true, 15, 34359705600⟩, ⟨false, 20, 32767⟩],
  [⟨true, 14, 34359721984⟩, ⟨false, 21, 16383⟩],
  [⟨true, 13, 34359730176⟩, ⟨false, 22, 8191⟩],
  [⟨true, 12, 34359734272⟩, ⟨false, 23, 4095⟩],
  [⟨true, 11, 34359736320⟩, ⟨false, 24, 2047⟩],
  [⟨true, 10, 34359737344⟩, ⟨false, 25, 1023⟩],
  [⟨true, 9, 34359737856⟩, ⟨false, 26, 511⟩],
  [⟨true, 8, 34359738112⟩, ⟨false, 27, 255⟩],
  [⟨true, 7, 34359738240⟩, ⟨false, 28, 127⟩],
  [⟨true, 6, 34359738304⟩, ⟨false, 29, 63⟩],
  [⟨true, 5, 34359738336⟩, ⟨false, 30, 31⟩],
  [⟨true, 4, 34359738352⟩, ⟨false, 31, 15⟩],
  [⟨true, 3, 34359738360⟩, ⟨false, 32, 7⟩],
  [⟨true, 2, 34359738364⟩, ⟨false, 33, 3⟩],
  [⟨true, 1, 34359738366⟩, ⟨false, 34, 1⟩],
]).toArray
def shifts (y : ℕ) : List ShiftRule := shiftTable[y]?.getD []
theorem shifts_sound : ∀ a y : Fin 35, translatedSources (shifts y) a = [diff a y] := by decide
theorem choices_bound (p : MaskPartial ℕ) (v : Vertex) (a : ℕ) (ha : a ∈ choices p v) : a < 35 :=
  List.mem_range.mp (List.mem_filter.mp ha).1
end E34C.Sorted35
