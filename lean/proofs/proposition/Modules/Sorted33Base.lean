import MixedGroup
import EncodedSplit
import TreeCertificate
import SortedMin

namespace E34C.Sorted33
def factors : List ℕ := [33]
instance factorNonZero (i : Fin factors.length) : NeZero (factors.get i) :=
  factor_pos_neZero factors (by simp [factors]) i
abbrev A := MixedGroup factors
def vs : List A := mixedValues factors
def decode := mixedDecode factors
def code := mixedCode factors
def diff (a b : ℕ) : ℕ := (a + 33 - b) % 33
def all := List.range 33
theorem all_mem : ∀ x : A, x ∈ vs := by decide
theorem nodup : vs.Nodup := by decide
theorem code_inj : Function.Injective code := by intro x y; revert x y; decide
theorem code_bound : ∀ a : A, code a < 33 := by decide
theorem decode_code : ∀ a : Fin 33, code (decode a) = a := by decide
theorem diff_code : ∀ a b : A, diff (code a) (code b) = code (a-b) := by decide
theorem vs_code : vs.map code = all := by decide
theorem zero_code : code (0 : A) = 0 := by decide
def amap0 : List ℕ := [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31]
theorem ok0 : ValidCode 33 diff (listCode amap0) := by decide
def amap1 : List ℕ := [0, 17, 1, 18, 2, 19, 3, 20, 4, 21, 5, 22, 6, 23, 7, 24, 8, 25, 9, 26, 10, 27, 11, 28, 12, 29, 13, 30, 14, 31, 15, 32, 16]
theorem ok1 : ValidCode 33 diff (listCode amap1) := by decide
def amap2 : List ℕ := [0, 5, 10, 15, 20, 25, 30, 2, 7, 12, 17, 22, 27, 32, 4, 9, 14, 19, 24, 29, 1, 6, 11, 16, 21, 26, 31, 3, 8, 13, 18, 23, 28]
theorem ok2 : ValidCode 33 diff (listCode amap2) := by decide
def amap3 : List ℕ := [0, 8, 16, 24, 32, 7, 15, 23, 31, 6, 14, 22, 30, 5, 13, 21, 29, 4, 12, 20, 28, 3, 11, 19, 27, 2, 10, 18, 26, 1, 9, 17, 25]
theorem ok3 : ValidCode 33 diff (listCode amap3) := by decide
def amap4 : List ℕ := [0, 7, 14, 21, 28, 2, 9, 16, 23, 30, 4, 11, 18, 25, 32, 6, 13, 20, 27, 1, 8, 15, 22, 29, 3, 10, 17, 24, 31, 5, 12, 19, 26]
theorem ok4 : ValidCode 33 diff (listCode amap4) := by decide
def amap5 : List ℕ := [0, 23, 13, 3, 26, 16, 6, 29, 19, 9, 32, 22, 12, 2, 25, 15, 5, 28, 18, 8, 31, 21, 11, 1, 24, 14, 4, 27, 17, 7, 30, 20, 10]
theorem ok5 : ValidCode 33 diff (listCode amap5) := by decide
def amap6 : List ℕ := [0, 4, 8, 12, 16, 20, 24, 28, 32, 3, 7, 11, 15, 19, 23, 27, 31, 2, 6, 10, 14, 18, 22, 26, 30, 1, 5, 9, 13, 17, 21, 25, 29]
theorem ok6 : ValidCode 33 diff (listCode amap6) := by decide
def amap7 : List ℕ := [0, 25, 17, 9, 1, 26, 18, 10, 2, 27, 19, 11, 3, 28, 20, 12, 4, 29, 21, 13, 5, 30, 22, 14, 6, 31, 23, 15, 7, 32, 24, 16, 8]
theorem ok7 : ValidCode 33 diff (listCode amap7) := by decide
def amap8 : List ℕ := [0, 10, 20, 30, 7, 17, 27, 4, 14, 24, 1, 11, 21, 31, 8, 18, 28, 5, 15, 25, 2, 12, 22, 32, 9, 19, 29, 6, 16, 26, 3, 13, 23]
theorem ok8 : ValidCode 33 diff (listCode amap8) := by decide
def amap9 : List ℕ := [0, 28, 23, 18, 13, 8, 3, 31, 26, 21, 16, 11, 6, 1, 29, 24, 19, 14, 9, 4, 32, 27, 22, 17, 12, 7, 2, 30, 25, 20, 15, 10, 5]
theorem ok9 : ValidCode 33 diff (listCode amap9) := by decide
def mapTable : List (ℕ × List ℕ) := [(0, amap0), (1, amap1), (2, amap2), (3, amap3), (4, amap4), (5, amap5), (6, amap6), (7, amap7), (8, amap8), (9, amap9)]
theorem mapTable_valid (p : ℕ × List ℕ) (hp : p ∈ mapTable) : ValidCode 33 diff (listCode p.2) := by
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
def lookupIds (k : ℕ) : List ℕ := if k < 23093440 then (if k < 323776 then (if k < 286912 then (if k < 4288 then (if k = 64 then [0, 1, 2, 3, 4] else []) else (if k < 4800 then (if k = 4288 then [5] else []) else (if k = 4800 then [6, 7, 8, 9, 4] else []))) else (if k < 299200 then (if k = 286912 then [5] else []) else (if k < 311488 then (if k = 299200 then [5] else []) else (if k = 311488 then [5] else [])))) else (if k < 372928 then (if k < 348352 then (if k = 323776 then [5] else []) else (if k < 360640 then (if k = 348352 then [5] else []) else (if k = 360640 then [5] else []))) else (if k < 20734144 then (if k < 19947712 then (if k = 372928 then [5] else []) else (if k = 19947712 then [5] else [])) else (if k < 22319296 then (if k = 20734144 then [5] else []) else (if k = 22319296 then [5] else []))))) else (if k < 1328570560 then (if k < 23879872 then (if k < 23105728 then (if k = 23093440 then [5] else []) else (if k < 23130304 then (if k = 23105728 then [5] else []) else (if k = 23130304 then [5] else []))) else (if k < 23904448 then (if k = 23879872 then [5] else []) else (if k < 23941312 then (if k = 23904448 then [5] else []) else (if k = 23941312 then [5] else [])))) else (if k < 1481937088 then (if k < 1379688640 then (if k = 1328570560 then [5] else []) else (if k < 1382084800 then (if k = 1379688640 then [5] else []) else (if k = 1382084800 then [5] else []))) else (if k < 1533042880 then (if k < 1530683584 then (if k = 1481937088 then [5] else []) else (if k = 1530683584 then [5] else [])) else (if k < 1533079744 then (if k = 1533042880 then [5] else []) else (if k = 1533079744 then [5] else [])))))
def actionIds (p : MaskPartial ℕ) : List ℕ :=
  lookupIds (p.labels.foldl (fun k x => 64*k+x.2) 1)
def actions (p : MaskPartial ℕ) : List (ℕ → ℕ) :=
  (mapTable.filter fun a => (actionIds p).contains a.1).map fun a => listCode a.2
theorem actions_valid (p : MaskPartial ℕ) (g : ℕ → ℕ) (hg : g ∈ actions p) :
    ∃ e : A ≃+ A, ∀ a, g (code a) = code (e a) := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
  exact equiv_of_code 33 code decode code_inj code_bound decode_code diff diff_code _
    (mapTable_valid a (List.mem_filter.mp ha).1)
def choices := encodedSortedMinChoices all actions

def shiftTable : Array (List ShiftRule) := (
  [
  [⟨false, 0, 8589934591⟩],
  [⟨true, 32, 4294967296⟩, ⟨false, 1, 4294967295⟩],
  [⟨true, 31, 6442450944⟩, ⟨false, 2, 2147483647⟩],
  [⟨true, 30, 7516192768⟩, ⟨false, 3, 1073741823⟩],
  [⟨true, 29, 8053063680⟩, ⟨false, 4, 536870911⟩],
  [⟨true, 28, 8321499136⟩, ⟨false, 5, 268435455⟩],
  [⟨true, 27, 8455716864⟩, ⟨false, 6, 134217727⟩],
  [⟨true, 26, 8522825728⟩, ⟨false, 7, 67108863⟩],
  [⟨true, 25, 8556380160⟩, ⟨false, 8, 33554431⟩],
  [⟨true, 24, 8573157376⟩, ⟨false, 9, 16777215⟩],
  [⟨true, 23, 8581545984⟩, ⟨false, 10, 8388607⟩],
  [⟨true, 22, 8585740288⟩, ⟨false, 11, 4194303⟩],
  [⟨true, 21, 8587837440⟩, ⟨false, 12, 2097151⟩],
  [⟨true, 20, 8588886016⟩, ⟨false, 13, 1048575⟩],
  [⟨true, 19, 8589410304⟩, ⟨false, 14, 524287⟩],
  [⟨true, 18, 8589672448⟩, ⟨false, 15, 262143⟩],
  [⟨true, 17, 8589803520⟩, ⟨false, 16, 131071⟩],
  [⟨true, 16, 8589869056⟩, ⟨false, 17, 65535⟩],
  [⟨true, 15, 8589901824⟩, ⟨false, 18, 32767⟩],
  [⟨true, 14, 8589918208⟩, ⟨false, 19, 16383⟩],
  [⟨true, 13, 8589926400⟩, ⟨false, 20, 8191⟩],
  [⟨true, 12, 8589930496⟩, ⟨false, 21, 4095⟩],
  [⟨true, 11, 8589932544⟩, ⟨false, 22, 2047⟩],
  [⟨true, 10, 8589933568⟩, ⟨false, 23, 1023⟩],
  [⟨true, 9, 8589934080⟩, ⟨false, 24, 511⟩],
  [⟨true, 8, 8589934336⟩, ⟨false, 25, 255⟩],
  [⟨true, 7, 8589934464⟩, ⟨false, 26, 127⟩],
  [⟨true, 6, 8589934528⟩, ⟨false, 27, 63⟩],
  [⟨true, 5, 8589934560⟩, ⟨false, 28, 31⟩],
  [⟨true, 4, 8589934576⟩, ⟨false, 29, 15⟩],
  [⟨true, 3, 8589934584⟩, ⟨false, 30, 7⟩],
  [⟨true, 2, 8589934588⟩, ⟨false, 31, 3⟩],
  [⟨true, 1, 8589934590⟩, ⟨false, 32, 1⟩],
]).toArray
def shifts (y : ℕ) : List ShiftRule := shiftTable[y]?.getD []
theorem shifts_sound : ∀ a y : Fin 33, translatedSources (shifts y) a = [diff a y] := by decide
theorem choices_bound (p : MaskPartial ℕ) (v : Vertex) (a : ℕ) (ha : a ∈ choices p v) : a < 33 :=
  List.mem_range.mp (List.mem_filter.mp ha).1
end E34C.Sorted33
