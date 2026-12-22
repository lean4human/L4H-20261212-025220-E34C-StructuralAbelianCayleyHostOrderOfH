import MixedGroup
import EncodedSplit
import TreeCertificate

namespace E34C.Mixed27
def factors : List ℕ := [27]
instance factorNonZero (i : Fin factors.length) : NeZero (factors.get i) :=
  factor_pos_neZero factors (by simp [factors]) i
abbrev A := MixedGroup factors
def vs : List A := mixedValues factors
def decode := mixedDecode factors
def code := mixedCode factors
def diff (a b : ℕ) : ℕ := (a + 27 - b) % 27
def all := List.range 27
theorem all_mem : ∀ x : A, x ∈ vs := by decide
theorem nodup : vs.Nodup := by decide
theorem code_inj : Function.Injective code := by intro x y; revert x y; decide
theorem code_bound : ∀ a : A, code a < 27 := by decide
theorem decode_code : ∀ a : Fin 27, code (decode a) = a := by decide
theorem diff_code : ∀ a b : A, diff (code a) (code b) = code (a-b) := by decide
theorem vs_code : vs.map code = all := by decide
theorem zero_code : code (0 : A) = 0 := by decide
def amap0 : List ℕ := [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25]
theorem ok0 : ValidCode 27 diff (listCode amap0) := by decide
def amap1 : List ℕ := [0, 14, 1, 15, 2, 16, 3, 17, 4, 18, 5, 19, 6, 20, 7, 21, 8, 22, 9, 23, 10, 24, 11, 25, 12, 26, 13]
theorem ok1 : ValidCode 27 diff (listCode amap1) := by decide
def amap2 : List ℕ := [0, 5, 10, 15, 20, 25, 3, 8, 13, 18, 23, 1, 6, 11, 16, 21, 26, 4, 9, 14, 19, 24, 2, 7, 12, 17, 22]
theorem ok2 : ValidCode 27 diff (listCode amap2) := by decide
def amap3 : List ℕ := [0, 4, 8, 12, 16, 20, 24, 1, 5, 9, 13, 17, 21, 25, 2, 6, 10, 14, 18, 22, 26, 3, 7, 11, 15, 19, 23]
theorem ok3 : ValidCode 27 diff (listCode amap3) := by decide
def amap4 : List ℕ := [0, 11, 22, 6, 17, 1, 12, 23, 7, 18, 2, 13, 24, 8, 19, 3, 14, 25, 9, 20, 4, 15, 26, 10, 21, 5, 16]
theorem ok4 : ValidCode 27 diff (listCode amap4) := by decide
def amap5 : List ℕ := [0, 10, 20, 3, 13, 23, 6, 16, 26, 9, 19, 2, 12, 22, 5, 15, 25, 8, 18, 1, 11, 21, 4, 14, 24, 7, 17]
theorem ok5 : ValidCode 27 diff (listCode amap5) := by decide
def amap6 : List ℕ := [0, 19, 11, 3, 22, 14, 6, 25, 17, 9, 1, 20, 12, 4, 23, 15, 7, 26, 18, 10, 2, 21, 13, 5, 24, 16, 8]
theorem ok6 : ValidCode 27 diff (listCode amap6) := by decide
def amap7 : List ℕ := [0, 25, 23, 21, 19, 17, 15, 13, 11, 9, 7, 5, 3, 1, 26, 24, 22, 20, 18, 16, 14, 12, 10, 8, 6, 4, 2]
theorem ok7 : ValidCode 27 diff (listCode amap7) := by decide
def amap8 : List ℕ := [0, 7, 14, 21, 1, 8, 15, 22, 2, 9, 16, 23, 3, 10, 17, 24, 4, 11, 18, 25, 5, 12, 19, 26, 6, 13, 20]
theorem ok8 : ValidCode 27 diff (listCode amap8) := by decide
def amap9 : List ℕ := [0, 22, 17, 12, 7, 2, 24, 19, 14, 9, 4, 26, 21, 16, 11, 6, 1, 23, 18, 13, 8, 3, 25, 20, 15, 10, 5]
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
def lookupIds (k : ℕ) : List ℕ := if k < 18436288 then (if k < 287296 then (if k < 4672 then (if k < 4288 then (if k = 64 then [0, 1, 2, 3, 4] else []) else (if k = 4288 then [5, 6] else [])) else (if k < 275008 then (if k = 4672 then [3, 7, 8, 9] else []) else (if k < 286912 then (if k = 275008 then [5, 6] else []) else (if k = 286912 then [5, 6] else [])))) else (if k < 336064 then (if k < 299200 then (if k = 287296 then [5, 6] else []) else (if k < 311488 then (if k = 299200 then [5, 6] else []) else (if k = 311488 then [5, 6] else []))) else (if k < 348352 then (if k = 336064 then [5, 6] else []) else (if k < 18399424 then (if k = 348352 then [5, 6] else []) else (if k = 18399424 then [5, 6] else []))))) else (if k < 21532864 then (if k < 19947712 then (if k < 19210432 then (if k = 18436288 then [5, 6] else []) else (if k = 19210432 then [5, 6] else [])) else (if k < 19948096 then (if k = 19947712 then [5, 6] else []) else (if k < 20722240 then (if k = 19948096 then [5, 6] else []) else (if k = 20722240 then [5, 6] else [])))) else (if k < 1328570560 then (if k < 22307008 then (if k = 21532864 then [5, 6] else []) else (if k < 1327022272 then (if k = 22307008 then [5, 6] else []) else (if k = 1327022272 then [5, 6] else []))) else (if k < 1328570944 then (if k = 1328570560 then [5, 6] else []) else (if k < 1480340032 then (if k = 1328570944 then [5, 6] else []) else (if k = 1480340032 then [5, 6] else [])))))
def actionIds (p : MaskPartial ℕ) : List ℕ :=
  lookupIds (p.labels.foldl (fun k x => 64*k+x.2) 1)
def actions (p : MaskPartial ℕ) : List (ℕ → ℕ) :=
  (mapTable.filter fun a => (actionIds p).contains a.1).map fun a => listCode a.2
theorem actions_valid (p : MaskPartial ℕ) (g : ℕ → ℕ) (hg : g ∈ actions p) :
    ∃ e : A ≃+ A, ∀ a, g (code a) = code (e a) := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
  exact equiv_of_code 27 code decode code_inj code_bound decode_code diff diff_code _
    (mapTable_valid a (List.mem_filter.mp ha).1)
def choices := encodedMinChoices all actions

def shiftTable : Array (List ShiftRule) := (
  [
  [⟨false, 0, 134217727⟩],
  [⟨true, 26, 67108864⟩, ⟨false, 1, 67108863⟩],
  [⟨true, 25, 100663296⟩, ⟨false, 2, 33554431⟩],
  [⟨true, 24, 117440512⟩, ⟨false, 3, 16777215⟩],
  [⟨true, 23, 125829120⟩, ⟨false, 4, 8388607⟩],
  [⟨true, 22, 130023424⟩, ⟨false, 5, 4194303⟩],
  [⟨true, 21, 132120576⟩, ⟨false, 6, 2097151⟩],
  [⟨true, 20, 133169152⟩, ⟨false, 7, 1048575⟩],
  [⟨true, 19, 133693440⟩, ⟨false, 8, 524287⟩],
  [⟨true, 18, 133955584⟩, ⟨false, 9, 262143⟩],
  [⟨true, 17, 134086656⟩, ⟨false, 10, 131071⟩],
  [⟨true, 16, 134152192⟩, ⟨false, 11, 65535⟩],
  [⟨true, 15, 134184960⟩, ⟨false, 12, 32767⟩],
  [⟨true, 14, 134201344⟩, ⟨false, 13, 16383⟩],
  [⟨true, 13, 134209536⟩, ⟨false, 14, 8191⟩],
  [⟨true, 12, 134213632⟩, ⟨false, 15, 4095⟩],
  [⟨true, 11, 134215680⟩, ⟨false, 16, 2047⟩],
  [⟨true, 10, 134216704⟩, ⟨false, 17, 1023⟩],
  [⟨true, 9, 134217216⟩, ⟨false, 18, 511⟩],
  [⟨true, 8, 134217472⟩, ⟨false, 19, 255⟩],
  [⟨true, 7, 134217600⟩, ⟨false, 20, 127⟩],
  [⟨true, 6, 134217664⟩, ⟨false, 21, 63⟩],
  [⟨true, 5, 134217696⟩, ⟨false, 22, 31⟩],
  [⟨true, 4, 134217712⟩, ⟨false, 23, 15⟩],
  [⟨true, 3, 134217720⟩, ⟨false, 24, 7⟩],
  [⟨true, 2, 134217724⟩, ⟨false, 25, 3⟩],
  [⟨true, 1, 134217726⟩, ⟨false, 26, 1⟩],
]).toArray
def shifts (y : ℕ) : List ShiftRule := shiftTable[y]?.getD []
theorem shifts_sound : ∀ a y : Fin 27, translatedSources (shifts y) a = [diff a y] := by decide
theorem choices_bound (p : MaskPartial ℕ) (v : Vertex) (a : ℕ) (ha : a ∈ choices p v) : a < 27 :=
  List.mem_range.mp (List.mem_filter.mp ha).1
end E34C.Mixed27
