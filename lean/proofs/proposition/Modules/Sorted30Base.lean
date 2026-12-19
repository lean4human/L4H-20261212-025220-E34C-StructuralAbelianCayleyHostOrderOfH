import MixedGroup
import EncodedSplit
import TreeCertificate
import SortedMin

namespace E34C.Sorted30
def factors : List ℕ := [30]
instance factorNonZero (i : Fin factors.length) : NeZero (factors.get i) :=
  factor_pos_neZero factors (by simp [factors]) i
abbrev A := MixedGroup factors
def vs : List A := mixedValues factors
def decode := mixedDecode factors
def code := mixedCode factors
def diff (a b : ℕ) : ℕ := (a + 30 - b) % 30
def all := List.range 30
theorem all_mem : ∀ x : A, x ∈ vs := by decide
theorem nodup : vs.Nodup := by decide
theorem code_inj : Function.Injective code := by intro x y; revert x y; decide
theorem code_bound : ∀ a : A, code a < 30 := by decide
theorem decode_code : ∀ a : Fin 30, code (decode a) = a := by decide
theorem diff_code : ∀ a b : A, diff (code a) (code b) = code (a-b) := by decide
theorem vs_code : vs.map code = all := by decide
theorem zero_code : code (0 : A) = 0 := by decide
def amap0 : List ℕ := [0, 17, 4, 21, 8, 25, 12, 29, 16, 3, 20, 7, 24, 11, 28, 15, 2, 19, 6, 23, 10, 27, 14, 1, 18, 5, 22, 9, 26, 13]
theorem ok0 : ValidCode 30 diff (listCode amap0) := by decide
def amap1 : List ℕ := [0, 13, 26, 9, 22, 5, 18, 1, 14, 27, 10, 23, 6, 19, 2, 15, 28, 11, 24, 7, 20, 3, 16, 29, 12, 25, 8, 21, 4, 17]
theorem ok1 : ValidCode 30 diff (listCode amap1) := by decide
def amap2 : List ℕ := [0, 23, 16, 9, 2, 25, 18, 11, 4, 27, 20, 13, 6, 29, 22, 15, 8, 1, 24, 17, 10, 3, 26, 19, 12, 5, 28, 21, 14, 7]
theorem ok2 : ValidCode 30 diff (listCode amap2) := by decide
def amap3 : List ℕ := [0, 11, 22, 3, 14, 25, 6, 17, 28, 9, 20, 1, 12, 23, 4, 15, 26, 7, 18, 29, 10, 21, 2, 13, 24, 5, 16, 27, 8, 19]
theorem ok3 : ValidCode 30 diff (listCode amap3) := by decide
def amap4 : List ℕ := [0, 7, 14, 21, 28, 5, 12, 19, 26, 3, 10, 17, 24, 1, 8, 15, 22, 29, 6, 13, 20, 27, 4, 11, 18, 25, 2, 9, 16, 23]
theorem ok4 : ValidCode 30 diff (listCode amap4) := by decide
def amap5 : List ℕ := [0, 19, 8, 27, 16, 5, 24, 13, 2, 21, 10, 29, 18, 7, 26, 15, 4, 23, 12, 1, 20, 9, 28, 17, 6, 25, 14, 3, 22, 11]
theorem ok5 : ValidCode 30 diff (listCode amap5) := by decide
def mapTable : List (ℕ × List ℕ) := [(0, amap0), (1, amap1), (2, amap2), (3, amap3), (4, amap4), (5, amap5)]
theorem mapTable_valid (p : ℕ × List ℕ) (hp : p ∈ mapTable) : ValidCode 30 diff (listCode p.2) := by
  simp only [mapTable,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok0
  · exact ok1
  · exact ok2
  · exact ok3
  · exact ok4
  · exact ok5
def lookupIds (k : ℕ) : List ℕ := if k < 20734144 then (if k < 311680 then (if k < 283584 then (if k < 4480 then (if k < 4288 then (if k = 64 then [0, 1, 2] else []) else (if k < 4416 then (if k = 4288 then [3] else []) else (if k = 4416 then [4, 1, 5] else []))) else (if k < 5056 then (if k < 4736 then (if k = 4480 then [3] else []) else (if k = 4736 then [4, 1, 5] else [])) else (if k < 275392 then (if k = 5056 then [0, 1, 2] else []) else (if k = 275392 then [3] else [])))) else (if k < 299392 then (if k < 287680 then (if k < 286912 then (if k = 283584 then [4, 1, 5] else []) else (if k = 286912 then [3] else [])) else (if k < 299200 then (if k = 287680 then [3] else []) else (if k = 299200 then [3] else []))) else (if k < 304064 then (if k < 303424 then (if k = 299392 then [3] else []) else (if k = 303424 then [4, 1, 5] else [])) else (if k < 311488 then (if k = 304064 then [4, 1, 5] else []) else (if k = 311488 then [3] else []))))) else (if k < 348352 then (if k < 323968 then (if k < 323776 then (if k = 311680 then [3] else []) else (if k < 323904 then (if k = 323776 then [3] else []) else (if k = 323904 then [4, 1, 5] else []))) else (if k < 336064 then (if k < 324224 then (if k = 323968 then [3] else []) else (if k = 324224 then [4, 1, 5] else [])) else (if k < 344384 then (if k = 336064 then [3] else []) else (if k = 344384 then [4, 1, 5] else [])))) else (if k < 373120 then (if k < 360640 then (if k < 348544 then (if k = 348352 then [3] else []) else (if k = 348544 then [3] else [])) else (if k < 365184 then (if k = 360640 then [3] else []) else (if k = 365184 then [4, 1, 5] else []))) else (if k < 19947712 then (if k < 18363328 then (if k = 373120 then [3] else []) else (if k = 18363328 then [3] else [])) else (if k < 19948480 then (if k = 19947712 then [3] else []) else (if k = 19948480 then [3] else [])))))) else (if k < 23142592 then (if k < 22062016 then (if k < 21521344 then (if k < 20758912 then (if k = 20734144 then [3] else []) else (if k < 21520576 then (if k = 20758912 then [3] else []) else (if k = 21520576 then [3] else []))) else (if k < 21545152 then (if k < 21532864 then (if k = 21521344 then [3] else []) else (if k = 21532864 then [3] else [])) else (if k < 22061376 then (if k = 21545152 then [3] else []) else (if k = 22061376 then [4, 1, 5] else [])))) else (if k < 22343872 then (if k < 22319488 then (if k < 22307008 then (if k = 22062016 then [4, 1, 5] else []) else (if k = 22307008 then [3] else [])) else (if k < 22331776 then (if k = 22319488 then [3] else []) else (if k = 22331776 then [3] else []))) else (if k < 23094208 then (if k < 23093440 then (if k = 22343872 then [3] else []) else (if k = 23093440 then [3] else [])) else (if k < 23118016 then (if k = 23094208 then [3] else []) else (if k = 23118016 then [3] else []))))) else (if k < 1328570560 then (if k < 23916928 then (if k < 23868352 then (if k = 23142592 then [3] else []) else (if k < 23904640 then (if k = 23868352 then [3] else []) else (if k = 23904640 then [3] else []))) else (if k < 1230266560 then (if k < 1131200896 then (if k = 23916928 then [3] else []) else (if k = 1131200896 then [3] else [])) else (if k < 1279824064 then (if k = 1230266560 then [3] else []) else (if k = 1279824064 then [3] else [])))) else (if k < 1382859136 then (if k < 1331740864 then (if k < 1331716288 then (if k = 1328570560 then [3] else []) else (if k = 1331716288 then [3] else [])) else (if k < 1381286272 then (if k = 1331740864 then [3] else []) else (if k = 1381286272 then [3] else []))) else (if k < 1481924800 then (if k < 1430806720 then (if k = 1382859136 then [3] else []) else (if k = 1430806720 then [3] else [])) else (if k < 1532281216 then (if k = 1481924800 then [3] else []) else (if k = 1532281216 then [3] else []))))))
def actionIds (p : MaskPartial ℕ) : List ℕ :=
  lookupIds (p.labels.foldl (fun k x => 64*k+x.2) 1)
def actions (p : MaskPartial ℕ) : List (ℕ → ℕ) :=
  (mapTable.filter fun a => (actionIds p).contains a.1).map fun a => listCode a.2
theorem actions_valid (p : MaskPartial ℕ) (g : ℕ → ℕ) (hg : g ∈ actions p) :
    ∃ e : A ≃+ A, ∀ a, g (code a) = code (e a) := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
  exact equiv_of_code 30 code decode code_inj code_bound decode_code diff diff_code _
    (mapTable_valid a (List.mem_filter.mp ha).1)
def choices := encodedSortedMinChoices all actions

def shiftTable : Array (List ShiftRule) := (
  [
  [⟨false, 0, 1073741823⟩],
  [⟨true, 29, 536870912⟩, ⟨false, 1, 536870911⟩],
  [⟨true, 28, 805306368⟩, ⟨false, 2, 268435455⟩],
  [⟨true, 27, 939524096⟩, ⟨false, 3, 134217727⟩],
  [⟨true, 26, 1006632960⟩, ⟨false, 4, 67108863⟩],
  [⟨true, 25, 1040187392⟩, ⟨false, 5, 33554431⟩],
  [⟨true, 24, 1056964608⟩, ⟨false, 6, 16777215⟩],
  [⟨true, 23, 1065353216⟩, ⟨false, 7, 8388607⟩],
  [⟨true, 22, 1069547520⟩, ⟨false, 8, 4194303⟩],
  [⟨true, 21, 1071644672⟩, ⟨false, 9, 2097151⟩],
  [⟨true, 20, 1072693248⟩, ⟨false, 10, 1048575⟩],
  [⟨true, 19, 1073217536⟩, ⟨false, 11, 524287⟩],
  [⟨true, 18, 1073479680⟩, ⟨false, 12, 262143⟩],
  [⟨true, 17, 1073610752⟩, ⟨false, 13, 131071⟩],
  [⟨true, 16, 1073676288⟩, ⟨false, 14, 65535⟩],
  [⟨true, 15, 1073709056⟩, ⟨false, 15, 32767⟩],
  [⟨true, 14, 1073725440⟩, ⟨false, 16, 16383⟩],
  [⟨true, 13, 1073733632⟩, ⟨false, 17, 8191⟩],
  [⟨true, 12, 1073737728⟩, ⟨false, 18, 4095⟩],
  [⟨true, 11, 1073739776⟩, ⟨false, 19, 2047⟩],
  [⟨true, 10, 1073740800⟩, ⟨false, 20, 1023⟩],
  [⟨true, 9, 1073741312⟩, ⟨false, 21, 511⟩],
  [⟨true, 8, 1073741568⟩, ⟨false, 22, 255⟩],
  [⟨true, 7, 1073741696⟩, ⟨false, 23, 127⟩],
  [⟨true, 6, 1073741760⟩, ⟨false, 24, 63⟩],
  [⟨true, 5, 1073741792⟩, ⟨false, 25, 31⟩],
  [⟨true, 4, 1073741808⟩, ⟨false, 26, 15⟩],
  [⟨true, 3, 1073741816⟩, ⟨false, 27, 7⟩],
  [⟨true, 2, 1073741820⟩, ⟨false, 28, 3⟩],
  [⟨true, 1, 1073741822⟩, ⟨false, 29, 1⟩],
]).toArray
def shifts (y : ℕ) : List ShiftRule := shiftTable[y]?.getD []
theorem shifts_sound : ∀ a y : Fin 30, translatedSources (shifts y) a = [diff a y] := by decide
theorem choices_bound (p : MaskPartial ℕ) (v : Vertex) (a : ℕ) (ha : a ∈ choices p v) : a < 30 :=
  List.mem_range.mp (List.mem_filter.mp ha).1
end E34C.Sorted30
