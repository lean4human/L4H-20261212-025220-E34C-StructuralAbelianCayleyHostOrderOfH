import MixedGroup
import EncodedSplit
import TreeCertificate
import SortedMin

namespace E34C.Sorted31
def factors : List ℕ := [31]
instance factorNonZero (i : Fin factors.length) : NeZero (factors.get i) :=
  factor_pos_neZero factors (by simp [factors]) i
abbrev A := MixedGroup factors
def vs : List A := mixedValues factors
def decode := mixedDecode factors
def code := mixedCode factors
def diff (a b : ℕ) : ℕ := (a + 31 - b) % 31
def all := List.range 31
theorem all_mem : ∀ x : A, x ∈ vs := by decide
theorem nodup : vs.Nodup := by decide
theorem code_inj : Function.Injective code := by intro x y; revert x y; decide
theorem code_bound : ∀ a : A, code a < 31 := by decide
theorem decode_code : ∀ a : Fin 31, code (decode a) = a := by decide
theorem diff_code : ∀ a b : A, diff (code a) (code b) = code (a-b) := by decide
theorem vs_code : vs.map code = all := by decide
theorem zero_code : code (0 : A) = 0 := by decide
def amap0 : List ℕ := [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29]
theorem ok0 : ValidCode 31 diff (listCode amap0) := by decide
def amap1 : List ℕ := [0, 16, 1, 17, 2, 18, 3, 19, 4, 20, 5, 21, 6, 22, 7, 23, 8, 24, 9, 25, 10, 26, 11, 27, 12, 28, 13, 29, 14, 30, 15]
theorem ok1 : ValidCode 31 diff (listCode amap1) := by decide
def amap2 : List ℕ := [0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 2, 5, 8, 11, 14, 17, 20, 23, 26, 29, 1, 4, 7, 10, 13, 16, 19, 22, 25, 28]
theorem ok2 : ValidCode 31 diff (listCode amap2) := by decide
def amap3 : List ℕ := [0, 7, 14, 21, 28, 4, 11, 18, 25, 1, 8, 15, 22, 29, 5, 12, 19, 26, 2, 9, 16, 23, 30, 6, 13, 20, 27, 3, 10, 17, 24]
theorem ok3 : ValidCode 31 diff (listCode amap3) := by decide
def amap4 : List ℕ := [0, 5, 10, 15, 20, 25, 30, 4, 9, 14, 19, 24, 29, 3, 8, 13, 18, 23, 28, 2, 7, 12, 17, 22, 27, 1, 6, 11, 16, 21, 26]
theorem ok4 : ValidCode 31 diff (listCode amap4) := by decide
def amap5 : List ℕ := [0, 11, 22, 2, 13, 24, 4, 15, 26, 6, 17, 28, 8, 19, 30, 10, 21, 1, 12, 23, 3, 14, 25, 5, 16, 27, 7, 18, 29, 9, 20]
theorem ok5 : ValidCode 31 diff (listCode amap5) := by decide
def mapTable : List (ℕ × List ℕ) := [(0, amap0), (1, amap1), (2, amap2), (3, amap3), (4, amap4), (5, amap5)]
theorem mapTable_valid (p : ℕ × List ℕ) (hp : p ∈ mapTable) : ValidCode 31 diff (listCode p.2) := by
  simp only [mapTable,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok0
  · exact ok1
  · exact ok2
  · exact ok3
  · exact ok4
  · exact ok5
def lookupIds (k : ℕ) : List ℕ := if k = 64 then [0, 1, 2, 3, 4, 5] else []
def actionIds (p : MaskPartial ℕ) : List ℕ :=
  lookupIds (p.labels.foldl (fun k x => 64*k+x.2) 1)
def actions (p : MaskPartial ℕ) : List (ℕ → ℕ) :=
  (mapTable.filter fun a => (actionIds p).contains a.1).map fun a => listCode a.2
theorem actions_valid (p : MaskPartial ℕ) (g : ℕ → ℕ) (hg : g ∈ actions p) :
    ∃ e : A ≃+ A, ∀ a, g (code a) = code (e a) := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
  exact equiv_of_code 31 code decode code_inj code_bound decode_code diff diff_code _
    (mapTable_valid a (List.mem_filter.mp ha).1)
def choices := encodedSortedMinChoices all actions

def shiftTable : Array (List ShiftRule) := (
  [
  [⟨false, 0, 2147483647⟩],
  [⟨true, 30, 1073741824⟩, ⟨false, 1, 1073741823⟩],
  [⟨true, 29, 1610612736⟩, ⟨false, 2, 536870911⟩],
  [⟨true, 28, 1879048192⟩, ⟨false, 3, 268435455⟩],
  [⟨true, 27, 2013265920⟩, ⟨false, 4, 134217727⟩],
  [⟨true, 26, 2080374784⟩, ⟨false, 5, 67108863⟩],
  [⟨true, 25, 2113929216⟩, ⟨false, 6, 33554431⟩],
  [⟨true, 24, 2130706432⟩, ⟨false, 7, 16777215⟩],
  [⟨true, 23, 2139095040⟩, ⟨false, 8, 8388607⟩],
  [⟨true, 22, 2143289344⟩, ⟨false, 9, 4194303⟩],
  [⟨true, 21, 2145386496⟩, ⟨false, 10, 2097151⟩],
  [⟨true, 20, 2146435072⟩, ⟨false, 11, 1048575⟩],
  [⟨true, 19, 2146959360⟩, ⟨false, 12, 524287⟩],
  [⟨true, 18, 2147221504⟩, ⟨false, 13, 262143⟩],
  [⟨true, 17, 2147352576⟩, ⟨false, 14, 131071⟩],
  [⟨true, 16, 2147418112⟩, ⟨false, 15, 65535⟩],
  [⟨true, 15, 2147450880⟩, ⟨false, 16, 32767⟩],
  [⟨true, 14, 2147467264⟩, ⟨false, 17, 16383⟩],
  [⟨true, 13, 2147475456⟩, ⟨false, 18, 8191⟩],
  [⟨true, 12, 2147479552⟩, ⟨false, 19, 4095⟩],
  [⟨true, 11, 2147481600⟩, ⟨false, 20, 2047⟩],
  [⟨true, 10, 2147482624⟩, ⟨false, 21, 1023⟩],
  [⟨true, 9, 2147483136⟩, ⟨false, 22, 511⟩],
  [⟨true, 8, 2147483392⟩, ⟨false, 23, 255⟩],
  [⟨true, 7, 2147483520⟩, ⟨false, 24, 127⟩],
  [⟨true, 6, 2147483584⟩, ⟨false, 25, 63⟩],
  [⟨true, 5, 2147483616⟩, ⟨false, 26, 31⟩],
  [⟨true, 4, 2147483632⟩, ⟨false, 27, 15⟩],
  [⟨true, 3, 2147483640⟩, ⟨false, 28, 7⟩],
  [⟨true, 2, 2147483644⟩, ⟨false, 29, 3⟩],
  [⟨true, 1, 2147483646⟩, ⟨false, 30, 1⟩],
]).toArray
def shifts (y : ℕ) : List ShiftRule := shiftTable[y]?.getD []
theorem shifts_sound : ∀ a y : Fin 31, translatedSources (shifts y) a = [diff a y] := by decide
theorem choices_bound (p : MaskPartial ℕ) (v : Vertex) (a : ℕ) (ha : a ∈ choices p v) : a < 31 :=
  List.mem_range.mp (List.mem_filter.mp ha).1
end E34C.Sorted31
