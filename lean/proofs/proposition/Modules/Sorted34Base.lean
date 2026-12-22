import MixedGroup
import EncodedSplit
import TreeCertificate
import SortedMin

namespace E34C.Sorted34
def factors : List ℕ := [34]
instance factorNonZero (i : Fin factors.length) : NeZero (factors.get i) :=
  factor_pos_neZero factors (by simp [factors]) i
abbrev A := MixedGroup factors
def vs : List A := mixedValues factors
def decode := mixedDecode factors
def code := mixedCode factors
def diff (a b : ℕ) : ℕ := (a + 34 - b) % 34
def all := List.range 34
theorem all_mem : ∀ x : A, x ∈ vs := by decide
theorem nodup : vs.Nodup := by decide
theorem code_inj : Function.Injective code := by intro x y; revert x y; decide
theorem code_bound : ∀ a : A, code a < 34 := by decide
theorem decode_code : ∀ a : Fin 34, code (decode a) = a := by decide
theorem diff_code : ∀ a b : A, diff (code a) (code b) = code (a-b) := by decide
theorem vs_code : vs.map code = all := by decide
theorem zero_code : code (0 : A) = 0 := by decide
def amap0 : List ℕ := [0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 2, 5, 8, 11, 14, 17, 20, 23, 26, 29, 32, 1, 4, 7, 10, 13, 16, 19, 22, 25, 28, 31]
theorem ok0 : ValidCode 34 diff (listCode amap0) := by decide
def amap1 : List ℕ := [0, 31, 28, 25, 22, 19, 16, 13, 10, 7, 4, 1, 32, 29, 26, 23, 20, 17, 14, 11, 8, 5, 2, 33, 30, 27, 24, 21, 18, 15, 12, 9, 6, 3]
theorem ok1 : ValidCode 34 diff (listCode amap1) := by decide
def amap2 : List ℕ := [0, 5, 10, 15, 20, 25, 30, 1, 6, 11, 16, 21, 26, 31, 2, 7, 12, 17, 22, 27, 32, 3, 8, 13, 18, 23, 28, 33, 4, 9, 14, 19, 24, 29]
theorem ok2 : ValidCode 34 diff (listCode amap2) := by decide
def amap3 : List ℕ := [0, 23, 12, 1, 24, 13, 2, 25, 14, 3, 26, 15, 4, 27, 16, 5, 28, 17, 6, 29, 18, 7, 30, 19, 8, 31, 20, 9, 32, 21, 10, 33, 22, 11]
theorem ok3 : ValidCode 34 diff (listCode amap3) := by decide
def amap4 : List ℕ := [0, 7, 14, 21, 28, 1, 8, 15, 22, 29, 2, 9, 16, 23, 30, 3, 10, 17, 24, 31, 4, 11, 18, 25, 32, 5, 12, 19, 26, 33, 6, 13, 20, 27]
theorem ok4 : ValidCode 34 diff (listCode amap4) := by decide
def amap5 : List ℕ := [0, 9, 18, 27, 2, 11, 20, 29, 4, 13, 22, 31, 6, 15, 24, 33, 8, 17, 26, 1, 10, 19, 28, 3, 12, 21, 30, 5, 14, 23, 32, 7, 16, 25]
theorem ok5 : ValidCode 34 diff (listCode amap5) := by decide
def mapTable : List (ℕ × List ℕ) := [(0, amap0), (1, amap1), (2, amap2), (3, amap3), (4, amap4), (5, amap5)]
theorem mapTable_valid (p : ℕ × List ℕ) (hp : p ∈ mapTable) : ValidCode 34 diff (listCode p.2) := by
  simp only [mapTable,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok0
  · exact ok1
  · exact ok2
  · exact ok3
  · exact ok4
  · exact ok5
def lookupIds (k : ℕ) : List ℕ := if k < 5184 then (if k = 64 then [0, 1, 2, 3, 4, 5] else []) else (if k = 5184 then [0, 1, 2, 3, 4, 5] else [])
def actionIds (p : MaskPartial ℕ) : List ℕ :=
  lookupIds (p.labels.foldl (fun k x => 64*k+x.2) 1)
def actions (p : MaskPartial ℕ) : List (ℕ → ℕ) :=
  (mapTable.filter fun a => (actionIds p).contains a.1).map fun a => listCode a.2
theorem actions_valid (p : MaskPartial ℕ) (g : ℕ → ℕ) (hg : g ∈ actions p) :
    ∃ e : A ≃+ A, ∀ a, g (code a) = code (e a) := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
  exact equiv_of_code 34 code decode code_inj code_bound decode_code diff diff_code _
    (mapTable_valid a (List.mem_filter.mp ha).1)
def choices := encodedSortedMinChoices all actions

def shiftTable : Array (List ShiftRule) := (
  [
  [⟨false, 0, 17179869183⟩],
  [⟨true, 33, 8589934592⟩, ⟨false, 1, 8589934591⟩],
  [⟨true, 32, 12884901888⟩, ⟨false, 2, 4294967295⟩],
  [⟨true, 31, 15032385536⟩, ⟨false, 3, 2147483647⟩],
  [⟨true, 30, 16106127360⟩, ⟨false, 4, 1073741823⟩],
  [⟨true, 29, 16642998272⟩, ⟨false, 5, 536870911⟩],
  [⟨true, 28, 16911433728⟩, ⟨false, 6, 268435455⟩],
  [⟨true, 27, 17045651456⟩, ⟨false, 7, 134217727⟩],
  [⟨true, 26, 17112760320⟩, ⟨false, 8, 67108863⟩],
  [⟨true, 25, 17146314752⟩, ⟨false, 9, 33554431⟩],
  [⟨true, 24, 17163091968⟩, ⟨false, 10, 16777215⟩],
  [⟨true, 23, 17171480576⟩, ⟨false, 11, 8388607⟩],
  [⟨true, 22, 17175674880⟩, ⟨false, 12, 4194303⟩],
  [⟨true, 21, 17177772032⟩, ⟨false, 13, 2097151⟩],
  [⟨true, 20, 17178820608⟩, ⟨false, 14, 1048575⟩],
  [⟨true, 19, 17179344896⟩, ⟨false, 15, 524287⟩],
  [⟨true, 18, 17179607040⟩, ⟨false, 16, 262143⟩],
  [⟨true, 17, 17179738112⟩, ⟨false, 17, 131071⟩],
  [⟨true, 16, 17179803648⟩, ⟨false, 18, 65535⟩],
  [⟨true, 15, 17179836416⟩, ⟨false, 19, 32767⟩],
  [⟨true, 14, 17179852800⟩, ⟨false, 20, 16383⟩],
  [⟨true, 13, 17179860992⟩, ⟨false, 21, 8191⟩],
  [⟨true, 12, 17179865088⟩, ⟨false, 22, 4095⟩],
  [⟨true, 11, 17179867136⟩, ⟨false, 23, 2047⟩],
  [⟨true, 10, 17179868160⟩, ⟨false, 24, 1023⟩],
  [⟨true, 9, 17179868672⟩, ⟨false, 25, 511⟩],
  [⟨true, 8, 17179868928⟩, ⟨false, 26, 255⟩],
  [⟨true, 7, 17179869056⟩, ⟨false, 27, 127⟩],
  [⟨true, 6, 17179869120⟩, ⟨false, 28, 63⟩],
  [⟨true, 5, 17179869152⟩, ⟨false, 29, 31⟩],
  [⟨true, 4, 17179869168⟩, ⟨false, 30, 15⟩],
  [⟨true, 3, 17179869176⟩, ⟨false, 31, 7⟩],
  [⟨true, 2, 17179869180⟩, ⟨false, 32, 3⟩],
  [⟨true, 1, 17179869182⟩, ⟨false, 33, 1⟩],
]).toArray
def shifts (y : ℕ) : List ShiftRule := shiftTable[y]?.getD []
theorem shifts_sound : ∀ a y : Fin 34, translatedSources (shifts y) a = [diff a y] := by decide
theorem choices_bound (p : MaskPartial ℕ) (v : Vertex) (a : ℕ) (ha : a ∈ choices p v) : a < 34 :=
  List.mem_range.mp (List.mem_filter.mp ha).1
end E34C.Sorted34
