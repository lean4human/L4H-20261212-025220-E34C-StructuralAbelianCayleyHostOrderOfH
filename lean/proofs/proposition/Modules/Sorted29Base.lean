import MixedGroup
import EncodedSplit
import TreeCertificate
import SortedMin

namespace E34C.Sorted29
def factors : List ℕ := [29]
instance factorNonZero (i : Fin factors.length) : NeZero (factors.get i) :=
  factor_pos_neZero factors (by simp [factors]) i
abbrev A := MixedGroup factors
def vs : List A := mixedValues factors
def decode := mixedDecode factors
def code := mixedCode factors
def diff (a b : ℕ) : ℕ := (a + 29 - b) % 29
def all := List.range 29
theorem all_mem : ∀ x : A, x ∈ vs := by decide
theorem nodup : vs.Nodup := by decide
theorem code_inj : Function.Injective code := by intro x y; revert x y; decide
theorem code_bound : ∀ a : A, code a < 29 := by decide
theorem decode_code : ∀ a : Fin 29, code (decode a) = a := by decide
theorem diff_code : ∀ a b : A, diff (code a) (code b) = code (a-b) := by decide
theorem vs_code : vs.map code = all := by decide
theorem zero_code : code (0 : A) = 0 := by decide
def amap0 : List ℕ := [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27]
theorem ok0 : ValidCode 29 diff (listCode amap0) := by decide
def amap1 : List ℕ := [0, 15, 1, 16, 2, 17, 3, 18, 4, 19, 5, 20, 6, 21, 7, 22, 8, 23, 9, 24, 10, 25, 11, 26, 12, 27, 13, 28, 14]
theorem ok1 : ValidCode 29 diff (listCode amap1) := by decide
def amap2 : List ℕ := [0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 1, 4, 7, 10, 13, 16, 19, 22, 25, 28, 2, 5, 8, 11, 14, 17, 20, 23, 26]
theorem ok2 : ValidCode 29 diff (listCode amap2) := by decide
def amap3 : List ℕ := [0, 10, 20, 1, 11, 21, 2, 12, 22, 3, 13, 23, 4, 14, 24, 5, 15, 25, 6, 16, 26, 7, 17, 27, 8, 18, 28, 9, 19]
theorem ok3 : ValidCode 29 diff (listCode amap3) := by decide
def amap4 : List ℕ := [0, 5, 10, 15, 20, 25, 1, 6, 11, 16, 21, 26, 2, 7, 12, 17, 22, 27, 3, 8, 13, 18, 23, 28, 4, 9, 14, 19, 24]
theorem ok4 : ValidCode 29 diff (listCode amap4) := by decide
def amap5 : List ℕ := [0, 6, 12, 18, 24, 1, 7, 13, 19, 25, 2, 8, 14, 20, 26, 3, 9, 15, 21, 27, 4, 10, 16, 22, 28, 5, 11, 17, 23]
theorem ok5 : ValidCode 29 diff (listCode amap5) := by decide
def mapTable : List (ℕ × List ℕ) := [(0, amap0), (1, amap1), (2, amap2), (3, amap3), (4, amap4), (5, amap5)]
theorem mapTable_valid (p : ℕ × List ℕ) (hp : p ∈ mapTable) : ValidCode 29 diff (listCode p.2) := by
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
  exact equiv_of_code 29 code decode code_inj code_bound decode_code diff diff_code _
    (mapTable_valid a (List.mem_filter.mp ha).1)
def choices := encodedSortedMinChoices all actions

def shiftTable : Array (List ShiftRule) := (
  [
  [⟨false, 0, 536870911⟩],
  [⟨true, 28, 268435456⟩, ⟨false, 1, 268435455⟩],
  [⟨true, 27, 402653184⟩, ⟨false, 2, 134217727⟩],
  [⟨true, 26, 469762048⟩, ⟨false, 3, 67108863⟩],
  [⟨true, 25, 503316480⟩, ⟨false, 4, 33554431⟩],
  [⟨true, 24, 520093696⟩, ⟨false, 5, 16777215⟩],
  [⟨true, 23, 528482304⟩, ⟨false, 6, 8388607⟩],
  [⟨true, 22, 532676608⟩, ⟨false, 7, 4194303⟩],
  [⟨true, 21, 534773760⟩, ⟨false, 8, 2097151⟩],
  [⟨true, 20, 535822336⟩, ⟨false, 9, 1048575⟩],
  [⟨true, 19, 536346624⟩, ⟨false, 10, 524287⟩],
  [⟨true, 18, 536608768⟩, ⟨false, 11, 262143⟩],
  [⟨true, 17, 536739840⟩, ⟨false, 12, 131071⟩],
  [⟨true, 16, 536805376⟩, ⟨false, 13, 65535⟩],
  [⟨true, 15, 536838144⟩, ⟨false, 14, 32767⟩],
  [⟨true, 14, 536854528⟩, ⟨false, 15, 16383⟩],
  [⟨true, 13, 536862720⟩, ⟨false, 16, 8191⟩],
  [⟨true, 12, 536866816⟩, ⟨false, 17, 4095⟩],
  [⟨true, 11, 536868864⟩, ⟨false, 18, 2047⟩],
  [⟨true, 10, 536869888⟩, ⟨false, 19, 1023⟩],
  [⟨true, 9, 536870400⟩, ⟨false, 20, 511⟩],
  [⟨true, 8, 536870656⟩, ⟨false, 21, 255⟩],
  [⟨true, 7, 536870784⟩, ⟨false, 22, 127⟩],
  [⟨true, 6, 536870848⟩, ⟨false, 23, 63⟩],
  [⟨true, 5, 536870880⟩, ⟨false, 24, 31⟩],
  [⟨true, 4, 536870896⟩, ⟨false, 25, 15⟩],
  [⟨true, 3, 536870904⟩, ⟨false, 26, 7⟩],
  [⟨true, 2, 536870908⟩, ⟨false, 27, 3⟩],
  [⟨true, 1, 536870910⟩, ⟨false, 28, 1⟩],
]).toArray
def shifts (y : ℕ) : List ShiftRule := shiftTable[y]?.getD []
theorem shifts_sound : ∀ a y : Fin 29, translatedSources (shifts y) a = [diff a y] := by decide
theorem choices_bound (p : MaskPartial ℕ) (v : Vertex) (a : ℕ) (ha : a ∈ choices p v) : a < 29 :=
  List.mem_range.mp (List.mem_filter.mp ha).1
end E34C.Sorted29
