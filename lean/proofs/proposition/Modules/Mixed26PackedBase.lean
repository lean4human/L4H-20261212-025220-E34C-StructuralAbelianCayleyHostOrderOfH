import MixedGroup
import EncodedSplit
import TreeCertificate

namespace E34C.Mixed26
def factors : List ℕ := [26]
instance factorNonZero (i : Fin factors.length) : NeZero (factors.get i) :=
  factor_pos_neZero factors (by simp [factors]) i
abbrev A := MixedGroup factors
def vs : List A := mixedValues factors
def decode := mixedDecode factors
def code := mixedCode factors
def diff (a b : ℕ) : ℕ := (a + 26 - b) % 26
def all := List.range 26
theorem all_mem : ∀ x : A, x ∈ vs := by decide
theorem nodup : vs.Nodup := by decide
theorem code_inj : Function.Injective code := by intro x y; revert x y; decide
theorem code_bound : ∀ a : A, code a < 26 := by decide
theorem decode_code : ∀ a : Fin 26, code (decode a) = a := by decide
theorem diff_code : ∀ a b : A, diff (code a) (code b) = code (a-b) := by decide
theorem vs_code : vs.map code = all := by decide
theorem zero_code : code (0 : A) = 0 := by decide
def amap0 : List ℕ := [0, 3, 6, 9, 12, 15, 18, 21, 24, 1, 4, 7, 10, 13, 16, 19, 22, 25, 2, 5, 8, 11, 14, 17, 20, 23]
theorem ok0 : ValidCode 26 diff (listCode amap0) := by decide
def amap1 : List ℕ := [0, 23, 20, 17, 14, 11, 8, 5, 2, 25, 22, 19, 16, 13, 10, 7, 4, 1, 24, 21, 18, 15, 12, 9, 6, 3]
theorem ok1 : ValidCode 26 diff (listCode amap1) := by decide
def amap2 : List ℕ := [0, 9, 18, 1, 10, 19, 2, 11, 20, 3, 12, 21, 4, 13, 22, 5, 14, 23, 6, 15, 24, 7, 16, 25, 8, 17]
theorem ok2 : ValidCode 26 diff (listCode amap2) := by decide
def amap3 : List ℕ := [0, 7, 14, 21, 2, 9, 16, 23, 4, 11, 18, 25, 6, 13, 20, 1, 8, 15, 22, 3, 10, 17, 24, 5, 12, 19]
theorem ok3 : ValidCode 26 diff (listCode amap3) := by decide
def amap4 : List ℕ := [0, 11, 22, 7, 18, 3, 14, 25, 10, 21, 6, 17, 2, 13, 24, 9, 20, 5, 16, 1, 12, 23, 8, 19, 4, 15]
theorem ok4 : ValidCode 26 diff (listCode amap4) := by decide
def mapTable : List (ℕ × List ℕ) := [(0, amap0), (1, amap1), (2, amap2), (3, amap3), (4, amap4)]
theorem mapTable_valid (p : ℕ × List ℕ) (hp : p ∈ mapTable) : ValidCode 26 diff (listCode p.2) := by
  simp only [mapTable,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact ok0
  · exact ok1
  · exact ok2
  · exact ok3
  · exact ok4
def autTable : List (List ℕ × List ℕ) := [
  ([0], [0, 1, 2, 3, 4]),
  ([13, 0], [0, 1, 2, 3, 4]),
]
def actionIds (p : MaskPartial ℕ) : List ℕ :=
  (autTable.lookup (p.labels.map Prod.snd)).getD []
def actions (p : MaskPartial ℕ) : List (ℕ → ℕ) :=
  (mapTable.filter fun a => (actionIds p).contains a.1).map fun a => listCode a.2
theorem actions_valid (p : MaskPartial ℕ) (g : ℕ → ℕ) (hg : g ∈ actions p) :
    ∃ e : A ≃+ A, ∀ a, g (code a) = code (e a) := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
  exact equiv_of_code 26 code decode code_inj code_bound decode_code diff diff_code _
    (mapTable_valid a (List.mem_filter.mp ha).1)
def choices := encodedMinChoices all actions

def shiftTable : Array (List ShiftRule) := (
  [
  [⟨false, 0, 67108863⟩],
  [⟨true, 25, 33554432⟩, ⟨false, 1, 33554431⟩],
  [⟨true, 24, 50331648⟩, ⟨false, 2, 16777215⟩],
  [⟨true, 23, 58720256⟩, ⟨false, 3, 8388607⟩],
  [⟨true, 22, 62914560⟩, ⟨false, 4, 4194303⟩],
  [⟨true, 21, 65011712⟩, ⟨false, 5, 2097151⟩],
  [⟨true, 20, 66060288⟩, ⟨false, 6, 1048575⟩],
  [⟨true, 19, 66584576⟩, ⟨false, 7, 524287⟩],
  [⟨true, 18, 66846720⟩, ⟨false, 8, 262143⟩],
  [⟨true, 17, 66977792⟩, ⟨false, 9, 131071⟩],
  [⟨true, 16, 67043328⟩, ⟨false, 10, 65535⟩],
  [⟨true, 15, 67076096⟩, ⟨false, 11, 32767⟩],
  [⟨true, 14, 67092480⟩, ⟨false, 12, 16383⟩],
  [⟨true, 13, 67100672⟩, ⟨false, 13, 8191⟩],
  [⟨true, 12, 67104768⟩, ⟨false, 14, 4095⟩],
  [⟨true, 11, 67106816⟩, ⟨false, 15, 2047⟩],
  [⟨true, 10, 67107840⟩, ⟨false, 16, 1023⟩],
  [⟨true, 9, 67108352⟩, ⟨false, 17, 511⟩],
  [⟨true, 8, 67108608⟩, ⟨false, 18, 255⟩],
  [⟨true, 7, 67108736⟩, ⟨false, 19, 127⟩],
  [⟨true, 6, 67108800⟩, ⟨false, 20, 63⟩],
  [⟨true, 5, 67108832⟩, ⟨false, 21, 31⟩],
  [⟨true, 4, 67108848⟩, ⟨false, 22, 15⟩],
  [⟨true, 3, 67108856⟩, ⟨false, 23, 7⟩],
  [⟨true, 2, 67108860⟩, ⟨false, 24, 3⟩],
  [⟨true, 1, 67108862⟩, ⟨false, 25, 1⟩],
]).toArray
def shifts (y : ℕ) : List ShiftRule := shiftTable[y]?.getD []
theorem shifts_sound : ∀ a y : Fin 26, translatedSources (shifts y) a = [diff a y] := by decide
theorem choices_bound (p : MaskPartial ℕ) (v : Vertex) (a : ℕ) (ha : a ∈ choices p v) : a < 26 :=
  List.mem_range.mp (List.mem_filter.mp ha).1
end E34C.Mixed26
