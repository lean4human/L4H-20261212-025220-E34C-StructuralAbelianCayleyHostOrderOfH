import High1x5Base
import EncodedSplit

namespace E34C.High1x5
namespace H5B46T4Defs
def all := List.range 32
def diff := highDiff 1 5
def choices := encodedTupleChoices all 5 [1, 2, 4, 8, 15]
def p0 : MaskPartial ℕ := ⟨[(none, 0)], 0, 0⟩
def p1 : MaskPartial ℕ := ⟨[(some (0, 4), 1), (none, 0)], 2, 0⟩
def rest0 : List Vertex := [some (0, 4), some (0, 0), some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
def p2 : MaskPartial ℕ := ⟨[(some (0, 0), 2), (some (0, 4), 1), (none, 0)], 10, 4⟩
def rest1 : List Vertex := [some (0, 0), some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
def p3 : MaskPartial ℕ := ⟨[(some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 42, 84⟩
def rest2 : List Vertex := [some (0, 1), some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
def p4 : MaskPartial ℕ := ⟨[(some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 5162, 852⟩
def rest3 : List Vertex := [some (0, 2), some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
def p5 : MaskPartial ℕ := ⟨[(some (0, 3), 15), (some (0, 2), 8), (some (0, 1), 4), (some (0, 0), 2), (some (0, 4), 1), (none, 0)], 15530, 50004⟩
def rest4 : List Vertex := [some (0, 3), some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
def rest5 : List Vertex := [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
theorem step1 : encodedSearch all diff 19 choices p0 rest0 = encodedSearch all diff 19 choices p1 rest1 := by
  change encodedSearch all diff 19 choices p0 (some (0, 4) :: rest1) = _
  rw [encodedSearch_fixedStep all diff 19 choices p0 (some (0, 4)) rest1 1 (by decide) (by decide) (by decide) (by decide) (by decide)]
  have heq : encodedExtend diff p0 (some (0, 4)) 1 = p1  := by rfl
  rw [heq]
theorem step2 : encodedSearch all diff 19 choices p1 rest1 = encodedSearch all diff 19 choices p2 rest2 := by
  change encodedSearch all diff 19 choices p1 (some (0, 0) :: rest2) = _
  rw [encodedSearch_fixedStep all diff 19 choices p1 (some (0, 0)) rest2 2 (by decide) (by decide) (by decide) (by decide) (by decide)]
  have heq : encodedExtend diff p1 (some (0, 0)) 2 = p2  := by rfl
  rw [heq]
theorem step3 : encodedSearch all diff 19 choices p2 rest2 = encodedSearch all diff 19 choices p3 rest3 := by
  change encodedSearch all diff 19 choices p2 (some (0, 1) :: rest3) = _
  rw [encodedSearch_fixedStep all diff 19 choices p2 (some (0, 1)) rest3 4 (by decide) (by decide) (by decide) (by decide) (by decide)]
  have heq : encodedExtend diff p2 (some (0, 1)) 4 = p3  := by rfl
  rw [heq]
theorem step4 : encodedSearch all diff 19 choices p3 rest3 = encodedSearch all diff 19 choices p4 rest4 := by
  change encodedSearch all diff 19 choices p3 (some (0, 2) :: rest4) = _
  rw [encodedSearch_fixedStep all diff 19 choices p3 (some (0, 2)) rest4 8 (by decide) (by decide) (by decide) (by decide) (by decide)]
  have heq : encodedExtend diff p3 (some (0, 2)) 8 = p4  := by rfl
  rw [heq]
theorem step5 : encodedSearch all diff 19 choices p4 rest4 = encodedSearch all diff 19 choices p5 rest5 := by
  change encodedSearch all diff 19 choices p4 (some (0, 3) :: rest5) = _
  rw [encodedSearch_fixedStep all diff 19 choices p4 (some (0, 3)) rest5 15 (by decide) (by decide) (by decide) (by decide) (by decide)]
  have heq : encodedExtend diff p4 (some (0, 3)) 15 = p5  := by rfl
  rw [heq]
def branch := encodedBranch all diff 19 choices p5 (some (1, 4)) [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]
theorem suffix : verify [1, 2, 4, 8, 15] = (encodedCrossPrune all diff p5 rest5 && all.any branch) := by
  change encodedSearch all diff 19 choices p0 rest0 = _
  rw [step1, step2, step3, step4, step5]
  change encodedSearch all diff 19 choices p5 (some (1, 4) :: [some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]) = _
  rw [encodedSearch_cons_eq]
  rfl
end H5B46T4Defs
end E34C.High1x5
