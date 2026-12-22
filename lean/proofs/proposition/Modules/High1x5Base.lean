import HighEncoding
namespace E34C.High1x5
abbrev A := ZMod 1 × Binary 5
def vs : List A := productValues 1 5
def vecs := binaryVectors 5
theorem all_mem : ∀ x : A, x ∈ vs := by decide
theorem nodup : vs.Nodup := by decide
theorem vecs_all : ∀ x : Binary 5, x ∈ vecs := by decide
theorem code_inj : Function.Injective (productCode : A → ℕ) := by
  intro x y; revert x y; decide
theorem vec_inj : Function.Injective (vectorCode 5) := by
  intro x y; revert x y; decide
theorem rem_code : ∀ a : A, productCode a % 2^5 = vectorCode 5 a.2 := by decide
theorem diff_code : ∀ a b : A, highDiff 1 5 (productCode a) (productCode b) = productCode (a-b) := by decide
theorem vs_code : vs.map productCode = List.range 32 := by decide
theorem zero_code : productCode (0 : A) = 0 := by decide
def verify (l : List ℕ) : Bool := encodedHighVerify 1 5 l
theorem verify_eq (l : List ℕ) : verify l =
  prunedSearch vs productCode 19 (tupleChoices vs (l.map (codeVector 5)))
    (encodePartial productCode (centerPartial A)) rootedOrder :=
  encodedHighVerify_eq 1 5 vec_inj code_inj rem_code diff_code vs_code zero_code l
def codes0 : List (List ℕ) := [[0, 0, 0, 0, 0], [0, 0, 0, 0, 1], [0, 0, 0, 1, 0], [0, 0, 0, 1, 1], [0, 0, 0, 1, 2], [0, 0, 1, 0, 0], [0, 0, 1, 0, 1], [0, 0, 1, 0, 2]]
def codes1 : List (List ℕ) := [[0, 0, 1, 1, 0], [0, 0, 1, 1, 1], [0, 0, 1, 1, 2], [0, 0, 1, 2, 0], [0, 0, 1, 2, 1], [0, 0, 1, 2, 2], [0, 0, 1, 2, 3], [0, 0, 1, 2, 4]]
def codes2 : List (List ℕ) := [[0, 1, 0, 0, 0], [0, 1, 0, 0, 1], [0, 1, 0, 0, 2], [0, 1, 0, 1, 0], [0, 1, 0, 1, 1], [0, 1, 0, 1, 2], [0, 1, 0, 2, 0], [0, 1, 0, 2, 1]]
def codes3 : List (List ℕ) := [[0, 1, 0, 2, 2], [0, 1, 0, 2, 3], [0, 1, 0, 2, 4], [0, 1, 1, 0, 0], [0, 1, 1, 0, 1], [0, 1, 1, 0, 2], [0, 1, 1, 1, 0], [0, 1, 1, 1, 1]]
def codes4 : List (List ℕ) := [[0, 1, 1, 1, 2], [0, 1, 1, 2, 0], [0, 1, 1, 2, 1], [0, 1, 1, 2, 2], [0, 1, 1, 2, 3], [0, 1, 1, 2, 4], [0, 1, 2, 0, 0], [0, 1, 2, 0, 1]]
def codes5 : List (List ℕ) := [[0, 1, 2, 0, 2], [0, 1, 2, 0, 3], [0, 1, 2, 0, 4], [0, 1, 2, 1, 0], [0, 1, 2, 1, 1], [0, 1, 2, 1, 2], [0, 1, 2, 1, 3], [0, 1, 2, 1, 4]]
def codes6 : List (List ℕ) := [[0, 1, 2, 2, 0], [0, 1, 2, 2, 1], [0, 1, 2, 2, 2], [0, 1, 2, 2, 3], [0, 1, 2, 2, 4], [0, 1, 2, 3, 0], [0, 1, 2, 3, 1], [0, 1, 2, 3, 2]]
def codes7 : List (List ℕ) := [[0, 1, 2, 3, 3], [0, 1, 2, 3, 4], [0, 1, 2, 4, 0], [0, 1, 2, 4, 1], [0, 1, 2, 4, 2], [0, 1, 2, 4, 3], [0, 1, 2, 4, 4], [0, 1, 2, 4, 5]]
def codes8 : List (List ℕ) := [[0, 1, 2, 4, 6], [0, 1, 2, 4, 7], [0, 1, 2, 4, 8], [1, 0, 0, 0, 0], [1, 0, 0, 0, 1], [1, 0, 0, 0, 2], [1, 0, 0, 1, 0], [1, 0, 0, 1, 1]]
def codes9 : List (List ℕ) := [[1, 0, 0, 1, 2], [1, 0, 0, 2, 0], [1, 0, 0, 2, 1], [1, 0, 0, 2, 2], [1, 0, 0, 2, 3], [1, 0, 0, 2, 4], [1, 0, 1, 0, 0], [1, 0, 1, 0, 1]]
def codes10 : List (List ℕ) := [[1, 0, 1, 0, 2], [1, 0, 1, 1, 0], [1, 0, 1, 1, 1], [1, 0, 1, 1, 2], [1, 0, 1, 2, 0], [1, 0, 1, 2, 1], [1, 0, 1, 2, 2], [1, 0, 1, 2, 3]]
def codes11 : List (List ℕ) := [[1, 0, 1, 2, 4], [1, 0, 2, 0, 0], [1, 0, 2, 0, 1], [1, 0, 2, 0, 2], [1, 0, 2, 0, 3], [1, 0, 2, 0, 4], [1, 0, 2, 1, 0], [1, 0, 2, 1, 1]]
def codes12 : List (List ℕ) := [[1, 0, 2, 1, 2], [1, 0, 2, 1, 3], [1, 0, 2, 1, 4], [1, 0, 2, 2, 0], [1, 0, 2, 2, 1], [1, 0, 2, 2, 2], [1, 0, 2, 2, 3], [1, 0, 2, 2, 4]]
def codes13 : List (List ℕ) := [[1, 0, 2, 3, 0], [1, 0, 2, 3, 1], [1, 0, 2, 3, 2], [1, 0, 2, 3, 3], [1, 0, 2, 3, 4], [1, 0, 2, 4, 0], [1, 0, 2, 4, 1], [1, 0, 2, 4, 2]]
def codes14 : List (List ℕ) := [[1, 0, 2, 4, 3], [1, 0, 2, 4, 4], [1, 0, 2, 4, 5], [1, 0, 2, 4, 6], [1, 0, 2, 4, 7], [1, 0, 2, 4, 8], [1, 1, 0, 0, 0], [1, 1, 0, 0, 1]]
def codes15 : List (List ℕ) := [[1, 1, 0, 0, 2], [1, 1, 0, 1, 0], [1, 1, 0, 1, 1], [1, 1, 0, 1, 2], [1, 1, 0, 2, 0], [1, 1, 0, 2, 1], [1, 1, 0, 2, 2], [1, 1, 0, 2, 3]]
def codes16 : List (List ℕ) := [[1, 1, 0, 2, 4], [1, 1, 1, 0, 0], [1, 1, 1, 0, 1], [1, 1, 1, 0, 2], [1, 1, 1, 1, 0], [1, 1, 1, 1, 1], [1, 1, 1, 1, 2], [1, 1, 1, 2, 0]]
def codes17 : List (List ℕ) := [[1, 1, 1, 2, 1], [1, 1, 1, 2, 2], [1, 1, 1, 2, 3], [1, 1, 1, 2, 4], [1, 1, 2, 0, 0], [1, 1, 2, 0, 1], [1, 1, 2, 0, 2], [1, 1, 2, 0, 3]]
def codes18 : List (List ℕ) := [[1, 1, 2, 0, 4], [1, 1, 2, 1, 0], [1, 1, 2, 1, 1], [1, 1, 2, 1, 2], [1, 1, 2, 1, 3], [1, 1, 2, 1, 4], [1, 1, 2, 2, 0], [1, 1, 2, 2, 1]]
def codes19 : List (List ℕ) := [[1, 1, 2, 2, 2], [1, 1, 2, 2, 3], [1, 1, 2, 2, 4], [1, 1, 2, 3, 0], [1, 1, 2, 3, 1], [1, 1, 2, 3, 2], [1, 1, 2, 3, 3], [1, 1, 2, 3, 4]]
def codes20 : List (List ℕ) := [[1, 1, 2, 4, 0], [1, 1, 2, 4, 1], [1, 1, 2, 4, 2], [1, 1, 2, 4, 3], [1, 1, 2, 4, 4], [1, 1, 2, 4, 5], [1, 1, 2, 4, 6], [1, 1, 2, 4, 7]]
def codes21 : List (List ℕ) := [[1, 1, 2, 4, 8], [1, 2, 0, 0, 0], [1, 2, 0, 0, 1], [1, 2, 0, 0, 2], [1, 2, 0, 0, 3], [1, 2, 0, 0, 4], [1, 2, 0, 1, 0], [1, 2, 0, 1, 1]]
def codes22 : List (List ℕ) := [[1, 2, 0, 1, 2], [1, 2, 0, 1, 3], [1, 2, 0, 1, 4], [1, 2, 0, 2, 0], [1, 2, 0, 2, 1], [1, 2, 0, 2, 2], [1, 2, 0, 2, 3], [1, 2, 0, 2, 4]]
def codes23 : List (List ℕ) := [[1, 2, 0, 3, 0], [1, 2, 0, 3, 1], [1, 2, 0, 3, 2], [1, 2, 0, 3, 3], [1, 2, 0, 3, 4], [1, 2, 0, 4, 0], [1, 2, 0, 4, 1], [1, 2, 0, 4, 2]]
def codes24 : List (List ℕ) := [[1, 2, 0, 4, 3], [1, 2, 0, 4, 4], [1, 2, 0, 4, 5], [1, 2, 0, 4, 6], [1, 2, 0, 4, 7], [1, 2, 0, 4, 8], [1, 2, 1, 0, 0], [1, 2, 1, 0, 1]]
def codes25 : List (List ℕ) := [[1, 2, 1, 0, 2], [1, 2, 1, 0, 3], [1, 2, 1, 0, 4], [1, 2, 1, 1, 0], [1, 2, 1, 1, 1], [1, 2, 1, 1, 2], [1, 2, 1, 1, 3], [1, 2, 1, 1, 4]]
def codes26 : List (List ℕ) := [[1, 2, 1, 2, 0], [1, 2, 1, 2, 1], [1, 2, 1, 2, 2], [1, 2, 1, 2, 3], [1, 2, 1, 2, 4], [1, 2, 1, 3, 0], [1, 2, 1, 3, 1], [1, 2, 1, 3, 2]]
def codes27 : List (List ℕ) := [[1, 2, 1, 3, 3], [1, 2, 1, 3, 4], [1, 2, 1, 4, 0], [1, 2, 1, 4, 1], [1, 2, 1, 4, 2], [1, 2, 1, 4, 3], [1, 2, 1, 4, 4], [1, 2, 1, 4, 5]]
def codes28 : List (List ℕ) := [[1, 2, 1, 4, 6], [1, 2, 1, 4, 7], [1, 2, 1, 4, 8], [1, 2, 2, 0, 0], [1, 2, 2, 0, 1], [1, 2, 2, 0, 2], [1, 2, 2, 0, 3], [1, 2, 2, 0, 4]]
def codes29 : List (List ℕ) := [[1, 2, 2, 1, 0], [1, 2, 2, 1, 1], [1, 2, 2, 1, 2], [1, 2, 2, 1, 3], [1, 2, 2, 1, 4], [1, 2, 2, 2, 0], [1, 2, 2, 2, 1], [1, 2, 2, 2, 2]]
def codes30 : List (List ℕ) := [[1, 2, 2, 2, 3], [1, 2, 2, 2, 4], [1, 2, 2, 3, 0], [1, 2, 2, 3, 1], [1, 2, 2, 3, 2], [1, 2, 2, 3, 3], [1, 2, 2, 3, 4], [1, 2, 2, 4, 0]]
def codes31 : List (List ℕ) := [[1, 2, 2, 4, 1], [1, 2, 2, 4, 2], [1, 2, 2, 4, 3], [1, 2, 2, 4, 4], [1, 2, 2, 4, 5], [1, 2, 2, 4, 6], [1, 2, 2, 4, 7], [1, 2, 2, 4, 8]]
def codes32 : List (List ℕ) := [[1, 2, 3, 0, 0], [1, 2, 3, 0, 1], [1, 2, 3, 0, 2], [1, 2, 3, 0, 3], [1, 2, 3, 0, 4], [1, 2, 3, 1, 0], [1, 2, 3, 1, 1], [1, 2, 3, 1, 2]]
def codes33 : List (List ℕ) := [[1, 2, 3, 1, 3], [1, 2, 3, 1, 4], [1, 2, 3, 2, 0], [1, 2, 3, 2, 1], [1, 2, 3, 2, 2], [1, 2, 3, 2, 3], [1, 2, 3, 2, 4], [1, 2, 3, 3, 0]]
def codes34 : List (List ℕ) := [[1, 2, 3, 3, 1], [1, 2, 3, 3, 2], [1, 2, 3, 3, 3], [1, 2, 3, 3, 4], [1, 2, 3, 4, 0], [1, 2, 3, 4, 1], [1, 2, 3, 4, 2], [1, 2, 3, 4, 3]]
def codes35 : List (List ℕ) := [[1, 2, 3, 4, 4], [1, 2, 3, 4, 5], [1, 2, 3, 4, 6], [1, 2, 3, 4, 7], [1, 2, 3, 4, 8], [1, 2, 4, 0, 0], [1, 2, 4, 0, 1], [1, 2, 4, 0, 2]]
def codes36 : List (List ℕ) := [[1, 2, 4, 0, 3], [1, 2, 4, 0, 4], [1, 2, 4, 0, 5], [1, 2, 4, 0, 6], [1, 2, 4, 0, 7], [1, 2, 4, 0, 8], [1, 2, 4, 1, 0], [1, 2, 4, 1, 1]]
def codes37 : List (List ℕ) := [[1, 2, 4, 1, 2], [1, 2, 4, 1, 3], [1, 2, 4, 1, 4], [1, 2, 4, 1, 5], [1, 2, 4, 1, 6], [1, 2, 4, 1, 7], [1, 2, 4, 1, 8], [1, 2, 4, 2, 0]]
def codes38 : List (List ℕ) := [[1, 2, 4, 2, 1], [1, 2, 4, 2, 2], [1, 2, 4, 2, 3], [1, 2, 4, 2, 4], [1, 2, 4, 2, 5], [1, 2, 4, 2, 6], [1, 2, 4, 2, 7], [1, 2, 4, 2, 8]]
def codes39 : List (List ℕ) := [[1, 2, 4, 3, 0], [1, 2, 4, 3, 1], [1, 2, 4, 3, 2], [1, 2, 4, 3, 3], [1, 2, 4, 3, 4], [1, 2, 4, 3, 5], [1, 2, 4, 3, 6], [1, 2, 4, 3, 7]]
def codes40 : List (List ℕ) := [[1, 2, 4, 3, 8], [1, 2, 4, 4, 0], [1, 2, 4, 4, 1], [1, 2, 4, 4, 2], [1, 2, 4, 4, 3], [1, 2, 4, 4, 4], [1, 2, 4, 4, 5], [1, 2, 4, 4, 6]]
def codes41 : List (List ℕ) := [[1, 2, 4, 4, 7], [1, 2, 4, 4, 8], [1, 2, 4, 5, 0], [1, 2, 4, 5, 1], [1, 2, 4, 5, 2], [1, 2, 4, 5, 3], [1, 2, 4, 5, 4], [1, 2, 4, 5, 5]]
def codes42 : List (List ℕ) := [[1, 2, 4, 5, 6], [1, 2, 4, 5, 7], [1, 2, 4, 5, 8], [1, 2, 4, 6, 0], [1, 2, 4, 6, 1], [1, 2, 4, 6, 2], [1, 2, 4, 6, 3], [1, 2, 4, 6, 4]]
def codes43 : List (List ℕ) := [[1, 2, 4, 6, 5], [1, 2, 4, 6, 6], [1, 2, 4, 6, 7], [1, 2, 4, 6, 8], [1, 2, 4, 7, 0], [1, 2, 4, 7, 1], [1, 2, 4, 7, 2], [1, 2, 4, 7, 3]]
def codes44 : List (List ℕ) := [[1, 2, 4, 7, 4], [1, 2, 4, 7, 5], [1, 2, 4, 7, 6], [1, 2, 4, 7, 7], [1, 2, 4, 7, 8], [1, 2, 4, 8, 0], [1, 2, 4, 8, 1], [1, 2, 4, 8, 2]]
def codes45 : List (List ℕ) := [[1, 2, 4, 8, 3], [1, 2, 4, 8, 4], [1, 2, 4, 8, 5], [1, 2, 4, 8, 6], [1, 2, 4, 8, 7], [1, 2, 4, 8, 8], [1, 2, 4, 8, 9], [1, 2, 4, 8, 10]]
def codes46 : List (List ℕ) := [[1, 2, 4, 8, 11], [1, 2, 4, 8, 12], [1, 2, 4, 8, 13], [1, 2, 4, 8, 14], [1, 2, 4, 8, 15], [1, 2, 4, 8, 16]]
def codes : List (List ℕ) := codes0 ++ codes1 ++ codes2 ++ codes3 ++ codes4 ++ codes5 ++ codes6 ++ codes7 ++ codes8 ++ codes9 ++ codes10 ++ codes11 ++ codes12 ++ codes13 ++ codes14 ++ codes15 ++ codes16 ++ codes17 ++ codes18 ++ codes19 ++ codes20 ++ codes21 ++ codes22 ++ codes23 ++ codes24 ++ codes25 ++ codes26 ++ codes27 ++ codes28 ++ codes29 ++ codes30 ++ codes31 ++ codes32 ++ codes33 ++ codes34 ++ codes35 ++ codes36 ++ codes37 ++ codes38 ++ codes39 ++ codes40 ++ codes41 ++ codes42 ++ codes43 ++ codes44 ++ codes45 ++ codes46
def flagTuples := canonicalVectors vecs 0 5
theorem coverEnd : flagTuples.drop 374 = [] := by decide
def tailCodes46 : List (List ℕ) := codes46 ++ []
theorem coverTake46 : (flagTuples.drop 368).take 6 = codes46.map (List.map (codeVector 5)) := by decide
theorem coverTail46 : flagTuples.drop 368 = tailCodes46.map (List.map (codeVector 5)) := by
  have hd : (flagTuples.drop 368).drop 6 = [].map (List.map (codeVector 5)) := by
    rw [List.drop_drop]
    exact coverEnd
  rw [← List.take_append_drop 6 (flagTuples.drop 368), coverTake46, hd, tailCodes46, List.map_append]
def tailCodes45 : List (List ℕ) := codes45 ++ tailCodes46
theorem coverTake45 : (flagTuples.drop 360).take 8 = codes45.map (List.map (codeVector 5)) := by decide
theorem coverTail45 : flagTuples.drop 360 = tailCodes45.map (List.map (codeVector 5)) := by
  have hd : (flagTuples.drop 360).drop 8 = tailCodes46.map (List.map (codeVector 5)) := by
    simpa only [List.drop_drop] using coverTail46
  rw [← List.take_append_drop 8 (flagTuples.drop 360), coverTake45, hd, tailCodes45, List.map_append]
def tailCodes44 : List (List ℕ) := codes44 ++ tailCodes45
theorem coverTake44 : (flagTuples.drop 352).take 8 = codes44.map (List.map (codeVector 5)) := by decide
theorem coverTail44 : flagTuples.drop 352 = tailCodes44.map (List.map (codeVector 5)) := by
  have hd : (flagTuples.drop 352).drop 8 = tailCodes45.map (List.map (codeVector 5)) := by
    simpa only [List.drop_drop] using coverTail45
  rw [← List.take_append_drop 8 (flagTuples.drop 352), coverTake44, hd, tailCodes44, List.map_append]
def tailCodes43 : List (List ℕ) := codes43 ++ tailCodes44
theorem coverTake43 : (flagTuples.drop 344).take 8 = codes43.map (List.map (codeVector 5)) := by decide
theorem coverTail43 : flagTuples.drop 344 = tailCodes43.map (List.map (codeVector 5)) := by
  have hd : (flagTuples.drop 344).drop 8 = tailCodes44.map (List.map (codeVector 5)) := by
    simpa only [List.drop_drop] using coverTail44
  rw [← List.take_append_drop 8 (flagTuples.drop 344), coverTake43, hd, tailCodes43, List.map_append]
def tailCodes42 : List (List ℕ) := codes42 ++ tailCodes43
theorem coverTake42 : (flagTuples.drop 336).take 8 = codes42.map (List.map (codeVector 5)) := by decide
theorem coverTail42 : flagTuples.drop 336 = tailCodes42.map (List.map (codeVector 5)) := by
  have hd : (flagTuples.drop 336).drop 8 = tailCodes43.map (List.map (codeVector 5)) := by
    simpa only [List.drop_drop] using coverTail43
  rw [← List.take_append_drop 8 (flagTuples.drop 336), coverTake42, hd, tailCodes42, List.map_append]
def tailCodes41 : List (List ℕ) := codes41 ++ tailCodes42
theorem coverTake41 : (flagTuples.drop 328).take 8 = codes41.map (List.map (codeVector 5)) := by decide
theorem coverTail41 : flagTuples.drop 328 = tailCodes41.map (List.map (codeVector 5)) := by
  have hd : (flagTuples.drop 328).drop 8 = tailCodes42.map (List.map (codeVector 5)) := by
    simpa only [List.drop_drop] using coverTail42
  rw [← List.take_append_drop 8 (flagTuples.drop 328), coverTake41, hd, tailCodes41, List.map_append]
def tailCodes40 : List (List ℕ) := codes40 ++ tailCodes41
theorem coverTake40 : (flagTuples.drop 320).take 8 = codes40.map (List.map (codeVector 5)) := by decide
theorem coverTail40 : flagTuples.drop 320 = tailCodes40.map (List.map (codeVector 5)) := by
  have hd : (flagTuples.drop 320).drop 8 = tailCodes41.map (List.map (codeVector 5)) := by
    simpa only [List.drop_drop] using coverTail41
  rw [← List.take_append_drop 8 (flagTuples.drop 320), coverTake40, hd, tailCodes40, List.map_append]
def tailCodes39 : List (List ℕ) := codes39 ++ tailCodes40
theorem coverTake39 : (flagTuples.drop 312).take 8 = codes39.map (List.map (codeVector 5)) := by decide
theorem coverTail39 : flagTuples.drop 312 = tailCodes39.map (List.map (codeVector 5)) := by
  have hd : (flagTuples.drop 312).drop 8 = tailCodes40.map (List.map (codeVector 5)) := by
    simpa only [List.drop_drop] using coverTail40
  rw [← List.take_append_drop 8 (flagTuples.drop 312), coverTake39, hd, tailCodes39, List.map_append]
def tailCodes38 : List (List ℕ) := codes38 ++ tailCodes39
theorem coverTake38 : (flagTuples.drop 304).take 8 = codes38.map (List.map (codeVector 5)) := by decide
theorem coverTail38 : flagTuples.drop 304 = tailCodes38.map (List.map (codeVector 5)) := by
  have hd : (flagTuples.drop 304).drop 8 = tailCodes39.map (List.map (codeVector 5)) := by
    simpa only [List.drop_drop] using coverTail39
  rw [← List.take_append_drop 8 (flagTuples.drop 304), coverTake38, hd, tailCodes38, List.map_append]
def tailCodes37 : List (List ℕ) := codes37 ++ tailCodes38
theorem coverTake37 : (flagTuples.drop 296).take 8 = codes37.map (List.map (codeVector 5)) := by decide
theorem coverTail37 : flagTuples.drop 296 = tailCodes37.map (List.map (codeVector 5)) := by
  have hd : (flagTuples.drop 296).drop 8 = tailCodes38.map (List.map (codeVector 5)) := by
    simpa only [List.drop_drop] using coverTail38
  rw [← List.take_append_drop 8 (flagTuples.drop 296), coverTake37, hd, tailCodes37, List.map_append]
def tailCodes36 : List (List ℕ) := codes36 ++ tailCodes37
theorem coverTake36 : (flagTuples.drop 288).take 8 = codes36.map (List.map (codeVector 5)) := by decide
theorem coverTail36 : flagTuples.drop 288 = tailCodes36.map (List.map (codeVector 5)) := by
  have hd : (flagTuples.drop 288).drop 8 = tailCodes37.map (List.map (codeVector 5)) := by
    simpa only [List.drop_drop] using coverTail37
  rw [← List.take_append_drop 8 (flagTuples.drop 288), coverTake36, hd, tailCodes36, List.map_append]
def tailCodes35 : List (List ℕ) := codes35 ++ tailCodes36
theorem coverTake35 : (flagTuples.drop 280).take 8 = codes35.map (List.map (codeVector 5)) := by decide
theorem coverTail35 : flagTuples.drop 280 = tailCodes35.map (List.map (codeVector 5)) := by
  have hd : (flagTuples.drop 280).drop 8 = tailCodes36.map (List.map (codeVector 5)) := by
    simpa only [List.drop_drop] using coverTail36
  rw [← List.take_append_drop 8 (flagTuples.drop 280), coverTake35, hd, tailCodes35, List.map_append]
def tailCodes34 : List (List ℕ) := codes34 ++ tailCodes35
theorem coverTake34 : (flagTuples.drop 272).take 8 = codes34.map (List.map (codeVector 5)) := by decide
theorem coverTail34 : flagTuples.drop 272 = tailCodes34.map (List.map (codeVector 5)) := by
  have hd : (flagTuples.drop 272).drop 8 = tailCodes35.map (List.map (codeVector 5)) := by
    simpa only [List.drop_drop] using coverTail35
  rw [← List.take_append_drop 8 (flagTuples.drop 272), coverTake34, hd, tailCodes34, List.map_append]
def tailCodes33 : List (List ℕ) := codes33 ++ tailCodes34
theorem coverTake33 : (flagTuples.drop 264).take 8 = codes33.map (List.map (codeVector 5)) := by decide
theorem coverTail33 : flagTuples.drop 264 = tailCodes33.map (List.map (codeVector 5)) := by
  have hd : (flagTuples.drop 264).drop 8 = tailCodes34.map (List.map (codeVector 5)) := by
    simpa only [List.drop_drop] using coverTail34
  rw [← List.take_append_drop 8 (flagTuples.drop 264), coverTake33, hd, tailCodes33, List.map_append]
def tailCodes32 : List (List ℕ) := codes32 ++ tailCodes33
theorem coverTake32 : (flagTuples.drop 256).take 8 = codes32.map (List.map (codeVector 5)) := by decide
theorem coverTail32 : flagTuples.drop 256 = tailCodes32.map (List.map (codeVector 5)) := by
  have hd : (flagTuples.drop 256).drop 8 = tailCodes33.map (List.map (codeVector 5)) := by
    simpa only [List.drop_drop] using coverTail33
  rw [← List.take_append_drop 8 (flagTuples.drop 256), coverTake32, hd, tailCodes32, List.map_append]
def tailCodes31 : List (List ℕ) := codes31 ++ tailCodes32
theorem coverTake31 : (flagTuples.drop 248).take 8 = codes31.map (List.map (codeVector 5)) := by decide
theorem coverTail31 : flagTuples.drop 248 = tailCodes31.map (List.map (codeVector 5)) := by
  have hd : (flagTuples.drop 248).drop 8 = tailCodes32.map (List.map (codeVector 5)) := by
    simpa only [List.drop_drop] using coverTail32
  rw [← List.take_append_drop 8 (flagTuples.drop 248), coverTake31, hd, tailCodes31, List.map_append]
def tailCodes30 : List (List ℕ) := codes30 ++ tailCodes31
theorem coverTake30 : (flagTuples.drop 240).take 8 = codes30.map (List.map (codeVector 5)) := by decide
theorem coverTail30 : flagTuples.drop 240 = tailCodes30.map (List.map (codeVector 5)) := by
  have hd : (flagTuples.drop 240).drop 8 = tailCodes31.map (List.map (codeVector 5)) := by
    simpa only [List.drop_drop] using coverTail31
  rw [← List.take_append_drop 8 (flagTuples.drop 240), coverTake30, hd, tailCodes30, List.map_append]
def tailCodes29 : List (List ℕ) := codes29 ++ tailCodes30
theorem coverTake29 : (flagTuples.drop 232).take 8 = codes29.map (List.map (codeVector 5)) := by decide
theorem coverTail29 : flagTuples.drop 232 = tailCodes29.map (List.map (codeVector 5)) := by
  have hd : (flagTuples.drop 232).drop 8 = tailCodes30.map (List.map (codeVector 5)) := by
    simpa only [List.drop_drop] using coverTail30
  rw [← List.take_append_drop 8 (flagTuples.drop 232), coverTake29, hd, tailCodes29, List.map_append]
def tailCodes28 : List (List ℕ) := codes28 ++ tailCodes29
theorem coverTake28 : (flagTuples.drop 224).take 8 = codes28.map (List.map (codeVector 5)) := by decide
theorem coverTail28 : flagTuples.drop 224 = tailCodes28.map (List.map (codeVector 5)) := by
  have hd : (flagTuples.drop 224).drop 8 = tailCodes29.map (List.map (codeVector 5)) := by
    simpa only [List.drop_drop] using coverTail29
  rw [← List.take_append_drop 8 (flagTuples.drop 224), coverTake28, hd, tailCodes28, List.map_append]
def tailCodes27 : List (List ℕ) := codes27 ++ tailCodes28
theorem coverTake27 : (flagTuples.drop 216).take 8 = codes27.map (List.map (codeVector 5)) := by decide
theorem coverTail27 : flagTuples.drop 216 = tailCodes27.map (List.map (codeVector 5)) := by
  have hd : (flagTuples.drop 216).drop 8 = tailCodes28.map (List.map (codeVector 5)) := by
    simpa only [List.drop_drop] using coverTail28
  rw [← List.take_append_drop 8 (flagTuples.drop 216), coverTake27, hd, tailCodes27, List.map_append]
def tailCodes26 : List (List ℕ) := codes26 ++ tailCodes27
theorem coverTake26 : (flagTuples.drop 208).take 8 = codes26.map (List.map (codeVector 5)) := by decide
theorem coverTail26 : flagTuples.drop 208 = tailCodes26.map (List.map (codeVector 5)) := by
  have hd : (flagTuples.drop 208).drop 8 = tailCodes27.map (List.map (codeVector 5)) := by
    simpa only [List.drop_drop] using coverTail27
  rw [← List.take_append_drop 8 (flagTuples.drop 208), coverTake26, hd, tailCodes26, List.map_append]
def tailCodes25 : List (List ℕ) := codes25 ++ tailCodes26
theorem coverTake25 : (flagTuples.drop 200).take 8 = codes25.map (List.map (codeVector 5)) := by decide
theorem coverTail25 : flagTuples.drop 200 = tailCodes25.map (List.map (codeVector 5)) := by
  have hd : (flagTuples.drop 200).drop 8 = tailCodes26.map (List.map (codeVector 5)) := by
    simpa only [List.drop_drop] using coverTail26
  rw [← List.take_append_drop 8 (flagTuples.drop 200), coverTake25, hd, tailCodes25, List.map_append]
def tailCodes24 : List (List ℕ) := codes24 ++ tailCodes25
theorem coverTake24 : (flagTuples.drop 192).take 8 = codes24.map (List.map (codeVector 5)) := by decide
theorem coverTail24 : flagTuples.drop 192 = tailCodes24.map (List.map (codeVector 5)) := by
  have hd : (flagTuples.drop 192).drop 8 = tailCodes25.map (List.map (codeVector 5)) := by
    simpa only [List.drop_drop] using coverTail25
  rw [← List.take_append_drop 8 (flagTuples.drop 192), coverTake24, hd, tailCodes24, List.map_append]
def tailCodes23 : List (List ℕ) := codes23 ++ tailCodes24
theorem coverTake23 : (flagTuples.drop 184).take 8 = codes23.map (List.map (codeVector 5)) := by decide
theorem coverTail23 : flagTuples.drop 184 = tailCodes23.map (List.map (codeVector 5)) := by
  have hd : (flagTuples.drop 184).drop 8 = tailCodes24.map (List.map (codeVector 5)) := by
    simpa only [List.drop_drop] using coverTail24
  rw [← List.take_append_drop 8 (flagTuples.drop 184), coverTake23, hd, tailCodes23, List.map_append]
def tailCodes22 : List (List ℕ) := codes22 ++ tailCodes23
theorem coverTake22 : (flagTuples.drop 176).take 8 = codes22.map (List.map (codeVector 5)) := by decide
theorem coverTail22 : flagTuples.drop 176 = tailCodes22.map (List.map (codeVector 5)) := by
  have hd : (flagTuples.drop 176).drop 8 = tailCodes23.map (List.map (codeVector 5)) := by
    simpa only [List.drop_drop] using coverTail23
  rw [← List.take_append_drop 8 (flagTuples.drop 176), coverTake22, hd, tailCodes22, List.map_append]
def tailCodes21 : List (List ℕ) := codes21 ++ tailCodes22
theorem coverTake21 : (flagTuples.drop 168).take 8 = codes21.map (List.map (codeVector 5)) := by decide
theorem coverTail21 : flagTuples.drop 168 = tailCodes21.map (List.map (codeVector 5)) := by
  have hd : (flagTuples.drop 168).drop 8 = tailCodes22.map (List.map (codeVector 5)) := by
    simpa only [List.drop_drop] using coverTail22
  rw [← List.take_append_drop 8 (flagTuples.drop 168), coverTake21, hd, tailCodes21, List.map_append]
def tailCodes20 : List (List ℕ) := codes20 ++ tailCodes21
theorem coverTake20 : (flagTuples.drop 160).take 8 = codes20.map (List.map (codeVector 5)) := by decide
theorem coverTail20 : flagTuples.drop 160 = tailCodes20.map (List.map (codeVector 5)) := by
  have hd : (flagTuples.drop 160).drop 8 = tailCodes21.map (List.map (codeVector 5)) := by
    simpa only [List.drop_drop] using coverTail21
  rw [← List.take_append_drop 8 (flagTuples.drop 160), coverTake20, hd, tailCodes20, List.map_append]
def tailCodes19 : List (List ℕ) := codes19 ++ tailCodes20
theorem coverTake19 : (flagTuples.drop 152).take 8 = codes19.map (List.map (codeVector 5)) := by decide
theorem coverTail19 : flagTuples.drop 152 = tailCodes19.map (List.map (codeVector 5)) := by
  have hd : (flagTuples.drop 152).drop 8 = tailCodes20.map (List.map (codeVector 5)) := by
    simpa only [List.drop_drop] using coverTail20
  rw [← List.take_append_drop 8 (flagTuples.drop 152), coverTake19, hd, tailCodes19, List.map_append]
def tailCodes18 : List (List ℕ) := codes18 ++ tailCodes19
theorem coverTake18 : (flagTuples.drop 144).take 8 = codes18.map (List.map (codeVector 5)) := by decide
theorem coverTail18 : flagTuples.drop 144 = tailCodes18.map (List.map (codeVector 5)) := by
  have hd : (flagTuples.drop 144).drop 8 = tailCodes19.map (List.map (codeVector 5)) := by
    simpa only [List.drop_drop] using coverTail19
  rw [← List.take_append_drop 8 (flagTuples.drop 144), coverTake18, hd, tailCodes18, List.map_append]
def tailCodes17 : List (List ℕ) := codes17 ++ tailCodes18
theorem coverTake17 : (flagTuples.drop 136).take 8 = codes17.map (List.map (codeVector 5)) := by decide
theorem coverTail17 : flagTuples.drop 136 = tailCodes17.map (List.map (codeVector 5)) := by
  have hd : (flagTuples.drop 136).drop 8 = tailCodes18.map (List.map (codeVector 5)) := by
    simpa only [List.drop_drop] using coverTail18
  rw [← List.take_append_drop 8 (flagTuples.drop 136), coverTake17, hd, tailCodes17, List.map_append]
def tailCodes16 : List (List ℕ) := codes16 ++ tailCodes17
theorem coverTake16 : (flagTuples.drop 128).take 8 = codes16.map (List.map (codeVector 5)) := by decide
theorem coverTail16 : flagTuples.drop 128 = tailCodes16.map (List.map (codeVector 5)) := by
  have hd : (flagTuples.drop 128).drop 8 = tailCodes17.map (List.map (codeVector 5)) := by
    simpa only [List.drop_drop] using coverTail17
  rw [← List.take_append_drop 8 (flagTuples.drop 128), coverTake16, hd, tailCodes16, List.map_append]
def tailCodes15 : List (List ℕ) := codes15 ++ tailCodes16
theorem coverTake15 : (flagTuples.drop 120).take 8 = codes15.map (List.map (codeVector 5)) := by decide
theorem coverTail15 : flagTuples.drop 120 = tailCodes15.map (List.map (codeVector 5)) := by
  have hd : (flagTuples.drop 120).drop 8 = tailCodes16.map (List.map (codeVector 5)) := by
    simpa only [List.drop_drop] using coverTail16
  rw [← List.take_append_drop 8 (flagTuples.drop 120), coverTake15, hd, tailCodes15, List.map_append]
def tailCodes14 : List (List ℕ) := codes14 ++ tailCodes15
theorem coverTake14 : (flagTuples.drop 112).take 8 = codes14.map (List.map (codeVector 5)) := by decide
theorem coverTail14 : flagTuples.drop 112 = tailCodes14.map (List.map (codeVector 5)) := by
  have hd : (flagTuples.drop 112).drop 8 = tailCodes15.map (List.map (codeVector 5)) := by
    simpa only [List.drop_drop] using coverTail15
  rw [← List.take_append_drop 8 (flagTuples.drop 112), coverTake14, hd, tailCodes14, List.map_append]
def tailCodes13 : List (List ℕ) := codes13 ++ tailCodes14
theorem coverTake13 : (flagTuples.drop 104).take 8 = codes13.map (List.map (codeVector 5)) := by decide
theorem coverTail13 : flagTuples.drop 104 = tailCodes13.map (List.map (codeVector 5)) := by
  have hd : (flagTuples.drop 104).drop 8 = tailCodes14.map (List.map (codeVector 5)) := by
    simpa only [List.drop_drop] using coverTail14
  rw [← List.take_append_drop 8 (flagTuples.drop 104), coverTake13, hd, tailCodes13, List.map_append]
def tailCodes12 : List (List ℕ) := codes12 ++ tailCodes13
theorem coverTake12 : (flagTuples.drop 96).take 8 = codes12.map (List.map (codeVector 5)) := by decide
theorem coverTail12 : flagTuples.drop 96 = tailCodes12.map (List.map (codeVector 5)) := by
  have hd : (flagTuples.drop 96).drop 8 = tailCodes13.map (List.map (codeVector 5)) := by
    simpa only [List.drop_drop] using coverTail13
  rw [← List.take_append_drop 8 (flagTuples.drop 96), coverTake12, hd, tailCodes12, List.map_append]
def tailCodes11 : List (List ℕ) := codes11 ++ tailCodes12
theorem coverTake11 : (flagTuples.drop 88).take 8 = codes11.map (List.map (codeVector 5)) := by decide
theorem coverTail11 : flagTuples.drop 88 = tailCodes11.map (List.map (codeVector 5)) := by
  have hd : (flagTuples.drop 88).drop 8 = tailCodes12.map (List.map (codeVector 5)) := by
    simpa only [List.drop_drop] using coverTail12
  rw [← List.take_append_drop 8 (flagTuples.drop 88), coverTake11, hd, tailCodes11, List.map_append]
def tailCodes10 : List (List ℕ) := codes10 ++ tailCodes11
theorem coverTake10 : (flagTuples.drop 80).take 8 = codes10.map (List.map (codeVector 5)) := by decide
theorem coverTail10 : flagTuples.drop 80 = tailCodes10.map (List.map (codeVector 5)) := by
  have hd : (flagTuples.drop 80).drop 8 = tailCodes11.map (List.map (codeVector 5)) := by
    simpa only [List.drop_drop] using coverTail11
  rw [← List.take_append_drop 8 (flagTuples.drop 80), coverTake10, hd, tailCodes10, List.map_append]
def tailCodes9 : List (List ℕ) := codes9 ++ tailCodes10
theorem coverTake9 : (flagTuples.drop 72).take 8 = codes9.map (List.map (codeVector 5)) := by decide
theorem coverTail9 : flagTuples.drop 72 = tailCodes9.map (List.map (codeVector 5)) := by
  have hd : (flagTuples.drop 72).drop 8 = tailCodes10.map (List.map (codeVector 5)) := by
    simpa only [List.drop_drop] using coverTail10
  rw [← List.take_append_drop 8 (flagTuples.drop 72), coverTake9, hd, tailCodes9, List.map_append]
def tailCodes8 : List (List ℕ) := codes8 ++ tailCodes9
theorem coverTake8 : (flagTuples.drop 64).take 8 = codes8.map (List.map (codeVector 5)) := by decide
theorem coverTail8 : flagTuples.drop 64 = tailCodes8.map (List.map (codeVector 5)) := by
  have hd : (flagTuples.drop 64).drop 8 = tailCodes9.map (List.map (codeVector 5)) := by
    simpa only [List.drop_drop] using coverTail9
  rw [← List.take_append_drop 8 (flagTuples.drop 64), coverTake8, hd, tailCodes8, List.map_append]
def tailCodes7 : List (List ℕ) := codes7 ++ tailCodes8
theorem coverTake7 : (flagTuples.drop 56).take 8 = codes7.map (List.map (codeVector 5)) := by decide
theorem coverTail7 : flagTuples.drop 56 = tailCodes7.map (List.map (codeVector 5)) := by
  have hd : (flagTuples.drop 56).drop 8 = tailCodes8.map (List.map (codeVector 5)) := by
    simpa only [List.drop_drop] using coverTail8
  rw [← List.take_append_drop 8 (flagTuples.drop 56), coverTake7, hd, tailCodes7, List.map_append]
def tailCodes6 : List (List ℕ) := codes6 ++ tailCodes7
theorem coverTake6 : (flagTuples.drop 48).take 8 = codes6.map (List.map (codeVector 5)) := by decide
theorem coverTail6 : flagTuples.drop 48 = tailCodes6.map (List.map (codeVector 5)) := by
  have hd : (flagTuples.drop 48).drop 8 = tailCodes7.map (List.map (codeVector 5)) := by
    simpa only [List.drop_drop] using coverTail7
  rw [← List.take_append_drop 8 (flagTuples.drop 48), coverTake6, hd, tailCodes6, List.map_append]
def tailCodes5 : List (List ℕ) := codes5 ++ tailCodes6
theorem coverTake5 : (flagTuples.drop 40).take 8 = codes5.map (List.map (codeVector 5)) := by decide
theorem coverTail5 : flagTuples.drop 40 = tailCodes5.map (List.map (codeVector 5)) := by
  have hd : (flagTuples.drop 40).drop 8 = tailCodes6.map (List.map (codeVector 5)) := by
    simpa only [List.drop_drop] using coverTail6
  rw [← List.take_append_drop 8 (flagTuples.drop 40), coverTake5, hd, tailCodes5, List.map_append]
def tailCodes4 : List (List ℕ) := codes4 ++ tailCodes5
theorem coverTake4 : (flagTuples.drop 32).take 8 = codes4.map (List.map (codeVector 5)) := by decide
theorem coverTail4 : flagTuples.drop 32 = tailCodes4.map (List.map (codeVector 5)) := by
  have hd : (flagTuples.drop 32).drop 8 = tailCodes5.map (List.map (codeVector 5)) := by
    simpa only [List.drop_drop] using coverTail5
  rw [← List.take_append_drop 8 (flagTuples.drop 32), coverTake4, hd, tailCodes4, List.map_append]
def tailCodes3 : List (List ℕ) := codes3 ++ tailCodes4
theorem coverTake3 : (flagTuples.drop 24).take 8 = codes3.map (List.map (codeVector 5)) := by decide
theorem coverTail3 : flagTuples.drop 24 = tailCodes3.map (List.map (codeVector 5)) := by
  have hd : (flagTuples.drop 24).drop 8 = tailCodes4.map (List.map (codeVector 5)) := by
    simpa only [List.drop_drop] using coverTail4
  rw [← List.take_append_drop 8 (flagTuples.drop 24), coverTake3, hd, tailCodes3, List.map_append]
def tailCodes2 : List (List ℕ) := codes2 ++ tailCodes3
theorem coverTake2 : (flagTuples.drop 16).take 8 = codes2.map (List.map (codeVector 5)) := by decide
theorem coverTail2 : flagTuples.drop 16 = tailCodes2.map (List.map (codeVector 5)) := by
  have hd : (flagTuples.drop 16).drop 8 = tailCodes3.map (List.map (codeVector 5)) := by
    simpa only [List.drop_drop] using coverTail3
  rw [← List.take_append_drop 8 (flagTuples.drop 16), coverTake2, hd, tailCodes2, List.map_append]
def tailCodes1 : List (List ℕ) := codes1 ++ tailCodes2
theorem coverTake1 : (flagTuples.drop 8).take 8 = codes1.map (List.map (codeVector 5)) := by decide
theorem coverTail1 : flagTuples.drop 8 = tailCodes1.map (List.map (codeVector 5)) := by
  have hd : (flagTuples.drop 8).drop 8 = tailCodes2.map (List.map (codeVector 5)) := by
    simpa only [List.drop_drop] using coverTail2
  rw [← List.take_append_drop 8 (flagTuples.drop 8), coverTake1, hd, tailCodes1, List.map_append]
def tailCodes0 : List (List ℕ) := codes0 ++ tailCodes1
theorem coverTake0 : (flagTuples.drop 0).take 8 = codes0.map (List.map (codeVector 5)) := by decide
theorem coverTail0 : flagTuples.drop 0 = tailCodes0.map (List.map (codeVector 5)) := by
  have hd : (flagTuples.drop 0).drop 8 = tailCodes1.map (List.map (codeVector 5)) := by
    simpa only [List.drop_drop] using coverTail1
  rw [← List.take_append_drop 8 (flagTuples.drop 0), coverTake0, hd, tailCodes0, List.map_append]
theorem codes_eq_tail : codes = tailCodes0 := by
  simp only [codes, tailCodes0, tailCodes1, tailCodes2, tailCodes3, tailCodes4, tailCodes5, tailCodes6, tailCodes7, tailCodes8, tailCodes9, tailCodes10, tailCodes11, tailCodes12, tailCodes13, tailCodes14, tailCodes15, tailCodes16, tailCodes17, tailCodes18, tailCodes19, tailCodes20, tailCodes21, tailCodes22, tailCodes23, tailCodes24, tailCodes25, tailCodes26, tailCodes27, tailCodes28, tailCodes29, tailCodes30, tailCodes31, tailCodes32, tailCodes33, tailCodes34, tailCodes35, tailCodes36, tailCodes37, tailCodes38, tailCodes39, tailCodes40, tailCodes41, tailCodes42, tailCodes43, tailCodes44, tailCodes45, tailCodes46, List.append_assoc, List.append_nil]
theorem codes_cover : canonicalVectors vecs 0 5 = codes.map (List.map (codeVector 5)) := by
  rw [codes_eq_tail]
  exact coverTail0
end E34C.High1x5
