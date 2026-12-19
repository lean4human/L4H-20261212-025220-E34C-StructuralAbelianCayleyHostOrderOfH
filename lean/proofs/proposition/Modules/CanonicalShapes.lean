import GroupShapes

namespace E34C
def standardShapes : List (List ℕ) := [[24], [12, 2], [6, 2, 2], [25], [5, 5], [26], [27], [9, 3], [3, 3, 3], [28], [14, 2], [29], [30], [31], [32], [16, 2], [8, 4], [8, 2, 2], [4, 4, 2], [4, 2, 2, 2], [2, 2, 2, 2, 2], [33], [34], [35]]
theorem lists24 : factorLists 5 24 = [[2, 2, 2, 3], [2, 2, 3, 2], [2, 2, 6], [2, 3, 2, 2], [2, 3, 4], [2, 4, 3], [2, 6, 2], [2, 12], [3, 2, 2, 2], [3, 2, 4], [3, 4, 2], [3, 8], [4, 2, 3], [4, 3, 2], [4, 6], [6, 2, 2], [6, 4], [8, 3], [12, 2], [24]] := by decide
theorem lists25 : factorLists 5 25 = [[5, 5], [25]] := by decide
theorem lists26 : factorLists 5 26 = [[2, 13], [13, 2], [26]] := by decide
theorem lists27 : factorLists 5 27 = [[3, 3, 3], [3, 9], [9, 3], [27]] := by decide
theorem lists28 : factorLists 5 28 = [[2, 2, 7], [2, 7, 2], [2, 14], [4, 7], [7, 2, 2], [7, 4], [14, 2], [28]] := by decide
theorem lists29 : factorLists 5 29 = [[29]] := by decide
theorem lists30 : factorLists 5 30 = [[2, 3, 5], [2, 5, 3], [2, 15], [3, 2, 5], [3, 5, 2], [3, 10], [5, 2, 3], [5, 3, 2], [5, 6], [6, 5], [10, 3], [15, 2], [30]] := by decide
theorem lists31 : factorLists 5 31 = [[31]] := by decide
theorem lists32 : factorLists 5 32 = [[2, 2, 2, 2, 2], [2, 2, 2, 4], [2, 2, 4, 2], [2, 2, 8], [2, 4, 2, 2], [2, 4, 4], [2, 8, 2], [2, 16], [4, 2, 2, 2], [4, 2, 4], [4, 4, 2], [4, 8], [8, 2, 2], [8, 4], [16, 2], [32]] := by decide
theorem lists33 : factorLists 5 33 = [[3, 11], [11, 3], [33]] := by decide
theorem lists34 : factorLists 5 34 = [[2, 17], [17, 2], [34]] := by decide
theorem lists35 : factorLists 5 35 = [[5, 7], [7, 5], [35]] := by decide
theorem shape0 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [2, 2, 2, 3] ≃+ FactorGroup r) := by
  refine ⟨[6, 2, 2], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [2, 2, 2, 3] ≃+ FactorGroup [2, 3, 2, 2]) := factorPerm (by decide)
  have h1 : Nonempty (FactorGroup [2, 3, 2, 2] ≃+ FactorGroup [6, 2, 2]) := ⟨factorMerge 2 3 [2, 2] (by decide)⟩
  exact factorNonemptyTrans (h0) h1
theorem shape1 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [2, 2, 3, 2] ≃+ FactorGroup r) := by
  refine ⟨[6, 2, 2], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [2, 2, 3, 2] ≃+ FactorGroup [2, 3, 2, 2]) := factorPerm (by decide)
  have h1 : Nonempty (FactorGroup [2, 3, 2, 2] ≃+ FactorGroup [6, 2, 2]) := ⟨factorMerge 2 3 [2, 2] (by decide)⟩
  exact factorNonemptyTrans (h0) h1
theorem shape2 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [2, 2, 6] ≃+ FactorGroup r) := by
  refine ⟨[6, 2, 2], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [2, 2, 6] ≃+ FactorGroup [6, 2, 2]) := factorPerm (by decide)
  exact h0
theorem shape3 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [2, 3, 2, 2] ≃+ FactorGroup r) := by
  refine ⟨[6, 2, 2], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [2, 3, 2, 2] ≃+ FactorGroup [6, 2, 2]) := ⟨factorMerge 2 3 [2, 2] (by decide)⟩
  exact h0
theorem shape4 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [2, 3, 4] ≃+ FactorGroup r) := by
  refine ⟨[12, 2], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [2, 3, 4] ≃+ FactorGroup [3, 4, 2]) := factorPerm (by decide)
  have h1 : Nonempty (FactorGroup [3, 4, 2] ≃+ FactorGroup [12, 2]) := ⟨factorMerge 3 4 [2] (by decide)⟩
  exact factorNonemptyTrans (h0) h1
theorem shape5 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [2, 4, 3] ≃+ FactorGroup r) := by
  refine ⟨[12, 2], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [2, 4, 3] ≃+ FactorGroup [3, 4, 2]) := factorPerm (by decide)
  have h1 : Nonempty (FactorGroup [3, 4, 2] ≃+ FactorGroup [12, 2]) := ⟨factorMerge 3 4 [2] (by decide)⟩
  exact factorNonemptyTrans (h0) h1
theorem shape6 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [2, 6, 2] ≃+ FactorGroup r) := by
  refine ⟨[6, 2, 2], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [2, 6, 2] ≃+ FactorGroup [6, 2, 2]) := factorPerm (by decide)
  exact h0
theorem shape7 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [2, 12] ≃+ FactorGroup r) := by
  refine ⟨[12, 2], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [2, 12] ≃+ FactorGroup [12, 2]) := factorPerm (by decide)
  exact h0
theorem shape8 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [3, 2, 2, 2] ≃+ FactorGroup r) := by
  refine ⟨[6, 2, 2], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [3, 2, 2, 2] ≃+ FactorGroup [6, 2, 2]) := ⟨factorMerge 3 2 [2, 2] (by decide)⟩
  exact h0
theorem shape9 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [3, 2, 4] ≃+ FactorGroup r) := by
  refine ⟨[12, 2], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [3, 2, 4] ≃+ FactorGroup [3, 4, 2]) := factorPerm (by decide)
  have h1 : Nonempty (FactorGroup [3, 4, 2] ≃+ FactorGroup [12, 2]) := ⟨factorMerge 3 4 [2] (by decide)⟩
  exact factorNonemptyTrans (h0) h1
theorem shape10 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [3, 4, 2] ≃+ FactorGroup r) := by
  refine ⟨[12, 2], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [3, 4, 2] ≃+ FactorGroup [12, 2]) := ⟨factorMerge 3 4 [2] (by decide)⟩
  exact h0
theorem shape11 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [3, 8] ≃+ FactorGroup r) := by
  refine ⟨[24], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [3, 8] ≃+ FactorGroup [24]) := ⟨factorMerge 3 8 [] (by decide)⟩
  exact h0
theorem shape12 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [4, 2, 3] ≃+ FactorGroup r) := by
  refine ⟨[12, 2], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [4, 2, 3] ≃+ FactorGroup [3, 4, 2]) := factorPerm (by decide)
  have h1 : Nonempty (FactorGroup [3, 4, 2] ≃+ FactorGroup [12, 2]) := ⟨factorMerge 3 4 [2] (by decide)⟩
  exact factorNonemptyTrans (h0) h1
theorem shape13 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [4, 3, 2] ≃+ FactorGroup r) := by
  refine ⟨[12, 2], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [4, 3, 2] ≃+ FactorGroup [12, 2]) := ⟨factorMerge 4 3 [2] (by decide)⟩
  exact h0
theorem shape14 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [4, 6] ≃+ FactorGroup r) := by
  refine ⟨[12, 2], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [4, 6] ≃+ FactorGroup [6, 4]) := factorPerm (by decide)
  have h1 : Nonempty (FactorGroup [6, 4] ≃+ FactorGroup [2, 3, 4]) := ⟨(factorMerge 2 3 [4] (by decide)).symm⟩
  have h2 : Nonempty (FactorGroup [2, 3, 4] ≃+ FactorGroup [3, 4, 2]) := factorPerm (by decide)
  have h3 : Nonempty (FactorGroup [3, 4, 2] ≃+ FactorGroup [12, 2]) := ⟨factorMerge 3 4 [2] (by decide)⟩
  exact factorNonemptyTrans (factorNonemptyTrans (factorNonemptyTrans (h0) h1) h2) h3
theorem shape15 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [6, 2, 2] ≃+ FactorGroup r) := by
  refine ⟨[6, 2, 2], by decide, ?_⟩
  exact ⟨AddEquiv.refl _⟩
theorem shape16 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [6, 4] ≃+ FactorGroup r) := by
  refine ⟨[12, 2], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [6, 4] ≃+ FactorGroup [2, 3, 4]) := ⟨(factorMerge 2 3 [4] (by decide)).symm⟩
  have h1 : Nonempty (FactorGroup [2, 3, 4] ≃+ FactorGroup [3, 4, 2]) := factorPerm (by decide)
  have h2 : Nonempty (FactorGroup [3, 4, 2] ≃+ FactorGroup [12, 2]) := ⟨factorMerge 3 4 [2] (by decide)⟩
  exact factorNonemptyTrans (factorNonemptyTrans (h0) h1) h2
theorem shape17 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [8, 3] ≃+ FactorGroup r) := by
  refine ⟨[24], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [8, 3] ≃+ FactorGroup [24]) := ⟨factorMerge 8 3 [] (by decide)⟩
  exact h0
theorem shape18 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [12, 2] ≃+ FactorGroup r) := by
  refine ⟨[12, 2], by decide, ?_⟩
  exact ⟨AddEquiv.refl _⟩
theorem shape19 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [24] ≃+ FactorGroup r) := by
  refine ⟨[24], by decide, ?_⟩
  exact ⟨AddEquiv.refl _⟩
theorem shape20 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [5, 5] ≃+ FactorGroup r) := by
  refine ⟨[5, 5], by decide, ?_⟩
  exact ⟨AddEquiv.refl _⟩
theorem shape21 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [25] ≃+ FactorGroup r) := by
  refine ⟨[25], by decide, ?_⟩
  exact ⟨AddEquiv.refl _⟩
theorem shape22 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [2, 13] ≃+ FactorGroup r) := by
  refine ⟨[26], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [2, 13] ≃+ FactorGroup [26]) := ⟨factorMerge 2 13 [] (by decide)⟩
  exact h0
theorem shape23 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [13, 2] ≃+ FactorGroup r) := by
  refine ⟨[26], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [13, 2] ≃+ FactorGroup [26]) := ⟨factorMerge 13 2 [] (by decide)⟩
  exact h0
theorem shape24 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [26] ≃+ FactorGroup r) := by
  refine ⟨[26], by decide, ?_⟩
  exact ⟨AddEquiv.refl _⟩
theorem shape25 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [3, 3, 3] ≃+ FactorGroup r) := by
  refine ⟨[3, 3, 3], by decide, ?_⟩
  exact ⟨AddEquiv.refl _⟩
theorem shape26 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [3, 9] ≃+ FactorGroup r) := by
  refine ⟨[9, 3], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [3, 9] ≃+ FactorGroup [9, 3]) := factorPerm (by decide)
  exact h0
theorem shape27 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [9, 3] ≃+ FactorGroup r) := by
  refine ⟨[9, 3], by decide, ?_⟩
  exact ⟨AddEquiv.refl _⟩
theorem shape28 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [27] ≃+ FactorGroup r) := by
  refine ⟨[27], by decide, ?_⟩
  exact ⟨AddEquiv.refl _⟩
theorem shape29 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [2, 2, 7] ≃+ FactorGroup r) := by
  refine ⟨[14, 2], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [2, 2, 7] ≃+ FactorGroup [2, 7, 2]) := factorPerm (by decide)
  have h1 : Nonempty (FactorGroup [2, 7, 2] ≃+ FactorGroup [14, 2]) := ⟨factorMerge 2 7 [2] (by decide)⟩
  exact factorNonemptyTrans (h0) h1
theorem shape30 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [2, 7, 2] ≃+ FactorGroup r) := by
  refine ⟨[14, 2], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [2, 7, 2] ≃+ FactorGroup [14, 2]) := ⟨factorMerge 2 7 [2] (by decide)⟩
  exact h0
theorem shape31 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [2, 14] ≃+ FactorGroup r) := by
  refine ⟨[14, 2], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [2, 14] ≃+ FactorGroup [14, 2]) := factorPerm (by decide)
  exact h0
theorem shape32 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [4, 7] ≃+ FactorGroup r) := by
  refine ⟨[28], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [4, 7] ≃+ FactorGroup [28]) := ⟨factorMerge 4 7 [] (by decide)⟩
  exact h0
theorem shape33 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [7, 2, 2] ≃+ FactorGroup r) := by
  refine ⟨[14, 2], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [7, 2, 2] ≃+ FactorGroup [14, 2]) := ⟨factorMerge 7 2 [2] (by decide)⟩
  exact h0
theorem shape34 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [7, 4] ≃+ FactorGroup r) := by
  refine ⟨[28], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [7, 4] ≃+ FactorGroup [28]) := ⟨factorMerge 7 4 [] (by decide)⟩
  exact h0
theorem shape35 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [14, 2] ≃+ FactorGroup r) := by
  refine ⟨[14, 2], by decide, ?_⟩
  exact ⟨AddEquiv.refl _⟩
theorem shape36 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [28] ≃+ FactorGroup r) := by
  refine ⟨[28], by decide, ?_⟩
  exact ⟨AddEquiv.refl _⟩
theorem shape37 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [29] ≃+ FactorGroup r) := by
  refine ⟨[29], by decide, ?_⟩
  exact ⟨AddEquiv.refl _⟩
theorem shape38 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [2, 3, 5] ≃+ FactorGroup r) := by
  refine ⟨[30], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [2, 3, 5] ≃+ FactorGroup [6, 5]) := ⟨factorMerge 2 3 [5] (by decide)⟩
  have h1 : Nonempty (FactorGroup [6, 5] ≃+ FactorGroup [30]) := ⟨factorMerge 6 5 [] (by decide)⟩
  exact factorNonemptyTrans (h0) h1
theorem shape39 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [2, 5, 3] ≃+ FactorGroup r) := by
  refine ⟨[30], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [2, 5, 3] ≃+ FactorGroup [10, 3]) := ⟨factorMerge 2 5 [3] (by decide)⟩
  have h1 : Nonempty (FactorGroup [10, 3] ≃+ FactorGroup [30]) := ⟨factorMerge 10 3 [] (by decide)⟩
  exact factorNonemptyTrans (h0) h1
theorem shape40 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [2, 15] ≃+ FactorGroup r) := by
  refine ⟨[30], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [2, 15] ≃+ FactorGroup [30]) := ⟨factorMerge 2 15 [] (by decide)⟩
  exact h0
theorem shape41 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [3, 2, 5] ≃+ FactorGroup r) := by
  refine ⟨[30], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [3, 2, 5] ≃+ FactorGroup [6, 5]) := ⟨factorMerge 3 2 [5] (by decide)⟩
  have h1 : Nonempty (FactorGroup [6, 5] ≃+ FactorGroup [30]) := ⟨factorMerge 6 5 [] (by decide)⟩
  exact factorNonemptyTrans (h0) h1
theorem shape42 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [3, 5, 2] ≃+ FactorGroup r) := by
  refine ⟨[30], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [3, 5, 2] ≃+ FactorGroup [15, 2]) := ⟨factorMerge 3 5 [2] (by decide)⟩
  have h1 : Nonempty (FactorGroup [15, 2] ≃+ FactorGroup [30]) := ⟨factorMerge 15 2 [] (by decide)⟩
  exact factorNonemptyTrans (h0) h1
theorem shape43 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [3, 10] ≃+ FactorGroup r) := by
  refine ⟨[30], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [3, 10] ≃+ FactorGroup [30]) := ⟨factorMerge 3 10 [] (by decide)⟩
  exact h0
theorem shape44 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [5, 2, 3] ≃+ FactorGroup r) := by
  refine ⟨[30], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [5, 2, 3] ≃+ FactorGroup [10, 3]) := ⟨factorMerge 5 2 [3] (by decide)⟩
  have h1 : Nonempty (FactorGroup [10, 3] ≃+ FactorGroup [30]) := ⟨factorMerge 10 3 [] (by decide)⟩
  exact factorNonemptyTrans (h0) h1
theorem shape45 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [5, 3, 2] ≃+ FactorGroup r) := by
  refine ⟨[30], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [5, 3, 2] ≃+ FactorGroup [15, 2]) := ⟨factorMerge 5 3 [2] (by decide)⟩
  have h1 : Nonempty (FactorGroup [15, 2] ≃+ FactorGroup [30]) := ⟨factorMerge 15 2 [] (by decide)⟩
  exact factorNonemptyTrans (h0) h1
theorem shape46 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [5, 6] ≃+ FactorGroup r) := by
  refine ⟨[30], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [5, 6] ≃+ FactorGroup [30]) := ⟨factorMerge 5 6 [] (by decide)⟩
  exact h0
theorem shape47 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [6, 5] ≃+ FactorGroup r) := by
  refine ⟨[30], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [6, 5] ≃+ FactorGroup [30]) := ⟨factorMerge 6 5 [] (by decide)⟩
  exact h0
theorem shape48 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [10, 3] ≃+ FactorGroup r) := by
  refine ⟨[30], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [10, 3] ≃+ FactorGroup [30]) := ⟨factorMerge 10 3 [] (by decide)⟩
  exact h0
theorem shape49 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [15, 2] ≃+ FactorGroup r) := by
  refine ⟨[30], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [15, 2] ≃+ FactorGroup [30]) := ⟨factorMerge 15 2 [] (by decide)⟩
  exact h0
theorem shape50 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [30] ≃+ FactorGroup r) := by
  refine ⟨[30], by decide, ?_⟩
  exact ⟨AddEquiv.refl _⟩
theorem shape51 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [31] ≃+ FactorGroup r) := by
  refine ⟨[31], by decide, ?_⟩
  exact ⟨AddEquiv.refl _⟩
theorem shape52 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [2, 2, 2, 2, 2] ≃+ FactorGroup r) := by
  refine ⟨[2, 2, 2, 2, 2], by decide, ?_⟩
  exact ⟨AddEquiv.refl _⟩
theorem shape53 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [2, 2, 2, 4] ≃+ FactorGroup r) := by
  refine ⟨[4, 2, 2, 2], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [2, 2, 2, 4] ≃+ FactorGroup [4, 2, 2, 2]) := factorPerm (by decide)
  exact h0
theorem shape54 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [2, 2, 4, 2] ≃+ FactorGroup r) := by
  refine ⟨[4, 2, 2, 2], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [2, 2, 4, 2] ≃+ FactorGroup [4, 2, 2, 2]) := factorPerm (by decide)
  exact h0
theorem shape55 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [2, 2, 8] ≃+ FactorGroup r) := by
  refine ⟨[8, 2, 2], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [2, 2, 8] ≃+ FactorGroup [8, 2, 2]) := factorPerm (by decide)
  exact h0
theorem shape56 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [2, 4, 2, 2] ≃+ FactorGroup r) := by
  refine ⟨[4, 2, 2, 2], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [2, 4, 2, 2] ≃+ FactorGroup [4, 2, 2, 2]) := factorPerm (by decide)
  exact h0
theorem shape57 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [2, 4, 4] ≃+ FactorGroup r) := by
  refine ⟨[4, 4, 2], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [2, 4, 4] ≃+ FactorGroup [4, 4, 2]) := factorPerm (by decide)
  exact h0
theorem shape58 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [2, 8, 2] ≃+ FactorGroup r) := by
  refine ⟨[8, 2, 2], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [2, 8, 2] ≃+ FactorGroup [8, 2, 2]) := factorPerm (by decide)
  exact h0
theorem shape59 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [2, 16] ≃+ FactorGroup r) := by
  refine ⟨[16, 2], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [2, 16] ≃+ FactorGroup [16, 2]) := factorPerm (by decide)
  exact h0
theorem shape60 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [4, 2, 2, 2] ≃+ FactorGroup r) := by
  refine ⟨[4, 2, 2, 2], by decide, ?_⟩
  exact ⟨AddEquiv.refl _⟩
theorem shape61 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [4, 2, 4] ≃+ FactorGroup r) := by
  refine ⟨[4, 4, 2], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [4, 2, 4] ≃+ FactorGroup [4, 4, 2]) := factorPerm (by decide)
  exact h0
theorem shape62 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [4, 4, 2] ≃+ FactorGroup r) := by
  refine ⟨[4, 4, 2], by decide, ?_⟩
  exact ⟨AddEquiv.refl _⟩
theorem shape63 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [4, 8] ≃+ FactorGroup r) := by
  refine ⟨[8, 4], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [4, 8] ≃+ FactorGroup [8, 4]) := factorPerm (by decide)
  exact h0
theorem shape64 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [8, 2, 2] ≃+ FactorGroup r) := by
  refine ⟨[8, 2, 2], by decide, ?_⟩
  exact ⟨AddEquiv.refl _⟩
theorem shape65 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [8, 4] ≃+ FactorGroup r) := by
  refine ⟨[8, 4], by decide, ?_⟩
  exact ⟨AddEquiv.refl _⟩
theorem shape66 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [16, 2] ≃+ FactorGroup r) := by
  refine ⟨[16, 2], by decide, ?_⟩
  exact ⟨AddEquiv.refl _⟩
theorem shape67 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [32] ≃+ FactorGroup r) := by
  refine ⟨[32], by decide, ?_⟩
  exact ⟨AddEquiv.refl _⟩
theorem shape68 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [3, 11] ≃+ FactorGroup r) := by
  refine ⟨[33], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [3, 11] ≃+ FactorGroup [33]) := ⟨factorMerge 3 11 [] (by decide)⟩
  exact h0
theorem shape69 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [11, 3] ≃+ FactorGroup r) := by
  refine ⟨[33], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [11, 3] ≃+ FactorGroup [33]) := ⟨factorMerge 11 3 [] (by decide)⟩
  exact h0
theorem shape70 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [33] ≃+ FactorGroup r) := by
  refine ⟨[33], by decide, ?_⟩
  exact ⟨AddEquiv.refl _⟩
theorem shape71 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [2, 17] ≃+ FactorGroup r) := by
  refine ⟨[34], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [2, 17] ≃+ FactorGroup [34]) := ⟨factorMerge 2 17 [] (by decide)⟩
  exact h0
theorem shape72 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [17, 2] ≃+ FactorGroup r) := by
  refine ⟨[34], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [17, 2] ≃+ FactorGroup [34]) := ⟨factorMerge 17 2 [] (by decide)⟩
  exact h0
theorem shape73 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [34] ≃+ FactorGroup r) := by
  refine ⟨[34], by decide, ?_⟩
  exact ⟨AddEquiv.refl _⟩
theorem shape74 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [5, 7] ≃+ FactorGroup r) := by
  refine ⟨[35], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [5, 7] ≃+ FactorGroup [35]) := ⟨factorMerge 5 7 [] (by decide)⟩
  exact h0
theorem shape75 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [7, 5] ≃+ FactorGroup r) := by
  refine ⟨[35], by decide, ?_⟩
  have h0 : Nonempty (FactorGroup [7, 5] ≃+ FactorGroup [35]) := ⟨factorMerge 7 5 [] (by decide)⟩
  exact h0
theorem shape76 : ∃ r ∈ standardShapes, Nonempty (FactorGroup [35] ≃+ FactorGroup r) := by
  refine ⟨[35], by decide, ?_⟩
  exact ⟨AddEquiv.refl _⟩
theorem classify_standard (n : ℕ) (l : List ℕ) (hn : 24 ≤ n) (hn' : n < 36)
    (h : l ∈ factorLists 5 n) :
    ∃ r ∈ standardShapes, Nonempty (FactorGroup l ≃+ FactorGroup r) := by
  have hnvals : n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 ∨ n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 := by omega
  rcases hnvals with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [lists24] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact shape0
    · exact shape1
    · exact shape2
    · exact shape3
    · exact shape4
    · exact shape5
    · exact shape6
    · exact shape7
    · exact shape8
    · exact shape9
    · exact shape10
    · exact shape11
    · exact shape12
    · exact shape13
    · exact shape14
    · exact shape15
    · exact shape16
    · exact shape17
    · exact shape18
    · exact shape19
  · rw [lists25] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact shape20
    · exact shape21
  · rw [lists26] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact shape22
    · exact shape23
    · exact shape24
  · rw [lists27] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact shape25
    · exact shape26
    · exact shape27
    · exact shape28
  · rw [lists28] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact shape29
    · exact shape30
    · exact shape31
    · exact shape32
    · exact shape33
    · exact shape34
    · exact shape35
    · exact shape36
  · rw [lists29] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst l
    exact shape37
  · rw [lists30] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact shape38
    · exact shape39
    · exact shape40
    · exact shape41
    · exact shape42
    · exact shape43
    · exact shape44
    · exact shape45
    · exact shape46
    · exact shape47
    · exact shape48
    · exact shape49
    · exact shape50
  · rw [lists31] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst l
    exact shape51
  · rw [lists32] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact shape52
    · exact shape53
    · exact shape54
    · exact shape55
    · exact shape56
    · exact shape57
    · exact shape58
    · exact shape59
    · exact shape60
    · exact shape61
    · exact shape62
    · exact shape63
    · exact shape64
    · exact shape65
    · exact shape66
    · exact shape67
  · rw [lists33] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact shape68
    · exact shape69
    · exact shape70
  · rw [lists34] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact shape71
    · exact shape72
    · exact shape73
  · rw [lists35] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact shape74
    · exact shape75
    · exact shape76
theorem finite_abelian_standard (A : Type) [AddCommGroup A] [Finite A]
    (hn : 24 ≤ Nat.card A) (hn' : Nat.card A < 36) :
    ∃ r ∈ standardShapes, Nonempty (A ≃+ FactorGroup r) := by
  obtain ⟨l,hl,⟨e⟩⟩ := finite_abelian_factorLists A hn'
  obtain ⟨r,hr,⟨f⟩⟩ := classify_standard (Nat.card A) l hn hn' hl
  exact ⟨r,hr,⟨e.trans f⟩⟩
end E34C
#print axioms E34C.finite_abelian_standard
