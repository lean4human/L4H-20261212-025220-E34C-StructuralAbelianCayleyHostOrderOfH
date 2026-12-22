import ExactHost
import EncodedSearch

namespace E34C

def codeVector (r : ℕ) (x : ℕ) : Binary r :=
  fun i => if x.testBit i.val then 1 else 0

def vectorCode (r : ℕ) (x : Binary r) : ℕ :=
  (List.finRange r).foldr (fun i acc => (x i).val * 2^i.val + acc) 0

def binaryVectors (r : ℕ) : List (Binary r) :=
  (List.range (2^r)).map (codeVector r)

def productValues (m r : ℕ) : List (ZMod m × Binary r) :=
  (List.range m).flatMap fun a => (binaryVectors r).map fun b => ((a : ZMod m), b)

def productCode {m r : ℕ} (x : ZMod m × Binary r) : ℕ :=
  x.1.val * 2^r + vectorCode r x.2

end E34C

namespace E34C

def highDiff (m r a b : ℕ) : ℕ :=
  ((a / 2^r + m - b / 2^r) % m) * 2^r +
    ((a % 2^r) ^^^ (b % 2^r))

def encodedTupleChoices (all : List ℕ) (r : ℕ) (xs : List ℕ)
    (_p : MaskPartial ℕ) (v : Vertex) : List ℕ :=
  match v with
  | some (i,b) => if i = 0 then
      all.filter fun a =>
        (xs[(b.val+1)%5]?.map (fun x => vectorCode r (codeVector r x))) == some (a % 2^r)
    else all
  | none => all

theorem encodedTupleChoices_eq (m r : ℕ)
    (hvec : Function.Injective (vectorCode r))
    (hrem : ∀ a : ZMod m × Binary r, productCode a % 2^r = vectorCode r a.2)
    (all : List (ZMod m × Binary r)) (xs : List ℕ)
    (p : MaskPartial (ZMod m × Binary r)) (v : Vertex) :
    encodedTupleChoices (all.map productCode) r xs
      (encodedState productCode p) v =
    (tupleChoices all (xs.map (codeVector r)) p v).map productCode := by
  cases v with
  | none => rfl
  | some ij =>
    obtain ⟨i,b⟩ := ij
    by_cases hi : i = 0
    · subst i
      simp only [encodedTupleChoices, tupleChoices, List.filter_map, Function.comp_def,
        ite_true, hrem, List.getElem?_map]
      congr 1
      congr 1
      funext a
      apply Bool.eq_iff_iff.mpr
      cases h : xs[(b.val+1)%5]? <;> simp [hvec.eq_iff]
    · simp [encodedTupleChoices,tupleChoices,hi]

def encodedHighVerify (m r : ℕ) (xs : List ℕ) : Bool :=
  encodedSearch (List.range (m*2^r)) (highDiff m r) 19
    (encodedTupleChoices (List.range (m*2^r)) r xs)
    ⟨[(none,0)],0,0⟩ rootedOrder

theorem encodedHighVerify_eq (m r : ℕ)
    (hvec : Function.Injective (vectorCode r))
    (hinj : Function.Injective (productCode : ZMod m × Binary r → ℕ))
    (hrem : ∀ a : ZMod m × Binary r, productCode a % 2^r = vectorCode r a.2)
    (hdiff : ∀ a b : ZMod m × Binary r,
      highDiff m r (productCode a) (productCode b) = productCode (a-b))
    (hvs : (productValues m r).map productCode = List.range (m*2^r))
    (hzero : productCode (0 : ZMod m × Binary r) = 0)
    (xs : List ℕ) :
    encodedHighVerify m r xs =
      prunedSearch (productValues m r) productCode 19
        (tupleChoices (productValues m r) (xs.map (codeVector r)))
        (encodePartial productCode (centerPartial (ZMod m × Binary r))) rootedOrder := by
  unfold encodedHighVerify
  rw [← hvs]
  have hstate : (⟨[(none,0)],0,0⟩ : MaskPartial ℕ) =
      encodedState productCode (encodePartial productCode (centerPartial (ZMod m × Binary r))) := by
    simp [encodedState, encodePartial, centerPartial, maskOf, hzero]
  rw [hstate]
  exact encodedSearch_eq productCode hinj (highDiff m r) hdiff
    (productValues m r) 19 _ _ (encodedTupleChoices_eq m r hvec hrem _ xs) _ _

end E34C
