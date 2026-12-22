import PrunedSearch

namespace E34C

def encodedState {A : Type} (label : A → ℕ) (p : MaskPartial A) : MaskPartial ℕ :=
  ⟨p.labels.map (fun (v,a) => (v,label a)), p.positive, p.negative⟩

def encodedExtend (diff : ℕ → ℕ → ℕ) (p : MaskPartial ℕ)
    (v : Vertex) (a : ℕ) : MaskPartial ℕ :=
  let update := fun (w,b) (pq : ℕ × ℕ) =>
    let bits := 2^(diff a b) ||| 2^(diff b a)
    if E34CModel.hAdj v w then (bits ||| pq.1, pq.2)
    else (pq.1, bits ||| pq.2)
  let (pp,qq) := p.labels.foldr update (p.positive,p.negative)
  ⟨(v,a)::p.labels, pp, qq⟩

theorem encodedExtend_eq {A : Type} [AddCommGroup A]
    (label : A → ℕ) (diff : ℕ → ℕ → ℕ)
    (hdiff : ∀ a b : A, diff (label a) (label b) = label (a-b))
    (p : MaskPartial A) (v : Vertex) (a : A) :
    encodedExtend diff (encodedState label p) v (label a) =
      encodedState label (extendMask label p v a) := by
  cases p with
  | mk l pp qq =>
    simp only [encodedExtend, encodedState, extendMask, List.foldr_map, List.map_cons, hdiff]

def encodedCrossAvailable (all : List ℕ) (diff : ℕ → ℕ → ℕ) (p : MaskPartial ℕ) : List ℕ :=
  all.filter fun a =>
    !p.labels.any (fun w => w.2 == a) &&
    p.labels.all (fun w => w.1 == none || !p.positive.testBit (diff a w.2))

def encodedCrossPrune (all : List ℕ) (diff : ℕ → ℕ → ℕ)
    (p : MaskPartial ℕ) (rest : List Vertex) : Bool :=
  let future := crossFuture p rest
  let avail := encodedCrossAvailable all diff p
  decide (future.length ≤ avail.length) &&
    decide ((future.filter fun v => !decide (E34CModel.hAdj v none)).length ≤
      (avail.filter fun a => !p.positive.testBit a).length)

theorem encodedCrossFuture_eq {A : Type} (label : A → ℕ) (p : MaskPartial A)
    (rest : List Vertex) :
    crossFuture (encodedState label p) rest = crossFuture p rest := by
  simp [crossFuture, encodedState, List.all_map, Function.comp_def]

theorem encodedCrossAvailable_eq {A : Type} [AddCommGroup A] [DecidableEq A]
    (label : A → ℕ) (hinj : Function.Injective label) (diff : ℕ → ℕ → ℕ)
    (hdiff : ∀ a b : A, diff (label a) (label b) = label (a-b))
    (all : List A) (p : MaskPartial A) :
    encodedCrossAvailable (all.map label) diff (encodedState label p) =
      (crossAvailable all label p).map label := by
  have heq (a b : A) : (label a == label b) = (a == b) := by
    apply Bool.eq_iff_iff.mpr
    simp [hinj.eq_iff]
  simp only [encodedCrossAvailable, crossAvailable, encodedState, List.filter_map,
    List.any_map, List.all_map, Function.comp_def, hdiff, heq]

theorem encodedCrossPrune_eq {A : Type} [AddCommGroup A] [DecidableEq A]
    (label : A → ℕ) (hinj : Function.Injective label) (diff : ℕ → ℕ → ℕ)
    (hdiff : ∀ a b : A, diff (label a) (label b) = label (a-b))
    (all : List A) (p : MaskPartial A) (rest : List Vertex) :
    encodedCrossPrune (all.map label) diff (encodedState label p) rest =
      crossPrune all label p rest := by
  simp only [encodedCrossPrune, crossPrune]
  rw [encodedCrossFuture_eq, encodedCrossAvailable_eq label hinj diff hdiff]
  simp [encodedState, List.filter_map, Function.comp_def]

def encodedSearch (all : List ℕ) (diff : ℕ → ℕ → ℕ) (cap : ℕ)
    (choices : MaskPartial ℕ → Vertex → List ℕ) (p : MaskPartial ℕ) :
    List Vertex → Bool
  | [] => true
  | v :: vs =>
    encodedCrossPrune all diff p (v::vs) &&
    (choices p v).any fun a =>
      !p.labels.any (fun x => x.2 == a) &&
      (let p' := encodedExtend diff p v a
       goodMask p' && decide (maskCount all id p'.positive ≤ cap) &&
          encodedSearch all diff cap choices p' vs)

theorem encodedSearch_eq {A : Type} [AddCommGroup A] [DecidableEq A]
    (label : A → ℕ) (hinj : Function.Injective label) (diff : ℕ → ℕ → ℕ)
    (hdiff : ∀ a b : A, diff (label a) (label b) = label (a-b))
    (all : List A) (cap : ℕ) (choices : MaskPartial A → Vertex → List A)
    (echoices : MaskPartial ℕ → Vertex → List ℕ)
    (hchoice : ∀ p v, echoices (encodedState label p) v = (choices p v).map label)
    (p : MaskPartial A) (rest : List Vertex) :
    encodedSearch (all.map label) diff cap echoices (encodedState label p) rest =
      prunedSearch all label cap choices p rest := by
  induction rest generalizing p with
  | nil => rfl
  | cons v vs ih =>
    have heq (a b : A) : (label a == label b) = (a == b) := by
      apply Bool.eq_iff_iff.mpr
      simp [hinj.eq_iff]
    simp only [encodedSearch, prunedSearch]
    rw [encodedCrossPrune_eq label hinj diff hdiff, hchoice]
    simp only [List.any_map, Function.comp_def, encodedExtend_eq label diff hdiff, ih]
    simp [goodMask, maskCount, encodedState, List.filter_map, List.any_map, Function.comp_def, heq]
    rfl

end E34C
