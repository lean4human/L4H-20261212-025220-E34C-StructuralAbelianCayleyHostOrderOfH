import EncodedSearch

namespace E34C

def encodedBranch (all : List ℕ) (diff : ℕ → ℕ → ℕ) (cap : ℕ)
    (choices : MaskPartial ℕ → Vertex → List ℕ) (p : MaskPartial ℕ)
    (v : Vertex) (vs : List Vertex) (a : ℕ) : Bool :=
  !p.labels.any (fun x => x.2 == a) &&
      (let p' := encodedExtend diff p v a
       goodMask p' && decide (maskCount all id p'.positive ≤ cap) &&
          encodedSearch all diff cap choices p' vs)

theorem encodedSearch_cons_eq (all : List ℕ) (diff : ℕ → ℕ → ℕ) (cap : ℕ)
    (choices : MaskPartial ℕ → Vertex → List ℕ) (p : MaskPartial ℕ)
    (v : Vertex) (vs : List Vertex) :
    encodedSearch all diff cap choices p (v::vs) =
      (encodedCrossPrune all diff p (v::vs) &&
        (choices p v).any (encodedBranch all diff cap choices p v vs)) := rfl

theorem encodedSearch_fixedStep (all : List ℕ) (diff : ℕ → ℕ → ℕ) (cap : ℕ)
    (choices : MaskPartial ℕ → Vertex → List ℕ) (p : MaskPartial ℕ)
    (v : Vertex) (vs : List Vertex) (a : ℕ)
    (hc : encodedCrossPrune all diff p (v::vs) = true)
    (hchoice : choices p v = [a])
    (hfresh : p.labels.any (fun x => x.2 == a) = false)
    (hgood : goodMask (encodedExtend diff p v a) = true)
    (hcap : maskCount all id (encodedExtend diff p v a).positive ≤ cap) :
    encodedSearch all diff cap choices p (v::vs) =
      encodedSearch all diff cap choices (encodedExtend diff p v a) vs := by
  simp [encodedSearch_cons_eq, hc, hchoice, encodedBranch, hfresh, hgood, hcap]

end E34C

namespace E34C

def encodedLocalOK (all : List ℕ) (diff : ℕ → ℕ → ℕ) (cap : ℕ)
    (p : MaskPartial ℕ) (v : Vertex) (a : ℕ) : Bool :=
  !p.labels.any (fun x => x.2 == a) &&
    (let p' := encodedExtend diff p v a
     goodMask p' && decide (maskCount all id p'.positive ≤ cap))

def encodedValidChoices (all : List ℕ) (diff : ℕ → ℕ → ℕ) (cap : ℕ)
    (choices : MaskPartial ℕ → Vertex → List ℕ) (p : MaskPartial ℕ) (v : Vertex) : List ℕ :=
  (choices p v).filter (encodedLocalOK all diff cap p v)

theorem encodedSearch_false_of_local (all : List ℕ) (diff : ℕ → ℕ → ℕ) (cap : ℕ)
    (choices : MaskPartial ℕ → Vertex → List ℕ) (p : MaskPartial ℕ)
    (v : Vertex) (vs : List Vertex)
    (h : ∀ a ∈ encodedValidChoices all diff cap choices p v,
      encodedSearch all diff cap choices (encodedExtend diff p v a) vs = false) :
    encodedSearch all diff cap choices p (v::vs) = false := by
  rw [encodedSearch_cons_eq]
  have hh : (choices p v).any (encodedBranch all diff cap choices p v vs) = false := by
    apply List.any_eq_false.mpr
    intro a ha
    by_cases hok : encodedLocalOK all diff cap p v a = true
    · have hm : a ∈ encodedValidChoices all diff cap choices p v :=
        List.mem_filter.mpr ⟨ha,hok⟩
      simp [encodedBranch, h a hm]
    · have hbad : encodedLocalOK all diff cap p v a = false :=
        Bool.eq_false_iff.mpr hok
      rw [show encodedBranch all diff cap choices p v vs a =
          (encodedLocalOK all diff cap p v a &&
            encodedSearch all diff cap choices (encodedExtend diff p v a) vs) by
          simp [encodedBranch,encodedLocalOK, Bool.and_assoc],
        hbad]
      simp
  simp [hh]

end E34C

namespace E34C

def encodedActive (all : List ℕ) (diff : ℕ → ℕ → ℕ) (cap : ℕ)
    (p : MaskPartial ℕ) (v : Vertex) (rest : List Vertex) (a : ℕ) : Bool :=
  encodedLocalOK all diff cap p v a &&
    encodedCrossPrune all diff (encodedExtend diff p v a) rest

def encodedActiveChoices (all : List ℕ) (diff : ℕ → ℕ → ℕ) (cap : ℕ)
    (choices : MaskPartial ℕ → Vertex → List ℕ) (p : MaskPartial ℕ)
    (v : Vertex) (rest : List Vertex) : List ℕ :=
  (choices p v).filter (encodedActive all diff cap p v rest)

theorem encodedSearch_false_of_active (all : List ℕ) (diff : ℕ → ℕ → ℕ) (cap : ℕ)
    (choices : MaskPartial ℕ → Vertex → List ℕ) (p : MaskPartial ℕ)
    (v w : Vertex) (ws : List Vertex)
    (h : ∀ a ∈ encodedActiveChoices all diff cap choices p v (w::ws),
      encodedSearch all diff cap choices (encodedExtend diff p v a) (w::ws) = false) :
    encodedSearch all diff cap choices p (v::w::ws) = false := by
  apply encodedSearch_false_of_local
  intro a ha
  have ha' := List.mem_filter.mp ha
  by_cases hc : encodedCrossPrune all diff (encodedExtend diff p v a) (w::ws) = true
  · apply h a
    apply List.mem_filter.mpr
    exact ⟨ha'.1, by simp [encodedActive,ha'.2,hc]⟩
  · rw [encodedSearch_cons_eq]
    simp [Bool.eq_false_iff.mpr hc]

end E34C

namespace E34C

theorem encodedActiveChoices_eq_filter (all : List ℕ) (diff : ℕ → ℕ → ℕ) (cap : ℕ)
    (choices : MaskPartial ℕ → Vertex → List ℕ) (p : MaskPartial ℕ)
    (v : Vertex) (rest : List Vertex) :
    encodedActiveChoices all diff cap choices p v rest =
      (encodedValidChoices all diff cap choices p v).filter
        (fun a => encodedCrossPrune all diff (encodedExtend diff p v a) rest) := by
  simp only [encodedActiveChoices,encodedValidChoices,List.filter_filter]
  congr 1
  funext a
  exact Bool.and_comm _ _

end E34C
