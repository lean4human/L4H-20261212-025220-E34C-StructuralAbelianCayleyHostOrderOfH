import MaskSearch

namespace E34C

/-- Vertices still to assign which are anticomplete to every assigned noncentral vertex. -/
def crossFuture {A : Type} (p : MaskPartial A) (rest : List Vertex) : List Vertex :=
  rest.filter fun v => p.labels.all fun w =>
    w.1 == none || !decide (E34CModel.hAdj v w.1)

/-- Unused host labels with no forced-positive difference to any assigned noncentral label. -/
def crossAvailable {A : Type} [AddCommGroup A] [DecidableEq A]
    (all : List A) (label : A → ℕ) (p : MaskPartial A) : List A :=
  all.filter fun a =>
    !p.labels.any (fun w => w.2 == a) &&
    p.labels.all (fun w => w.1 == none || !p.positive.testBit (label (a-w.2)))

def crossPrune {A : Type} [AddCommGroup A] [DecidableEq A]
    (all : List A) (label : A → ℕ) (p : MaskPartial A) (rest : List Vertex) : Bool :=
  let future := crossFuture p rest
  let avail := crossAvailable all label p
  decide (future.length ≤ avail.length) &&
    decide ((future.filter fun v => !decide (E34CModel.hAdj v none)).length ≤
      (avail.filter fun a => !p.positive.testBit (label a)).length)

theorem crossPrune_complete {A : Type} [AddCommGroup A] [DecidableEq A]
    (all : List A) (hall : ∀ a, a ∈ all) (label : A → ℕ) (hlabel : Function.Injective label)
    (p : Partial A) (S : Set A) (f : Vertex → A) (hzero : f none = 0)
    (hinj : Function.Injective f)
    (hf : ∀ u v, u ≠ v → (E34CModel.hAdj u v ↔ f u - f v ∈ S))
    (rest : List Vertex) (hnodup : rest.Nodup) (hp : Restricts p S f)
    (hdisj : ∀ v ∈ rest, ∀ w b, (w,b) ∈ p.labels → v ≠ w)
    (hnone : none ∉ rest) :
    crossPrune all label (encodePartial label p) rest = true := by
  let future := crossFuture (encodePartial label p) rest
  let avail := crossAvailable all label (encodePartial label p)
  have hpos (a : A) (h : (maskOf label p.positive).testBit (label a) = true) : a ∈ S := by
    obtain ⟨b,hb,heq⟩ := (maskOf_testBit _ _ _).mp h
    have hba := hlabel heq
    simpa [hba] using hp.2.1 b hb
  have hm (v : Vertex) (hv : v ∈ future) : f v ∈ avail := by
    simp only [future, crossFuture, encodePartial, List.mem_filter] at hv
    simp only [avail, crossAvailable, encodePartial, List.mem_filter, Bool.and_eq_true]
    refine ⟨hall _, ?_, ?_⟩
    · simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
      intro w hw heq
      have hwf := hp.1 w.1 w.2 (by simpa using hw)
      have hne := hdisj v hv.1 w.1 w.2 (by simpa using hw)
      exact hne (hinj (heq.symm.trans hwf))
    · simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true']
      intro w hw
      have hvw := List.all_eq_true.mp hv.2 w hw
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hvw
      rcases hvw with h | h
      · exact Or.inl h
      · right
        apply Bool.eq_false_iff.mpr
        intro ht
        have hmem := hpos _ ht
        have hwf := hp.1 w.1 w.2 (by simpa using hw)
        rw [hwf] at hmem
        exact h ((hf v w.1 (hdisj v hv.1 w.1 w.2 (by simpa using hw))).mpr hmem)
  have hcount (l : List Vertex) (r : List A) (hn : l.Nodup)
      (hm : ∀ v ∈ l, f v ∈ r) : l.length ≤ r.length := by
    have hsub : l.toFinset.image f ⊆ r.toFinset := by
      intro a ha
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
      exact List.mem_toFinset.mpr (hm v (List.mem_toFinset.mp hv))
    have h := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, List.toFinset_card_of_nodup hn] at h
    exact h.trans (List.toFinset_card_le r)
  have hnodup' : future.Nodup := hnodup.filter _
  have hfirst := hcount future avail hnodup' hm
  have hsecond : (future.filter fun v => !decide (E34CModel.hAdj v none)).length ≤
      (avail.filter fun a => !(maskOf label p.positive).testBit (label a)).length := by
    apply hcount _ _ (hnodup'.filter _)
    intro v hv
    have hv' := List.mem_filter.mp hv
    refine List.mem_filter.mpr ⟨hm v hv'.1, ?_⟩
    simp only [Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro ht
    have hmem := hpos _ ht
    have hnon : ¬ E34CModel.hAdj v none := by
      simpa using hv'.2
    have hvr : v ∈ rest := (List.mem_filter.mp hv'.1).1
    have hvne : v ≠ none := fun he => hnone (he ▸ hvr)
    exact hnon ((hf v none hvne).mpr (by simpa [hzero] using hmem))
  change decide (future.length ≤ avail.length) &&
    decide ((future.filter fun v => !decide (E34CModel.hAdj v none)).length ≤
      (avail.filter fun a => !(maskOf label p.positive).testBit (label a)).length) = true
  rw [Bool.and_eq_true]
  exact ⟨by simpa using hfirst, by simpa using hsecond⟩

end E34C
