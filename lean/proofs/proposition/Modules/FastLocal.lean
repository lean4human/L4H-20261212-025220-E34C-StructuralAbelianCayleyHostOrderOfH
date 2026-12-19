import ShiftMasks

namespace E34C

def edgeDiffBits (diff : ℕ → ℕ → ℕ) (a b : ℕ) : ℕ := 2^(diff a b) ||| 2^(diff b a)

def edgeDiffMatches (diff : ℕ → ℕ → ℕ) (a b k : ℕ) : Bool :=
  decide (diff a b = k) || decide (diff b a = k)

theorem edgeDiffBits_bit (diff : ℕ → ℕ → ℕ) (a b k : ℕ) :
    (edgeDiffBits diff a b).testBit k = edgeDiffMatches diff a b k := by
  simp [edgeDiffBits,edgeDiffMatches,Nat.testBit_two_pow]

theorem extendBits_positive (diff : ℕ → ℕ → ℕ) (p : MaskPartial ℕ)
    (v : Vertex) (a k : ℕ) :
    (encodedExtend diff p v a).positive.testBit k =
      (p.positive.testBit k || p.labels.any (fun w =>
        decide (E34CModel.hAdj v w.1) && edgeDiffMatches diff a w.2 k)) := by
  cases p with
  | mk l P Q =>
    unfold encodedExtend
    simp only
    induction l with
    | nil => simp
    | cons w l ih =>
      simp only [List.foldr_cons,List.any_cons]
      by_cases he : E34CModel.hAdj v w.1
      · simp only [he,ite_true,Nat.testBit_or,decide_true,Bool.true_and]
        rw [ih]
        simp [edgeDiffMatches,Nat.testBit_two_pow,Bool.or_assoc,Bool.or_left_comm]
      · simp [he,ih]

theorem extendBits_negative (diff : ℕ → ℕ → ℕ) (p : MaskPartial ℕ)
    (v : Vertex) (a k : ℕ) :
    (encodedExtend diff p v a).negative.testBit k =
      (p.negative.testBit k || p.labels.any (fun w =>
        !decide (E34CModel.hAdj v w.1) && edgeDiffMatches diff a w.2 k)) := by
  cases p with
  | mk l P Q =>
    unfold encodedExtend
    simp only
    induction l with
    | nil => simp
    | cons w l ih =>
      simp only [List.foldr_cons,List.any_cons]
      by_cases he : E34CModel.hAdj v w.1
      · simp [he,ih]
      · simp only [he,ite_false,Nat.testBit_or,decide_false,Bool.not_false,Bool.true_and]
        rw [ih]
        simp [edgeDiffMatches,Nat.testBit_two_pow,Bool.or_assoc,Bool.or_left_comm]

theorem goodMask_disjoint_bit {p : MaskPartial ℕ} (h : goodMask p = true) (k : ℕ) :
    ¬ (p.positive.testBit k = true ∧ p.negative.testBit k = true) := by
  have h' : p.positive &&& p.negative = 0 := beq_iff_eq.mp h
  have hk := congrArg (fun x => x.testBit k) h'
  simp [Nat.testBit_and] at hk
  intro hboth
  exact Bool.eq_false_iff.mp (hk hboth.1) hboth.2

theorem localOK_old_constraints (diff : ℕ → ℕ → ℕ) (all : List ℕ) (cap : ℕ)
    (p : MaskPartial ℕ) (v : Vertex) (a : ℕ)
    (h : encodedLocalOK all diff cap p v a = true) :
    (∀ w ∈ p.labels, w.2 ≠ a) ∧
    ∀ w ∈ p.labels, (if E34CModel.hAdj v w.1 then p.negative else p.positive).testBit (diff a w.2) = false := by
  simp only [encodedLocalOK,Bool.and_eq_true,Bool.not_eq_true',List.any_eq_false,beq_iff_eq] at h
  refine ⟨h.1,?_⟩
  intro w hw
  have hd := goodMask_disjoint_bit h.2.1 (diff a w.2)
  by_cases he : E34CModel.hAdj v w.1
  · rw [ite_eq_left he]
    apply Bool.eq_false_iff.mpr
    intro hneg
    apply hd
    constructor
    · rw [extendBits_positive]
      rw [Bool.or_eq_true]
      right
      apply List.any_eq_true.mpr
      exact ⟨w,hw,by simp [he,edgeDiffMatches]⟩
    · rw [extendBits_negative]
      simp [hneg]
  · rw [ite_eq_right he]
    apply Bool.eq_false_iff.mpr
    intro hpos
    apply hd
    constructor
    · rw [extendBits_positive]
      simp [hpos]
    · rw [extendBits_negative]
      rw [Bool.or_eq_true]
      right
      apply List.any_eq_true.mpr
      exact ⟨w,hw,by simp [he,edgeDiffMatches]⟩

def prelimForbidden (rules : ℕ → List ShiftRule) (p : MaskPartial ℕ) (v : Vertex) : ℕ :=
  p.labels.foldr (fun w m => shiftTranslate rules w.2
    (if E34CModel.hAdj v w.1 then p.negative else p.positive) ||| m) (usedBits p)

theorem prelimForbidden_bit (n : ℕ) (diff : ℕ → ℕ → ℕ)
    (rules : ℕ → List ShiftRule) (ht : ∀ a y : Fin n, translatedSources (rules y) a = [diff a y])
    (p : MaskPartial ℕ) (v : Vertex) (a : ℕ) (ha:a<n) (hp : ∀ w ∈ p.labels, w.2<n) :
    (prelimForbidden rules p v).testBit a = true ↔
      (∃ w ∈ p.labels, w.2=a) ∨
        ∃ w ∈ p.labels, (if E34CModel.hAdj v w.1 then p.negative else p.positive).testBit (diff a w.2)=true := by
  unfold prelimForbidden
  let bits := fun w : Vertex × ℕ => if E34CModel.hAdj v w.1 then p.negative else p.positive
  have hfold (l : List (Vertex × ℕ)) (hl : ∀ w ∈ l, w.2<n) :
      (l.foldr (fun w m => shiftTranslate rules w.2 (bits w) ||| m)
        (usedBits p)).testBit a = true ↔
      (usedBits p).testBit a=true ∨
        ∃ w ∈ l, (bits w).testBit (diff a w.2)=true := by
    induction l with
    | nil => simp
    | cons w l ih =>
      have hw := hl w (by simp)
      have hl' : ∀ w∈l,w.2<n := fun w h => hl w (by simp [h])
      simp only [List.foldr_cons,List.mem_cons,Nat.testBit_or,Bool.or_eq_true,
        shiftTranslate_bit n diff rules ht w.2 (bits w) a hw ha,ih hl']
      constructor
      · rintro (h | h | ⟨x,hx,hb⟩)
        · exact Or.inr ⟨w,Or.inl rfl,h⟩
        · exact Or.inl h
        · exact Or.inr ⟨x,Or.inr hx,hb⟩
      · rintro (h | ⟨x,hx,hb⟩)
        · exact Or.inr (Or.inl h)
        · rcases hx with rfl|hx
          · exact Or.inl hb
          · exact Or.inr (Or.inr ⟨x,hx,hb⟩)
  rw [hfold p.labels hp,usedBits_bit]

def shiftedValidChoices (n : ℕ) (diff : ℕ → ℕ → ℕ) (rules : ℕ → List ShiftRule)
    (cap : ℕ) (choices : MaskPartial ℕ → Vertex → List ℕ) (p : MaskPartial ℕ) (v : Vertex) : List ℕ :=
  let banned := prelimForbidden rules p v
  ((choices p v).filter fun a => !banned.testBit a).filter
    (encodedLocalOK (List.range n) diff cap p v)

theorem shiftedValidChoices_eq (n : ℕ) (diff : ℕ → ℕ → ℕ) (rules : ℕ → List ShiftRule)
    (ht : ∀ a y : Fin n, translatedSources (rules y) a = [diff a y])
    (cap : ℕ) (choices : MaskPartial ℕ → Vertex → List ℕ) (p : MaskPartial ℕ) (v : Vertex)
    (hp : ∀ w ∈ p.labels,w.2<n) (hchoice : ∀ a ∈ choices p v,a<n) :
    shiftedValidChoices n diff rules cap choices p v =
      encodedValidChoices (List.range n) diff cap choices p v := by
  unfold shiftedValidChoices encodedValidChoices
  rw [List.filter_filter]
  apply List.filter_congr
  intro a ha
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · exact And.left
  · intro h
    refine ⟨h,?_⟩
    apply Bool.eq_false_iff.mpr
    intro ht'
    have hc := localOK_old_constraints diff (List.range n) cap p v a h
    rcases (prelimForbidden_bit n diff rules ht p v a (hchoice a ha) hp).mp ht' with
      ⟨w,hw,he⟩ | ⟨w,hw,he⟩
    · exact hc.1 w hw he
    · exact Bool.eq_false_iff.mp (hc.2 w hw) he

end E34C

namespace E34C

def shiftedActiveChoices (n : ℕ) (diff : ℕ → ℕ → ℕ) (rules : ℕ → List ShiftRule)
    (cap : ℕ) (choices : MaskPartial ℕ → Vertex → List ℕ)
    (p : MaskPartial ℕ) (v : Vertex) (rest : List Vertex) : List ℕ :=
  (shiftedValidChoices n diff rules cap choices p v).filter
    (fun a => shiftedCrossPrune n rules (encodedExtend diff p v a) rest)

theorem shiftedActiveChoices_eq (n : ℕ) (diff : ℕ → ℕ → ℕ) (rules : ℕ → List ShiftRule)
    (ht : ∀ a y : Fin n, translatedSources (rules y) a = [diff a y])
    (cap : ℕ) (choices : MaskPartial ℕ → Vertex → List ℕ) (p : MaskPartial ℕ) (v : Vertex)
    (rest : List Vertex)
    (hp : ∀ w ∈ p.labels,w.2<n) (hchoice : ∀ a ∈ choices p v,a<n) :
    shiftedActiveChoices n diff rules cap choices p v rest =
      encodedActiveChoices (List.range n) diff cap choices p v rest := by
  rw [shiftedActiveChoices, shiftedValidChoices_eq n diff rules ht cap choices p v hp hchoice,
    encodedActiveChoices_eq_filter]
  apply List.filter_congr
  intro a ha
  apply shiftedCrossPrune_eq n diff rules ht
  intro w hw
  change w ∈ (v,a) :: p.labels at hw
  rcases List.mem_cons.mp hw with he | he
  · subst w
    exact hchoice a (List.mem_filter.mp ha).1
  · exact hp w he

end E34C
