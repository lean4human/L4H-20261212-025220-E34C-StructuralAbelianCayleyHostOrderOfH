import EncodedSplit

namespace E34C

structure ShiftRule where
  down : Bool
  amount : ℕ
  sourceMask : ℕ

def ShiftRule.apply (r : ShiftRule) (m : ℕ) : ℕ :=
  if r.down then (m &&& r.sourceMask) >>> r.amount
  else (m &&& r.sourceMask) <<< r.amount

def ShiftRule.source (r : ShiftRule) (target : ℕ) : Option ℕ :=
  if r.down then
    let s := target + r.amount
    if r.sourceMask.testBit s then some s else none
  else
    if r.amount ≤ target then
      let s := target - r.amount
      if r.sourceMask.testBit s then some s else none
    else none

theorem ShiftRule.apply_bit (r : ShiftRule) (m a : ℕ) :
    (r.apply m).testBit a = ((r.source a).isSome && m.testBit ((r.source a).getD 0)) := by
  unfold ShiftRule.apply ShiftRule.source
  cases h : r.down
  · simp only [Bool.false_eq_true,ite_false,Nat.testBit_shiftLeft,Nat.testBit_and]
    by_cases hle : r.amount≤a
    · simp only [hle,decide_true,Bool.true_and,ite_true]
      cases hb : r.sourceMask.testBit (a-r.amount) <;> simp
    · simp [hle]
  · simp only [ite_true,Nat.testBit_shiftRight,Nat.testBit_and]
    cases hb : r.sourceMask.testBit (a+r.amount) <;> simp [Nat.add_comm,hb]

def translateRules (rules : List ShiftRule) (m : ℕ) : ℕ :=
  rules.foldr (fun r out => r.apply m ||| out) 0

def translatedSources (rules : List ShiftRule) (a : ℕ) : List ℕ :=
  rules.filterMap fun r => r.source a

theorem translateRules_bit (rules : List ShiftRule) (m a : ℕ) :
    (translateRules rules m).testBit a = (translatedSources rules a).any (fun x => m.testBit x) := by
  induction rules with
  | nil => simp [translateRules,translatedSources]
  | cons r rs ih =>
    simp only [translateRules,List.foldr_cons,Nat.testBit_or]
    change ((r.apply m).testBit a || (translateRules rs m).testBit a) = _
    rw [ih,ShiftRule.apply_bit]
    unfold translatedSources
    simp only [List.filterMap_cons]
    cases h : r.source a <;> simp

def shiftTranslate (rules : ℕ → List ShiftRule) (y m : ℕ) : ℕ :=
  translateRules (rules y) m

theorem shiftTranslate_bit (n : ℕ) (diff : ℕ → ℕ → ℕ)
    (rules : ℕ → List ShiftRule) (h : ∀ a y : Fin n, translatedSources (rules y) a = [diff a y])
    (y m a : ℕ) (hy : y<n) (ha : a<n) :
    (shiftTranslate rules y m).testBit a = m.testBit (diff a y) := by
  rw [shiftTranslate,translateRules_bit,h ⟨a,ha⟩ ⟨y,hy⟩]
  simp

def usedBits (p : MaskPartial ℕ) : ℕ :=
  maskOf id (p.labels.map Prod.snd)

theorem usedBits_bit (p : MaskPartial ℕ) (a : ℕ) :
    (usedBits p).testBit a = true ↔ ∃ w ∈ p.labels, w.2 = a := by
  rw [usedBits,maskOf_testBit]
  simp only [List.mem_map,id_eq]
  constructor
  · rintro ⟨b,⟨w,hw,rfl⟩,h⟩
    exact ⟨w,hw,h⟩
  · rintro ⟨w,hw,h⟩
    exact ⟨w.2,⟨w,hw,rfl⟩,h⟩

def shiftedCrossForbidden (rules : ℕ → List ShiftRule) (p : MaskPartial ℕ) : ℕ :=
  p.labels.foldr
    (fun w m => if w.1 = none then m else shiftTranslate rules w.2 p.positive ||| m)
    (usedBits p)

theorem shiftedCrossForbidden_bit (n : ℕ) (diff : ℕ → ℕ → ℕ)
    (rules : ℕ → List ShiftRule) (ht : ∀ a y : Fin n, translatedSources (rules y) a = [diff a y])
    (p : MaskPartial ℕ) (a : ℕ) (ha:a<n) (hp : ∀ w ∈ p.labels, w.2<n) :
    (shiftedCrossForbidden rules p).testBit a = true ↔
      (∃ w ∈ p.labels, w.2=a) ∨
      ∃ w ∈ p.labels, w.1≠none ∧ p.positive.testBit (diff a w.2)=true := by
  unfold shiftedCrossForbidden
  have hfold (l : List (Vertex × ℕ)) (hl : ∀ w ∈ l, w.2<n) :
      (l.foldr (fun w m => if w.1=none then m else shiftTranslate rules w.2 p.positive ||| m)
        (usedBits p)).testBit a = true ↔
      (usedBits p).testBit a=true ∨
        ∃ w ∈ l, w.1≠none ∧ p.positive.testBit (diff a w.2)=true := by
    induction l with
    | nil => simp
    | cons w l ih =>
      have hw := hl w (by simp)
      have hl' : ∀ w∈l,w.2<n := fun w h => hl w (by simp [h])
      simp only [List.foldr_cons,List.mem_cons]
      by_cases he : w.1 = none
      · simp [he,ih hl']
      · rw [ite_eq_right he,Nat.testBit_or,Bool.or_eq_true,
          shiftTranslate_bit n diff rules ht w.2 p.positive a hw ha,ih hl']
        constructor
        · rintro (h | h | ⟨x,hx,hne,hb⟩)
          · exact Or.inr ⟨w,Or.inl rfl,he,h⟩
          · exact Or.inl h
          · exact Or.inr ⟨x,Or.inr hx,hne,hb⟩
        · rintro (h | ⟨x,hx,hne,hb⟩)
          · exact Or.inr (Or.inl h)
          · rcases hx with rfl|hx
            · exact Or.inl hb
            · exact Or.inr (Or.inr ⟨x,hx,hne,hb⟩)
  rw [hfold p.labels hp,usedBits_bit]

def shiftedCrossAvailable (n : ℕ) (rules : ℕ → List ShiftRule) (p : MaskPartial ℕ) : List ℕ :=
  let forbidden := shiftedCrossForbidden rules p
  (List.range n).filter fun a => !forbidden.testBit a

theorem shiftedCrossAvailable_eq (n : ℕ) (diff : ℕ → ℕ → ℕ)
    (rules : ℕ → List ShiftRule) (ht : ∀ a y : Fin n, translatedSources (rules y) a = [diff a y])
    (p : MaskPartial ℕ) (hp : ∀ w ∈ p.labels, w.2<n) :
    shiftedCrossAvailable n rules p = encodedCrossAvailable (List.range n) diff p := by
  unfold shiftedCrossAvailable encodedCrossAvailable
  apply List.filter_congr
  intro a ha
  have han := List.mem_range.mp ha
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', Bool.and_eq_true,List.any_eq_false, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq]
  have hbit := shiftedCrossForbidden_bit n diff rules ht p a han hp
  constructor
  · intro hf
    refine ⟨?_, ?_⟩
    · intro w hw heq
      exact Bool.eq_false_iff.mp hf (hbit.mpr (Or.inl ⟨w,hw,heq⟩))
    · intro w hw
      by_cases h : w.1=none
      · exact Or.inl h
      · right
        apply Bool.eq_false_iff.mpr
        intro heq
        exact Bool.eq_false_iff.mp hf (hbit.mpr (Or.inr ⟨w,hw,h,heq⟩))
  · rintro ⟨h1,h2⟩
    apply Bool.eq_false_iff.mpr
    intro ht
    rcases hbit.mp ht with ⟨w,hw,he⟩ | ⟨w,hw,hn,he⟩
    · exact h1 w hw he
    · rcases h2 w hw with h | h
      · exact hn h
      · exact Bool.eq_false_iff.mp h he

def shiftedCrossPrune (n : ℕ) (rules : ℕ → List ShiftRule) (p : MaskPartial ℕ)
    (rest : List Vertex) : Bool :=
  let future := crossFuture p rest
  let avail := shiftedCrossAvailable n rules p
  decide (future.length ≤ avail.length) &&
    decide ((future.filter fun v => !decide (E34CModel.hAdj v none)).length ≤
      (avail.filter fun a => !p.positive.testBit a).length)

theorem shiftedCrossPrune_eq (n : ℕ) (diff : ℕ → ℕ → ℕ)
    (rules : ℕ → List ShiftRule) (ht : ∀ a y : Fin n, translatedSources (rules y) a = [diff a y])
    (p : MaskPartial ℕ) (rest : List Vertex) (hp : ∀ w ∈ p.labels,w.2<n) :
    shiftedCrossPrune n rules p rest = encodedCrossPrune (List.range n) diff p rest := by
  simp [shiftedCrossPrune,encodedCrossPrune,shiftedCrossAvailable_eq n diff rules ht p hp]

end E34C
