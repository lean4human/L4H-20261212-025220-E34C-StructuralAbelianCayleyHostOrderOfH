import Prune

namespace E34C

def maskCount {A : Type} (all : List A) (label : A → ℕ) (bits : ℕ) : ℕ :=
  (all.filter (fun a => bits.testBit (label a))).length

def prunedSearch {A : Type} [AddCommGroup A] [DecidableEq A]
    (all : List A) (label : A → ℕ) (cap : ℕ)
    (choices : MaskPartial A → Vertex → List A) (p : MaskPartial A) :
    List Vertex → Bool
  | [] => true
  | v :: vs =>
    crossPrune all label p (v::vs) &&
    (choices p v).any fun a =>
      !p.labels.any (fun x => x.2 == a) &&
      (let p' := extendMask label p v a
       goodMask p' && decide (maskCount all label p'.positive ≤ cap) &&
          prunedSearch all label cap choices p' vs)

theorem maskCount_le {A : Type} [AddCommGroup A] [DecidableEq A]
    (all : List A) (hnodup : all.Nodup) (label : A → ℕ) (hlabel : Function.Injective label)
    (p : Partial A) (S : Finset A) (f : Vertex → A) (hp : Restricts p (↑S : Set A) f) :
    maskCount all label (encodePartial label p).positive ≤ S.card := by
  let selected := all.filter fun a => (maskOf label p.positive).testBit (label a)
  have hsub : selected.toFinset ⊆ S := by
    intro a ha
    have ha' := (List.mem_filter.mp (List.mem_toFinset.mp ha)).2
    obtain ⟨b,hb,heq⟩ := (maskOf_testBit _ _ _).mp ha'
    have hba := hlabel heq
    exact hba ▸ hp.2.1 b hb
  have h := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (hnodup.filter _)] at h
  exact h

theorem prunedSearch_complete {A : Type} [AddCommGroup A] [DecidableEq A]
    (all : List A) (hall : ∀ a, a ∈ all) (hnodup : all.Nodup)
    (label : A → ℕ) (hlabel : Function.Injective label)
    (cap : ℕ) (S : Finset A) (hcap : S.card ≤ cap)
    (hs : ∀ x ∈ S, -x ∈ S) (f : Vertex → A) (hzero : f none = 0)
    (hinj : Function.Injective f)
    (hf : ∀ u v, u ≠ v → (E34CModel.hAdj u v ↔ f u - f v ∈ S))
    (choices : MaskPartial A → Vertex → List A)
    (vs : List Vertex) (p : Partial A)
    (hp : Restricts p (↑S : Set A) f) (hvs : vs.Nodup) (hnone : none ∉ vs)
    (hdisj : ∀ v ∈ vs, ∀ w b, (w,b) ∈ p.labels → v ≠ w)
    (hchoices : ∀ q : Partial A, Restricts q (↑S : Set A) f →
      ∀ v, (∀ w b, (w,b) ∈ q.labels → v ≠ w) → f v ∈ choices (encodePartial label q) v) :
    prunedSearch all label cap choices (encodePartial label p) vs = true := by
  induction vs generalizing p with
  | nil => rfl
  | cons v vs ih =>
    have hv : ∀ w b, (w,b) ∈ p.labels → v ≠ w :=
      hdisj v (by simp)
    have hprune := crossPrune_complete all hall label hlabel p (↑S : Set A) f hzero hinj hf
      (v::vs) hvs hp hdisj hnone
    have hnext := extend_restricts (↑S : Set A) hs f hf p hp v hv
    have hcount := (maskCount_le all hnodup label hlabel _ S f hnext).trans hcap
    have hfresh : fresh p (f v) = true := by
      simp only [fresh, Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
      intro x hx
      obtain ⟨w,b⟩ := x
      simp only
      intro h
      exact hv w b hx (hinj ((hp.1 w b hx).symm.trans h).symm)
    simp only [prunedSearch, hprune, Bool.true_and, List.any_eq_true]
    refine ⟨f v, hchoices p hp v hv, ?_⟩
    rw [encode_extend]
    change fresh p (f v) && (goodMask (encodePartial label (extend p v (f v))) &&
      decide (maskCount all label (encodePartial label (extend p v (f v))).positive ≤ cap) &&
      prunedSearch all label cap choices (encodePartial label (extend p v (f v))) vs) = true
    simp only [hfresh, goodMask_of_restricts label hlabel _ _ _ hnext, hcount,
      decide_true, Bool.true_and]
    apply ih _ hnext (List.nodup_cons.mp hvs).2
      (fun h => hnone (List.mem_cons_of_mem v h))
    intro w hw w' b hb
    change (w',b) ∈ (v,f v) :: p.labels at hb
    rcases List.mem_cons.mp hb with h | h
    · cases h
      exact fun he => (List.nodup_cons.mp hvs).1 (he ▸ hw)
    · exact hdisj w (by simp [hw]) w' b h

def centerPartial (A : Type) [AddCommGroup A] : Partial A := ⟨[(none,0)],[],[]⟩

def rootedOrder : List Vertex :=
  [some (0,4), some (0,0), some (0,1), some (0,2), some (0,3),
   some (1,4), some (1,0), some (1,1), some (1,2), some (1,3),
   some (2,4), some (2,0), some (2,1), some (2,2), some (2,3)]

theorem rootedOrder_nodup : rootedOrder.Nodup := by decide
theorem rootedOrder_none : none ∉ rootedOrder := by decide

theorem rootedSearch_complete {A : Type} [AddCommGroup A] [DecidableEq A]
    (all : List A) (hall : ∀ a, a ∈ all) (hnodup : all.Nodup)
    (label : A → ℕ) (hlabel : Function.Injective label)
    (cap : ℕ) (S : Finset A) (hcap : S.card ≤ cap)
    (hs : ∀ x ∈ S, -x ∈ S) (f : Vertex → A) (hzero : f none = 0)
    (hinj : Function.Injective f)
    (hf : ∀ u v, u ≠ v → (E34CModel.hAdj u v ↔ f u - f v ∈ S))
    (choices : MaskPartial A → Vertex → List A)
    (hchoices : ∀ q : Partial A, Restricts q (↑S : Set A) f →
      ∀ v, (∀ w b, (w,b) ∈ q.labels → v ≠ w) → f v ∈ choices (encodePartial label q) v) :
    prunedSearch all label cap choices (encodePartial label (centerPartial A)) rootedOrder = true := by
  apply prunedSearch_complete all hall hnodup label hlabel cap S hcap hs f hzero hinj hf
    choices rootedOrder (centerPartial A) ?_ rootedOrder_nodup rootedOrder_none ?_ hchoices
  · simp [Restricts, centerPartial, hzero]
  · intro v hv w b hw
    simp only [centerPartial, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hw
    rw [hw.1]
    exact fun h => rootedOrder_none (h ▸ hv)

end E34C
