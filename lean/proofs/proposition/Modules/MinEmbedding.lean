import FlagHost
import EncodedSearch

namespace E34C

def NormalizedEmbedding {A : Type} [AddCommGroup A] (S : Set A) (f : Vertex → A) : Prop :=
  0 ∉ S ∧ (∀ s ∈ S, -s ∈ S) ∧ f none = 0 ∧ Function.Injective f ∧
    ∀ u v, u ≠ v → (E34CModel.hAdj u v ↔ f u - f v ∈ S)

def firstCode {A : Type} (label : A → ℕ) (f : Vertex → A) : ℕ :=
  16777216 * label (f (firstVertex 0)) + 262144 * label (f (firstVertex 1)) +
    4096 * label (f (firstVertex 2)) + 64 * label (f (firstVertex 3)) +
    label (f (firstVertex 4))

theorem normalizedEmbedding_transport {A : Type} [AddCommGroup A]
    (S : Set A) (f : Vertex → A) (h : NormalizedEmbedding S f) (e : A ≃+ A) :
    NormalizedEmbedding (e.symm ⁻¹' S) (e ∘ f) := by
  obtain ⟨hz,hs,hzero,hinj,hf⟩ := h
  refine ⟨by simpa using hz, ?_, ?_, e.injective.comp hinj, ?_⟩
  · intro s hmem
    change e.symm (-s) ∈ S
    rw [map_neg]
    exact hs _ hmem
  · simp [hzero]
  · intro u v huv
    change E34CModel.hAdj u v ↔ e.symm (e (f u) - e (f v)) ∈ S
    simpa only [map_sub, AddEquiv.symm_apply_apply] using hf u v huv

theorem host_minimal {A : Type} [AddCommGroup A] (label : A → ℕ)
    (h : E34CModel.hasCayleyHost A) :
    ∃ S : Set A, ∃ f : Vertex → A, NormalizedEmbedding S f ∧
      ∀ S' f', NormalizedEmbedding S' f' → firstCode label f ≤ firstCode label f' := by
  classical
  obtain ⟨S,hz,hs,f,hzero,hinj,hf⟩ := host_has_normalized_embedding h
  let P : ℕ → Prop := fun n => ∃ S' : Set A, ∃ f' : Vertex → A,
    NormalizedEmbedding S' f' ∧ firstCode label f' = n
  have hp : ∃ n, P n := ⟨firstCode label f,S,f,⟨hz,hs,hzero,hinj,hf⟩,rfl⟩
  obtain ⟨S',f',hf',hcode⟩ := Nat.find_spec hp
  refine ⟨S',f',hf',?_⟩
  intro S'' f'' h
  rw [hcode]
  exact Nat.find_min' hp ⟨S'',f'',h,rfl⟩

theorem firstCode_decrease {A : Type} (label : A → ℕ)
    (hbound : ∀ a, label a < 64) (f g : Vertex → A)
    (j : Fin 5)
    (hprev : ∀ i : Fin 5, i < j → label (f (firstVertex i)) = label (g (firstVertex i)))
    (hdec : label (g (firstVertex j)) < label (f (firstVertex j))) :
    firstCode label g < firstCode label f := by
  have hf0 := hbound (f (firstVertex 0))
  have hf1 := hbound (f (firstVertex 1))
  have hf2 := hbound (f (firstVertex 2))
  have hf3 := hbound (f (firstVertex 3))
  have hf4 := hbound (f (firstVertex 4))
  have hg0 := hbound (g (firstVertex 0))
  have hg1 := hbound (g (firstVertex 1))
  have hg2 := hbound (g (firstVertex 2))
  have hg3 := hbound (g (firstVertex 3))
  have hg4 := hbound (g (firstVertex 4))
  unfold firstCode
  fin_cases j
  · change label (g (firstVertex 0)) < label (f (firstVertex 0)) at hdec
    omega
  · change label (g (firstVertex 1)) < label (f (firstVertex 1)) at hdec
    have h0 := hprev 0 (by decide)
    omega
  · change label (g (firstVertex 2)) < label (f (firstVertex 2)) at hdec
    have h0 := hprev 0 (by decide)
    have h1 := hprev 1 (by decide)
    omega
  · change label (g (firstVertex 3)) < label (f (firstVertex 3)) at hdec
    have h0 := hprev 0 (by decide)
    have h1 := hprev 1 (by decide)
    have h2 := hprev 2 (by decide)
    omega
  · change label (g (firstVertex 4)) < label (f (firstVertex 4)) at hdec
    have h0 := hprev 0 (by decide)
    have h1 := hprev 1 (by decide)
    have h2 := hprev 2 (by decide)
    have h3 := hprev 3 (by decide)
    omega

def firstPosition : Vertex → Option (Fin 5)
  | none => none
  | some (i,b) => if i = 0 then some (b+1) else none

theorem firstPosition_correct (v : Vertex) (j : Fin 5) (h : firstPosition v = some j) :
    firstVertex j = v := by
  revert v j
  decide

def earlierFirst (j : Fin 5) : List Vertex :=
  ((List.finRange 5).filter (fun k => decide (k < j))).map firstVertex

theorem earlierFirst_mem (i j : Fin 5) (h : i < j) :
    firstVertex i ∈ earlierFirst j := by
  apply List.mem_map.mpr
  exact ⟨i,List.mem_filter.mpr ⟨List.mem_finRange i, by simpa using h⟩,rfl⟩

def minAllowed (actions : MaskPartial ℕ → List (ℕ → ℕ))
    (p : MaskPartial ℕ) (v : Vertex) (a : ℕ) : Bool :=
  match firstPosition v with
  | none => true
  | some j =>
    if (earlierFirst j).all (fun w => p.labels.any (fun x => x.1 == w)) then
      (actions p).all fun g =>
        !p.labels.all (fun x => g x.2 == x.2) || decide (a ≤ g a)
    else true

theorem minAllowed_of_witness {A : Type} [AddCommGroup A]
    (label : A → ℕ) (hbound : ∀ a, label a < 64)
    (actions : MaskPartial ℕ → List (ℕ → ℕ))
    (hvalid : ∀ p g, g ∈ actions p → ∃ e : A ≃+ A, ∀ a, g (label a) = label (e a))
    (S : Set A) (f : Vertex → A) (hf : NormalizedEmbedding S f)
    (hmin : ∀ S' f', NormalizedEmbedding S' f' → firstCode label f ≤ firstCode label f')
    (q : Partial A) (hq : Restricts q S f) (v : Vertex) :
    minAllowed actions (encodedState label (encodePartial label q)) v (label (f v)) = true := by
  cases hj : firstPosition v with
  | none => simp [minAllowed,hj]
  | some j =>
    have hv := firstPosition_correct v j hj
    simp only [minAllowed,hj]
    split
    next hprev =>
      apply List.all_eq_true.mpr
      intro g hg
      have ⟨e,he⟩ := hvalid _ g hg
      by_cases hfix : (encodedState label (encodePartial label q)).labels.all
          (fun x => g x.2 == x.2) = true
      · have hprefix (i : Fin 5) (hi : i < j) :
            label (f (firstVertex i)) = label ((e ∘ f) (firstVertex i)) := by
          have hp := List.all_eq_true.mp hprev _ (earlierFirst_mem i j hi)
          obtain ⟨w,hw,hwe⟩ := List.any_eq_true.mp hp
          obtain ⟨⟨u,a⟩,hu,ha⟩ := List.mem_map.mp hw
          have heq : u = firstVertex i := by
            have hh := congrArg Prod.fst ha
            exact hh.trans (beq_iff_eq.mp hwe)
          have hfa := hq.1 u a hu
          have hh := List.all_eq_true.mp hfix w hw
          rw [← ha] at hh
          simp only [beq_iff_eq] at hh
          rw [hfa,heq,he] at hh
          exact hh.symm
        have hn : ¬g (label (f v)) < label (f v) := by
          intro hd
          apply Nat.not_lt_of_ge (hmin _ _ (normalizedEmbedding_transport S f hf e))
          apply firstCode_decrease label hbound f (e ∘ f) j hprefix
          rw [hv]
          simpa [he] using hd
        simp [hfix, Nat.le_of_not_gt hn]
      · simp [Bool.eq_false_iff.mpr hfix]
    next => rfl

end E34C

namespace E34C

def minChoices {A : Type} (all : List A) (label : A → ℕ)
    (actions : MaskPartial ℕ → List (ℕ → ℕ))
    (p : MaskPartial A) (v : Vertex) : List A :=
  all.filter fun a => minAllowed actions (encodedState label p) v (label a)

def encodedMinChoices (all : List ℕ)
    (actions : MaskPartial ℕ → List (ℕ → ℕ))
    (p : MaskPartial ℕ) (v : Vertex) : List ℕ :=
  all.filter fun a => minAllowed actions p v a

theorem encodedMinChoices_eq {A : Type} (all : List A) (label : A → ℕ)
    (actions : MaskPartial ℕ → List (ℕ → ℕ)) (p : MaskPartial A) (v : Vertex) :
    encodedMinChoices (all.map label) actions (encodedState label p) v =
      (minChoices all label actions p v).map label := by
  simp [encodedMinChoices,minChoices,List.filter_map,Function.comp_def]

theorem no_host_of_min_search {A : Type} [AddCommGroup A] [DecidableEq A] [Fintype A]
    (all : List A) (hall : ∀ a, a ∈ all) (hnodup : all.Nodup)
    (label : A → ℕ) (hlabel : Function.Injective label) (hbound : ∀ a, label a < 64)
    (diff : ℕ → ℕ → ℕ) (hdiff : ∀ a b : A, diff (label a) (label b) = label (a-b))
    (actions : MaskPartial ℕ → List (ℕ → ℕ))
    (hvalid : ∀ p g, g ∈ actions p → ∃ e : A ≃+ A, ∀ a, g (label a) = label (e a))
    (cap : ℕ)
    (hcap : ∀ d : ℕ, 16*d ≤ 48+(Fintype.card A-16)*d →
      d+13 ≤ Fintype.card A → d ≤ cap)
    (hcheck : encodedSearch (all.map label) diff cap
      (encodedMinChoices (all.map label) actions)
      (encodedState label (encodePartial label (centerPartial A))) rootedOrder = false) :
    ¬ E34CModel.hasCayleyHost A := by
  classical
  intro h
  obtain ⟨S,f,hf,hmin⟩ := host_minimal label h
  obtain ⟨hz,hs,hzero,hinj,hf'⟩ := hf
  let SS : Finset A := S.toFinset
  have hmem (a : A) : a ∈ SS ↔ a ∈ S := Set.mem_toFinset
  have hz' : 0 ∉ SS := fun ht => hz ((hmem _).mp ht)
  have hs' : ∀ s ∈ SS, -s ∈ SS := fun s ht => (hmem _).mpr (hs s ((hmem _).mp ht))
  have he (u v : Vertex) (hne : u ≠ v) :
      E34CModel.hAdj u v ↔ f u - f v ∈ SS :=
    (hf' u v hne).trans (hmem _).symm
  have hd := hcap SS.card (degree_bound SS hz' f hinj he)
    (root_degree_bound SS hz' f hzero hinj he)
  have htrue := rootedSearch_complete all hall hnodup label hlabel cap SS hd hs' f hzero
    hinj he (minChoices all label actions) (by
      intro q hq v hv
      have hrestrict : Restricts q S f := by
        refine ⟨hq.1,?_ ,?_⟩
        · intro a ha
          exact (hmem _).mp (hq.2.1 a ha)
        · intro a ha ht
          exact hq.2.2 a ha ((hmem _).mpr ht)
      exact List.mem_filter.mpr ⟨hall _,
        minAllowed_of_witness label hbound actions hvalid S f ⟨hz,hs,hzero,hinj,hf'⟩ hmin q hrestrict v⟩)
  rw [encodedSearch_eq label hlabel diff hdiff all cap (minChoices all label actions)
    (encodedMinChoices (all.map label) actions) (encodedMinChoices_eq all label actions)] at hcheck
  rw [htrue] at hcheck
  contradiction

end E34C
