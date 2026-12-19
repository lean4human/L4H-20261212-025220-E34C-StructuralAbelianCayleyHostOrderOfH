import SortLobes
import MinEmbedding

namespace E34C

theorem precomposeEmbedding {A : Type} [AddCommGroup A]
    (S : Set A) (f : Vertex → A) (hf : NormalizedEmbedding S f)
    (e : Vertex ≃ Vertex) (e0 : e none = none)
    (he : ∀ u v, E34CModel.hAdj (e u) (e v) ↔ E34CModel.hAdj u v) :
    NormalizedEmbedding S (f ∘ e) := by
  obtain ⟨hz,hs,hzero,hinj,hf⟩ := hf
  refine ⟨hz,hs,by simp [e0,hzero],hinj.comp e.injective,?_⟩
  intro u v huv
  exact (he u v).symm.trans (hf (e u) (e v) (fun h => huv (e.injective h)))

theorem first_sorted {A : Type} [AddCommGroup A]
    (label : A → ℕ) (hlabel : Function.Injective label) (hbound : ∀ a, label a<64)
    (S : Set A) (f : Vertex → A) (hf : NormalizedEmbedding S f)
    (hmin : ∀ S' f', NormalizedEmbedding S' f' → firstCode label f ≤ firstCode label f') :
    (label (f (some (0,0))) < label (f (some (0,1)))) ∧
    (label (f (some (0,2))) < label (f (some (0,3)))) := by
  have hn (u v : Vertex) (h : u ≠ v) : label (f u) ≠ label (f v) :=
    fun he => h (hf.2.2.2.1 (hlabel he))
  constructor
  · by_contra ht
    have hne := hn (some (0,0)) (some (0,1)) (by decide)
    have hlt : label (f (some (0,1))) < label (f (some (0,0))) := by omega
    let e := reorderRoles (fun i => i == 0) (fun _ => false)
    have hnew := precomposeEmbedding S f hf e rfl (reorderRoles_adj _ _)
    apply Nat.not_lt_of_ge (hmin _ _ hnew)
    apply firstCode_decrease label hbound f (f ∘ e) 1
    · intro i hi
      have h : ∀ i : Fin 5, i<1 → e (firstVertex i) = firstVertex i := by decide
      simp [h i hi]
    · exact hlt
  · by_contra ht
    have hne := hn (some (0,2)) (some (0,3)) (by decide)
    have hlt : label (f (some (0,3))) < label (f (some (0,2))) := by omega
    let e := reorderRoles (fun _ => false) (fun i => i == 0)
    have hnew := precomposeEmbedding S f hf e rfl (reorderRoles_adj _ _)
    apply Nat.not_lt_of_ge (hmin _ _ hnew)
    apply firstCode_decrease label hbound f (f ∘ e) 3
    · intro i hi
      have h : ∀ i : Fin 5, i<3 → e (firstVertex i) = firstVertex i := by decide
      simp [h i hi]
    · exact hlt

theorem host_minimal_sorted {A : Type} [AddCommGroup A]
    (label : A → ℕ) (hlabel : Function.Injective label) (hbound : ∀ a, label a<64)
    (h : E34CModel.hasCayleyHost A) :
    ∃ S : Set A, ∃ f : Vertex → A, NormalizedEmbedding S f ∧ SortedLobes label f ∧
      ∀ S' f', NormalizedEmbedding S' f' → firstCode label f ≤ firstCode label f' := by
  obtain ⟨S,f,hf,hmin⟩ := host_minimal label h
  obtain ⟨houter,hshared⟩ := first_sorted label hlabel hbound S f hf hmin
  obtain ⟨e,he,e0,eroot,hsort,hfirst⟩ := sorted_lobes label hlabel f hf.2.2.2.1
  refine ⟨S,f∘e,precomposeEmbedding S f hf e e0 he,hsort,?_⟩
  intro S' f' h'
  have hc : firstCode label (f∘e) = firstCode label f := by
    have heq (i : Fin 5) : e (firstVertex i) = firstVertex i := hfirst houter hshared _
    simp [firstCode,heq]
  rw [hc]
  exact hmin S' f' h'

def orderedAllowed (p : MaskPartial ℕ) (v : Vertex) (a : ℕ) : Bool :=
  match earlierPartner v with
  | none => true
  | some w => p.labels.all fun q => q.1 != w || decide (q.2 < a)

def encodedSortedMinChoices (all : List ℕ)
    (actions : MaskPartial ℕ → List (ℕ → ℕ)) (p : MaskPartial ℕ) (v : Vertex) : List ℕ :=
  all.filter fun a => minAllowed actions p v a && orderedAllowed p v a

def sortedMinChoices {A : Type} (all : List A) (label : A → ℕ)
    (actions : MaskPartial ℕ → List (ℕ → ℕ)) (p : MaskPartial A) (v : Vertex) : List A :=
  all.filter fun a =>
    minAllowed actions (encodedState label p) v (label a) &&
    orderedAllowed (encodedState label p) v (label a)

theorem encodedSortedMinChoices_eq {A : Type} (all : List A) (label : A → ℕ)
    (actions : MaskPartial ℕ → List (ℕ → ℕ)) (p : MaskPartial A) (v : Vertex) :
    encodedSortedMinChoices (all.map label) actions (encodedState label p) v =
      (sortedMinChoices all label actions p v).map label := by
  simp [encodedSortedMinChoices,sortedMinChoices,List.filter_map,Function.comp_def]

theorem orderedAllowed_of_witness {A : Type} [AddCommGroup A]
    (label : A → ℕ) (S : Set A) (f : Vertex → A) (hs : SortedLobes label f)
    (q : Partial A) (hq : Restricts q S f) (v : Vertex) :
    orderedAllowed (encodedState label (encodePartial label q)) v (label (f v)) = true := by
  cases h : earlierPartner v with
  | none => simp [orderedAllowed,h]
  | some w =>
    simp only [orderedAllowed,h,encodedState,encodePartial,List.all_map,Function.comp_def,List.all_eq_true]
    intro x hx
    obtain ⟨u,b⟩ := x
    by_cases hu : u = w
    · subst u
      have heq := hq.1 w b hx
      simp [heq,partner_order label f hs v w h]
    · simp [hu]

theorem no_host_of_sorted_min_search {A : Type} [AddCommGroup A] [DecidableEq A] [Fintype A]
    (all : List A) (hall : ∀ a, a ∈ all) (hnodup : all.Nodup)
    (label : A → ℕ) (hlabel : Function.Injective label) (hbound : ∀ a, label a < 64)
    (diff : ℕ → ℕ → ℕ) (hdiff : ∀ a b : A, diff (label a) (label b) = label (a-b))
    (actions : MaskPartial ℕ → List (ℕ → ℕ))
    (hvalid : ∀ p g, g ∈ actions p → ∃ e : A ≃+ A, ∀ a, g (label a) = label (e a))
    (cap : ℕ)
    (hcap : ∀ d : ℕ, 16*d ≤ 48+(Fintype.card A-16)*d →
      d+13 ≤ Fintype.card A → d ≤ cap)
    (hcheck : encodedSearch (all.map label) diff cap
      (encodedSortedMinChoices (all.map label) actions)
      (encodedState label (encodePartial label (centerPartial A))) rootedOrder = false) :
    ¬ E34CModel.hasCayleyHost A := by
  classical
  intro h
  obtain ⟨S,f,hf,hsort,hmin⟩ := host_minimal_sorted label hlabel hbound h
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
    hinj he (sortedMinChoices all label actions) (by
      intro q hq v hv
      have hrestrict : Restricts q S f := by
        refine ⟨hq.1,?_ ,?_⟩
        · intro a ha
          exact (hmem _).mp (hq.2.1 a ha)
        · intro a ha ht
          exact hq.2.2 a ha ((hmem _).mpr ht)
      have hmin' := minAllowed_of_witness label hbound actions hvalid S f ⟨hz,hs,hzero,hinj,hf'⟩ hmin q hrestrict v
      have hsort' := orderedAllowed_of_witness label S f hsort q hrestrict v
      exact List.mem_filter.mpr ⟨hall _,by simp [hmin',hsort']⟩)
  rw [encodedSearch_eq label hlabel diff hdiff all cap (sortedMinChoices all label actions)
    (encodedSortedMinChoices (all.map label) actions) (encodedSortedMinChoices_eq all label actions)] at hcheck
  rw [htrue] at hcheck
  contradiction

end E34C
