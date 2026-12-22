import ExactFlag

namespace E34C

theorem host_normalized_exact_flag {B : Type} [AddCommGroup B] (r : ℕ)
    (allV : List (Binary r)) (hallV : ∀ a, a ∈ allV)
    (h : E34CModel.hasCayleyHost (B × Binary r)) :
    ∃ S : Set (B × Binary r), 0 ∉ S ∧ (∀ s ∈ S, -s ∈ S) ∧
      ∃ f : Vertex → B × Binary r,
        f none = 0 ∧ Function.Injective f ∧
        (∀ u v, u ≠ v → (E34CModel.hAdj u v ↔ f u - f v ∈ S)) ∧
        List.ofFn (fun i : Fin 5 => (f (firstVertex i)).2) ∈ canonicalVectors allV 0 5 := by
  obtain ⟨S,hz,hs,f,hzero,hinj,hf⟩ := host_has_normalized_embedding h
  let xs := List.ofFn (fun i : Fin 5 => (f (firstVertex i)).2)
  obtain ⟨e,hefix,he⟩ := normalizeExactFlagFrom allV hallV xs 0
  let E : (B × Binary r) ≃+ (B × Binary r) := (AddEquiv.refl B).prodCongr e
  let S' : Set (B × Binary r) := E.symm ⁻¹' S
  let f' : Vertex → B × Binary r := E ∘ f
  refine ⟨S', ?_, ?_, f', ?_, E.injective.comp hinj, ?_, ?_⟩
  · simpa [S'] using hz
  · intro s hmem
    change E.symm (-s) ∈ S
    rw [map_neg]
    exact hs _ hmem
  · simp [f',hzero]
  · intro u v huv
    change E34CModel.hAdj u v ↔ E.symm (E (f u) - E (f v)) ∈ S
    simpa only [map_sub, AddEquiv.symm_apply_apply] using hf u v huv
  · have heq : List.ofFn (fun i : Fin 5 => (f' (firstVertex i)).2) = xs.map e := by
      change List.ofFn (fun i : Fin 5 => e (f (firstVertex i)).2) =
        (List.ofFn (fun i : Fin 5 => (f (firstVertex i)).2)).map e
      rw [List.map_ofFn]
      rfl
    rw [heq]
    simpa [xs] using he

def tupleChoices {B : Type} [AddCommGroup B] [DecidableEq B] {r : ℕ}
    (all : List (B × Binary r)) (xs : List (Binary r))
    (_p : MaskPartial (B × Binary r)) (v : Vertex) : List (B × Binary r) :=
  match v with
  | some (i,b) => if i = 0 then
      all.filter fun a => xs[(b.val+1) % 5]? == some a.2
    else all
  | none => all

-- The first lobe is listed in subdivision, outer, shared-edge order.
theorem tupleChoices_mem {B : Type} [AddCommGroup B] [DecidableEq B] {r : ℕ}
    (all : List (B × Binary r)) (hall : ∀ a, a ∈ all)
    (f : Vertex → B × Binary r) (p : MaskPartial (B × Binary r)) (v : Vertex) :
    f v ∈ tupleChoices all (List.ofFn (fun i : Fin 5 => (f (firstVertex i)).2)) p v := by
  cases v with
  | none => exact hall _
  | some ij =>
    obtain ⟨i,b⟩ := ij
    by_cases h : i = 0
    · subst i
      fin_cases b <;> simp [tupleChoices,firstVertex,hall]
    · simp [tupleChoices,h,hall]

theorem no_host_of_exact_flag_search {B : Type} [AddCommGroup B] {r : ℕ}
    [DecidableEq B] [Fintype B]
    (all : List (B × Binary r)) (hall : ∀ a, a ∈ all) (hnodup : all.Nodup)
    (allV : List (Binary r)) (hallV : ∀ a, a ∈ allV)
    (label : (B × Binary r) → ℕ) (hlabel : Function.Injective label)
    (cap : ℕ)
    (hcap : ∀ d : ℕ, d + 13 ≤ Fintype.card (B × Binary r) → d ≤ cap)
    (hcheck : (canonicalVectors allV 0 5).any (fun xs =>
      prunedSearch all label cap (tupleChoices all xs)
        (encodePartial label (centerPartial (B × Binary r))) rootedOrder) = false) :
    ¬ E34CModel.hasCayleyHost (B × Binary r) := by
  classical
  intro h
  obtain ⟨S,hz,hs,f,hzero,hinj,hf,hflag⟩ := host_normalized_exact_flag r allV hallV h
  let SS : Finset (B × Binary r) := S.toFinset
  have hmem (a : B × Binary r) : a ∈ SS ↔ a ∈ S := Set.mem_toFinset
  have hz' : 0 ∉ SS := fun ht => hz ((hmem _).mp ht)
  have hs' : ∀ s ∈ SS, -s ∈ SS := fun s ht => (hmem _).mpr (hs s ((hmem _).mp ht))
  have hf' (u v : Vertex) (hne : u ≠ v) :
      E34CModel.hAdj u v ↔ f u - f v ∈ SS :=
    (hf u v hne).trans (hmem _).symm
  have hd := hcap SS.card (root_degree_bound SS hz' f hzero hinj hf')
  have htrue := rootedSearch_complete all hall hnodup label hlabel cap SS hd hs' f hzero
    hinj hf' _ (by intro q hq v hv; exact tupleChoices_mem all hall f _ v)
  have hfalse := List.any_eq_false.mp hcheck _ hflag
  rw [htrue] at hfalse
  contradiction

end E34C
