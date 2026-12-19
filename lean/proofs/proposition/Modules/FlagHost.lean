import PrunedSearch
import BinaryFlag

namespace E34C

def firstVertex (i : Fin 5) : Vertex :=
  some (0, i+4)

def flagBound (r : ℕ) (v : Vertex) : ℕ :=
  match v with
  | some (i,b) => if i = 0 then if b = 4 then 1 else b.val + 2 else r
  | none => r

theorem firstVertex_bound (i : Fin 5) :
    flagBound 100 (firstVertex i) = i.val + 1 := by
  revert i
  decide

theorem firstVertex_bound' (r : ℕ) (i : Fin 5) :
    flagBound r (firstVertex i) = i.val + 1 := by
  fin_cases i <;> rfl

theorem firstVertex_covers (v : Vertex) :
    (∀ i, v ≠ firstVertex i) → (∀ r, flagBound r v = r) := by
  cases v with
  | none => simp [flagBound]
  | some p =>
    obtain ⟨i,b⟩ := p
    intro hv r
    have hi : i ≠ 0 := by
      intro h
      subst i
      have hb : ∃ j, (some (0,b) : Vertex) = firstVertex j := by
        refine ⟨b+1, ?_⟩
        fin_cases b <;> rfl
      obtain ⟨j,hj⟩ := hb
      exact hv j hj
    simp [flagBound,hi]

theorem host_normalized_flag {B : Type} [AddCommGroup B] (r : ℕ)
    (h : E34CModel.hasCayleyHost (B × Binary r)) :
    ∃ S : Set (B × Binary r), 0 ∉ S ∧ (∀ s ∈ S, -s ∈ S) ∧
      ∃ f : Vertex → B × Binary r,
        f none = 0 ∧ Function.Injective f ∧
        (∀ u v, u ≠ v → (E34CModel.hAdj u v ↔ f u - f v ∈ S)) ∧
        ∀ v, Below (flagBound r v) (f v).2 := by
  obtain ⟨S,hz,hs,f,hzero,hinj,hf⟩ := host_has_normalized_embedding h
  let xs := List.ofFn (fun i : Fin 5 => (f (firstVertex i)).2)
  obtain ⟨e,hefix,he⟩ := normalizeFlagFrom xs 0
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
  · intro v
    by_cases hv : ∃ i, v = firstVertex i
    · obtain ⟨i,rfl⟩ := hv
      rw [firstVertex_bound']
      let j : Fin xs.length := Fin.cast (by simp [xs]) i
      have h' := he j
      change Below (i.val+1) (e (f (firstVertex i)).2)
      simpa only [xs,j,List.get_ofFn,Fin.val_cast,Fin.cast_cast,Fin.cast_eq_self, Nat.zero_add] using h'
    · have hne : ∀ i, v ≠ firstVertex i := fun i h => hv ⟨i,h⟩
      rw [firstVertex_covers v hne r]
      intro i hi
      exact False.elim (Nat.not_le_of_lt i.isLt hi)

instance belowDecidable {r : ℕ} (k : ℕ) (x : Binary r) : Decidable (Below k x) := by
  unfold Below
  infer_instance

def flagChoices {B : Type} [AddCommGroup B] {r : ℕ}
    (all : List (B × Binary r)) (_p : MaskPartial (B × Binary r)) (v : Vertex) :
    List (B × Binary r) :=
  all.filter (fun a => decide (Below (flagBound r v) a.2))

theorem no_host_of_flag_search {B : Type} [AddCommGroup B] {r : ℕ}
    [DecidableEq B] [Fintype B]
    (all : List (B × Binary r)) (hall : ∀ a, a ∈ all) (hnodup : all.Nodup)
    (label : (B × Binary r) → ℕ) (hlabel : Function.Injective label)
    (cap : ℕ)
    (hcap : ∀ d : ℕ, d + 13 ≤ Fintype.card (B × Binary r) → d ≤ cap)
    (hcheck : prunedSearch all label cap (flagChoices all)
      (encodePartial label (centerPartial (B × Binary r))) rootedOrder = false) :
    ¬ E34CModel.hasCayleyHost (B × Binary r) := by
  classical
  intro h
  obtain ⟨S,hz,hs,f,hzero,hinj,hf,hflag⟩ := host_normalized_flag r h
  let SS : Finset (B × Binary r) := S.toFinset
  have hmem (a : B × Binary r) : a ∈ SS ↔ a ∈ S := Set.mem_toFinset
  have hz' : 0 ∉ SS := fun ht => hz ((hmem _).mp ht)
  have hs' : ∀ s ∈ SS, -s ∈ SS := fun s ht => (hmem _).mpr (hs s ((hmem _).mp ht))
  have hf' (u v : Vertex) (hne : u ≠ v) :
      E34CModel.hAdj u v ↔ f u - f v ∈ SS :=
    (hf u v hne).trans (hmem _).symm
  have hd := hcap SS.card (root_degree_bound SS hz' f hzero hinj hf')
  have htrue := rootedSearch_complete all hall hnodup label hlabel cap SS hd hs' f hzero
    hinj hf' (flagChoices all) (by
      intro q hq v hv
      exact List.mem_filter.mpr ⟨hall _, by simpa using hflag v⟩)
  rw [hcheck] at htrue
  contradiction

end E34C
