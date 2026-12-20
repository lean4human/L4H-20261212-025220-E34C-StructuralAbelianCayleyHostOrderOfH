import FastCount

namespace E34C

inductive SearchTree where
  | node : List (ℕ × SearchTree) → SearchTree
  | hole : ℕ → SearchTree

deriving instance DecidableEq for MaskPartial

abbrev Boundary := MaskPartial ℕ × List Vertex

/-- A hole is checked against a previously established finite subproblem.
    Every branching node is certified by the exact active-choice computation. -/
def checkTree (n : ℕ) (diff : ℕ → ℕ → ℕ) (rules : ℕ → List ShiftRule)
    (cap : ℕ) (choices : MaskPartial ℕ → Vertex → List ℕ)
    (boundary : List Boundary) : ℕ → MaskPartial ℕ → List Vertex → SearchTree → Bool
  | 0, _, _, _ => false
  | _+1, p, rest, .hole k =>
    match boundary[k]? with
    | none => false
    | some (q,rs) => decide (p=q ∧ rest=rs)
  | fuel+1, p, v::w::ws, .node children =>
    p.labels.all (fun x => decide (x.2<n)) &&
    (fastActiveChoices n diff rules cap choices p v (w::ws) == children.map Prod.fst) &&
    children.all (fun c =>
      checkTree n diff rules cap choices boundary fuel (encodedExtend diff p v c.1) (w::ws) c.2)
  | _+1, _, _, .node _ => false

theorem checkTree_sound (n : ℕ) (diff : ℕ → ℕ → ℕ) (rules : ℕ → List ShiftRule)
    (ht : ∀ a y : Fin n, translatedSources (rules y) a = [diff a y])
    (cap : ℕ) (choices : MaskPartial ℕ → Vertex → List ℕ)
    (hchoices : ∀ p v a, a ∈ choices p v → a<n)
    (boundary : List Boundary)
    (hboundary : ∀ b ∈ boundary, encodedSearch (List.range n) diff cap choices b.1 b.2 = false)
    (fuel : ℕ) (p : MaskPartial ℕ) (rest : List Vertex) (t : SearchTree)
    (h : checkTree n diff rules cap choices boundary fuel p rest t = true) :
    encodedSearch (List.range n) diff cap choices p rest = false := by
  induction fuel generalizing p rest t with
  | zero => simp [checkTree] at h
  | succ fuel ih =>
    cases t with
    | hole k =>
      cases hq : boundary[k]? with
      | none => simp [checkTree,hq] at h
      | some q =>
        obtain ⟨q,rs⟩ := q
        cases rs with
        | nil =>
          simp only [checkTree,hq,decide_eq_true_eq] at h
          obtain ⟨rfl,rfl⟩ := h
          exact hboundary _ (List.mem_of_getElem? hq)
        | cons w ws =>
          simp only [checkTree,hq,decide_eq_true_eq] at h
          obtain ⟨rfl,rfl⟩ := h
          exact hboundary _ (List.mem_of_getElem? hq)
    | node kids =>
      cases rest with
      | nil => simp [checkTree] at h
      | cons v rest =>
        cases rest with
        | nil => simp [checkTree] at h
        | cons w ws =>
          simp only [checkTree,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
            beq_iff_eq] at h
          have hlabel : ∀ x ∈ p.labels, x.2<n := h.1.1
          apply encodedSearch_false_of_active
          rw [← shiftedActiveChoices_eq n diff rules ht cap choices p v (w::ws) hlabel (hchoices p v),
            ← fastActiveChoices_eq,
            h.1.2]
          intro a ha
          obtain ⟨c,hc,he⟩ := List.mem_map.mp ha
          subst a
          exact ih _ _ _ (h.2 c hc)

end E34C
