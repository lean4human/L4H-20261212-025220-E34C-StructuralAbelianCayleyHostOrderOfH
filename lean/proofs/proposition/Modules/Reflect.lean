import Core

namespace E34C

structure Partial (A : Type) where
  labels : List (Vertex × A)
  positive : List A
  negative : List A

def initialPartial (A : Type) : Partial A := ⟨[], [], []⟩

def extend {A : Type} [AddCommGroup A] (p : Partial A)
    (v : Vertex) (a : A) : Partial A :=
  let positives := p.labels.flatMap fun (w, b) =>
    if E34CModel.hAdj v w then [a-b, b-a] else []
  let negatives := p.labels.flatMap fun (w, b) =>
    if E34CModel.hAdj v w then [] else [a-b, b-a]
  ⟨(v,a) :: p.labels, positives ++ p.positive, negatives ++ p.negative⟩

def good {A : Type} [DecidableEq A] (p : Partial A) : Bool :=
  !p.positive.any (fun a => p.negative.contains a)

def fresh {A : Type} [DecidableEq A] (p : Partial A) (a : A) : Bool :=
  !p.labels.any (fun x => x.2 == a)

def search {A : Type} [AddCommGroup A] [DecidableEq A]
    (choices : Vertex → List A) (p : Partial A) : List Vertex → Bool
  | [] => true
  | v :: vs =>
    (choices v).any fun a =>
      fresh p a && good (extend p v a) && search choices (extend p v a) vs

def Restricts {A : Type} [AddCommGroup A] (p : Partial A)
    (S : Set A) (f : Vertex → A) : Prop :=
  (∀ v a, (v,a) ∈ p.labels → a = f v) ∧
  (∀ a ∈ p.positive, a ∈ S) ∧
  (∀ a ∈ p.negative, a ∉ S)

theorem extend_restricts {A : Type} [AddCommGroup A] (S : Set A)
    (hs : ∀ x ∈ S, -x ∈ S) (f : Vertex → A)
    (hf : ∀ u v, u ≠ v → (E34CModel.hAdj u v ↔ f u - f v ∈ S))
    (p : Partial A) (hp : Restricts p S f) (v : Vertex)
    (hv : ∀ w b, (w,b) ∈ p.labels → v ≠ w) :
    Restricts (extend p v (f v)) S f := by
  rcases hp with ⟨hl, hp, hn⟩
  refine ⟨?_, ?_, ?_⟩
  · intro w b hw
    change (w,b) ∈ (v,f v) :: p.labels at hw
    rcases List.mem_cons.mp hw with h | h
    · cases h
      rfl
    · exact hl _ _ h
  · intro a ha
    simp only [extend, List.mem_append] at ha
    rcases ha with h | h
    · obtain ⟨⟨w,b⟩, hw, hab⟩ := List.mem_flatMap.mp h
      split at hab
      next hAdj =>
        have hb := hl w b hw
        have hm := (hf v w (hv w b hw)).mp hAdj
        rw [hb] at hab
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
        rcases hab with rfl | rfl
        · exact hm
        · rw [← neg_sub]
          exact hs _ hm
      next => simp at hab
    · exact hp _ h
  · intro a ha
    simp only [extend, List.mem_append] at ha
    rcases ha with h | h
    · obtain ⟨⟨w,b⟩, hw, hab⟩ := List.mem_flatMap.mp h
      split at hab
      next => simp at hab
      next hAdj =>
        have hb := hl w b hw
        have hm : f v - f w ∉ S := fun hh => hAdj ((hf v w (hv w b hw)).mpr hh)
        rw [hb] at hab
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
        rcases hab with rfl | rfl
        · exact hm
        · intro hh
          apply hm
          rw [← neg_sub]
          exact hs _ hh
    · exact hn _ h

theorem good_of_restricts {A : Type} [AddCommGroup A] [DecidableEq A]
    (p : Partial A) (S : Set A) (f : Vertex → A) (hp : Restricts p S f) :
    good p = true := by
  simp only [good, Bool.not_eq_true', List.any_eq_false, List.contains_eq_mem]
  intro a ha
  simpa using fun h : a ∈ p.negative => hp.2.2 a h (hp.2.1 a ha)

theorem search_complete {A : Type} [AddCommGroup A] [DecidableEq A]
    (choices : Vertex → List A) (S : Set A)
    (hs : ∀ x ∈ S, -x ∈ S) (f : Vertex → A)
    (hinj : Function.Injective f)
    (hf : ∀ u v, u ≠ v → (E34CModel.hAdj u v ↔ f u - f v ∈ S))
    (vs : List Vertex) (p : Partial A)
    (hp : Restricts p S f)
    (hvs : vs.Nodup)
    (hdisj : ∀ v ∈ vs, ∀ w b, (w,b) ∈ p.labels → v ≠ w)
    (hchoices : ∀ v ∈ vs, f v ∈ choices v) :
    search choices p vs = true := by
  induction vs generalizing p with
  | nil => rfl
  | cons v vs ih =>
    have hv : ∀ w b, (w,b) ∈ p.labels → v ≠ w :=
      hdisj v (by simp)
    have hnext := extend_restricts S hs f hf p hp v hv
    have hfresh : fresh p (f v) = true := by
      simp only [fresh, Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
      intro x hx
      obtain ⟨w,b⟩ := x
      simp only
      intro h
      exact hv w b hx (hinj ((hp.1 w b hx).symm.trans h).symm)
    simp only [search, List.any_eq_true]
    refine ⟨f v, hchoices v (by simp), ?_⟩
    simp only [Bool.and_eq_true, hfresh, good_of_restricts _ _ _ hnext, true_and]
    apply ih _ hnext (List.nodup_cons.mp hvs).2
    · intro w hw w' b hb
      change (w',b) ∈ (v,f v) :: p.labels at hb
      rcases List.mem_cons.mp hb with h | h
      · cases h
        exact fun he => (List.nodup_cons.mp hvs).1 (he ▸ hw)
      · exact hdisj w (by simp [hw]) w' b h
    · intro w hw
      exact hchoices w (by simp [hw])

end E34C
