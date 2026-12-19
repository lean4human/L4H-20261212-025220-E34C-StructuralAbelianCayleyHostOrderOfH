import Reflect
import MaskConnection

namespace E34C

structure MaskPartial (A : Type) where
  labels : List (Vertex × A)
  positive : ℕ
  negative : ℕ

def encodePartial {A : Type} (label : A → ℕ) (p : Partial A) : MaskPartial A :=
  ⟨p.labels, maskOf label p.positive, maskOf label p.negative⟩

def extendMask {A : Type} [AddCommGroup A] (label : A → ℕ)
    (p : MaskPartial A) (v : Vertex) (a : A) : MaskPartial A :=
  let update := fun (w,b) (pq : ℕ × ℕ) =>
    let bits := 2^(label (a-b)) ||| 2^(label (b-a))
    if E34CModel.hAdj v w then (bits ||| pq.1, pq.2)
    else (pq.1, bits ||| pq.2)
  let (pp,qq) := p.labels.foldr update (p.positive,p.negative)
  ⟨(v,a)::p.labels, pp, qq⟩

theorem maskOf_append {A : Type} (label : A → ℕ) (l r : List A) :
    maskOf label (l++r) = maskOf label l ||| maskOf label r := by
  induction l with
  | nil => simp [maskOf]
  | cons a l ih => simp [maskOf, ih, Nat.or_assoc]

theorem encode_extend {A : Type} [AddCommGroup A] (label : A → ℕ)
    (p : Partial A) (v : Vertex) (a : A) :
    extendMask label (encodePartial label p) v a = encodePartial label (extend p v a) := by
  cases p with
  | mk l pp qq =>
    simp only [extendMask, encodePartial, extend]
    induction l with
    | nil => rfl
    | cons w l ih =>
      obtain ⟨w,b⟩ := w
      simp only [List.foldr_cons, List.flatMap_cons, maskOf_append]
      split
      · simp_all [maskOf, Nat.or_assoc, maskOf_append]
      · simp_all [maskOf, Nat.or_assoc, maskOf_append]

def goodMask {A : Type} (p : MaskPartial A) : Bool :=
  (p.positive &&& p.negative) == 0

theorem goodMask_of_restricts {A : Type} [AddCommGroup A]
    (label : A → ℕ) (hinj : Function.Injective label)
    (p : Partial A) (S : Set A) (f : Vertex → A) (hp : Restricts p S f) :
    goodMask (encodePartial label p) = true := by
  simp only [goodMask, encodePartial, beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff]
  by_cases h : (maskOf label p.positive).testBit i = true
  · right
    apply Bool.eq_false_iff.mpr
    intro h'
    obtain ⟨a,ha,hea⟩ := (maskOf_testBit _ _ _).mp h
    obtain ⟨b,hb,heb⟩ := (maskOf_testBit _ _ _).mp h'
    have he := hinj (hea.trans heb.symm)
    exact hp.2.2 b hb (he ▸ hp.2.1 a ha)
  · exact Or.inl (Bool.eq_false_iff.mpr h)

def maskSearch {A : Type} [AddCommGroup A] [DecidableEq A]
    (label : A → ℕ) (choices : Vertex → List A) (p : MaskPartial A) : List Vertex → Bool
  | [] => true
  | v :: vs =>
    (choices v).any fun a =>
      !p.labels.any (fun x => x.2 == a) &&
      (let p' := extendMask label p v a
       goodMask p' && maskSearch label choices p' vs)

theorem maskSearch_complete {A : Type} [AddCommGroup A] [DecidableEq A]
    (label : A → ℕ) (hlabel : Function.Injective label)
    (choices : Vertex → List A) (S : Set A)
    (hs : ∀ x ∈ S, -x ∈ S) (f : Vertex → A)
    (hinj : Function.Injective f)
    (hf : ∀ u v, u ≠ v → (E34CModel.hAdj u v ↔ f u - f v ∈ S))
    (vs : List Vertex) (p : Partial A)
    (hp : Restricts p S f)
    (hvs : vs.Nodup)
    (hdisj : ∀ v ∈ vs, ∀ w b, (w,b) ∈ p.labels → v ≠ w)
    (hchoices : ∀ v ∈ vs, f v ∈ choices v) :
    maskSearch label choices (encodePartial label p) vs = true := by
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
    simp only [maskSearch, List.any_eq_true]
    refine ⟨f v, hchoices v (by simp), ?_⟩
    rw [encode_extend]
    change fresh p (f v) && (goodMask (encodePartial label (extend p v (f v))) &&
      maskSearch label choices (encodePartial label (extend p v (f v))) vs) = true
    simp only [hfresh, goodMask_of_restricts label hlabel _ _ _ hnext, Bool.true_and]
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
