import MinEmbedding

namespace E34C

def ValidCode (n : ℕ) (diff : ℕ → ℕ → ℕ) (g : ℕ → ℕ) : Prop :=
  (∀ a : Fin n, g a < n) ∧
  (∀ a b : Fin n, g a = g b → a = b) ∧
  ∀ a b : Fin n, g (diff a b) = diff (g a) (g b)

instance validCodeDecidable (n : ℕ) (diff : ℕ → ℕ → ℕ) (g : ℕ → ℕ) :
    Decidable (ValidCode n diff g) := by
  unfold ValidCode
  infer_instance

theorem equiv_of_code {A : Type} [AddCommGroup A] [Finite A]
    (n : ℕ) (label : A → ℕ) (decode : ℕ → A)
    (hlabel : Function.Injective label)
    (hbound : ∀ a, label a < n)
    (hdecode : ∀ a : Fin n, label (decode a) = a)
    (diff : ℕ → ℕ → ℕ) (hdiff : ∀ a b : A, diff (label a) (label b) = label (a-b))
    (g : ℕ → ℕ) (hg : ValidCode n diff g) :
    ∃ e : A ≃+ A, ∀ a, g (label a) = label (e a) := by
  classical
  let f : A → A := fun a => decode (g (label a))
  have hf (a : A) : label (f a) = g (label a) :=
    hdecode ⟨g (label a),hg.1 ⟨label a,hbound a⟩⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have he := congrArg label hab
    rw [hf,hf] at he
    exact hlabel (congrArg Fin.val (hg.2.1 ⟨label a,hbound a⟩ ⟨label b,hbound b⟩ he))
  have hsub (a b : A) : f (a-b) = f a - f b := by
    apply hlabel
    rw [hf,← hdiff a b,← hdiff (f a) (f b),hf,hf]
    exact hg.2.2 ⟨label a,hbound a⟩ ⟨label b,hbound b⟩
  have hzero : f 0 = 0 := by simpa using hsub 0 0
  have hneg (a : A) : f (-a) = -f a := by simpa [hzero] using hsub 0 a
  have hadd (a b : A) : f (a+b) = f a + f b := by
    rw [← sub_neg_eq_add, hsub,hneg,sub_neg_eq_add]
  let e : A ≃+ A :=
    { Equiv.ofBijective f ⟨hinj,Finite.surjective_of_injective hinj⟩ with map_add' := hadd }
  exact ⟨e,fun a => (hf a).symm⟩

def listCode (l : List ℕ) (a : ℕ) : ℕ := l[a]?.getD 0

end E34C
