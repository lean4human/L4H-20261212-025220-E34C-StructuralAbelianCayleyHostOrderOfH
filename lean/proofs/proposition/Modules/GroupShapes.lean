import Classify

namespace E34C

def factorCons (a : ℕ) (l : List ℕ) : FactorGroup (a::l) ≃+ ZMod a × FactorGroup l :=
  { (Fin.consEquiv fun i : Fin (a::l).length => ZMod ((a::l).get i)).symm with
    map_add' := by intros; rfl }

def factorCongr {l r : List ℕ} (a : ℕ)
    (e : FactorGroup l ≃+ FactorGroup r) : FactorGroup (a::l) ≃+ FactorGroup (a::r) :=
  (factorCons a l).trans (((AddEquiv.refl _).prodCongr e).trans (factorCons a r).symm)

def factorSwap (a b : ℕ) (l : List ℕ) : FactorGroup (a::b::l) ≃+ FactorGroup (b::a::l) :=
  (factorCons a (b::l)).trans
    (((AddEquiv.refl _).prodCongr (factorCons b l)).trans
    (AddEquiv.prodAssoc.symm.trans
    (((AddEquiv.prodComm).prodCongr (AddEquiv.refl _)).trans
    (AddEquiv.prodAssoc.trans
    (((AddEquiv.refl _).prodCongr (factorCons a l).symm).trans (factorCons b (a::l)).symm)))))

theorem factorPerm {l r : List ℕ} (h : l.Perm r) :
    Nonempty (FactorGroup l ≃+ FactorGroup r) := by
  induction h with
  | nil => exact ⟨AddEquiv.refl _⟩
  | cons a h ih =>
    obtain ⟨e⟩ := ih
    exact ⟨factorCongr a e⟩
  | swap a b l => exact ⟨factorSwap b a l⟩
  | trans h₁ h₂ ih₁ ih₂ =>
    obtain ⟨e₁⟩ := ih₁
    obtain ⟨e₂⟩ := ih₂
    exact ⟨e₁.trans e₂⟩

def factorMerge (a b : ℕ) (l : List ℕ) (h : a.Coprime b) :
    FactorGroup (a::b::l) ≃+ FactorGroup (a*b::l) :=
  (factorCons a (b::l)).trans
    (((AddEquiv.refl _).prodCongr (factorCons b l)).trans
    (AddEquiv.prodAssoc.symm.trans
    ((((ZMod.chineseRemainder h).toAddEquiv.symm).prodCongr (AddEquiv.refl _)).trans
    (factorCons (a*b) l).symm)))

theorem factorNonemptyTrans {l m r : List ℕ} :
    Nonempty (FactorGroup l ≃+ FactorGroup m) →
    Nonempty (FactorGroup m ≃+ FactorGroup r) →
    Nonempty (FactorGroup l ≃+ FactorGroup r) := by
  rintro ⟨e⟩ ⟨f⟩
  exact ⟨e.trans f⟩

theorem factorNonemptySymm {l r : List ℕ} :
    Nonempty (FactorGroup l ≃+ FactorGroup r) →
    Nonempty (FactorGroup r ≃+ FactorGroup l) := by
  rintro ⟨e⟩
  exact ⟨e.symm⟩

end E34C
