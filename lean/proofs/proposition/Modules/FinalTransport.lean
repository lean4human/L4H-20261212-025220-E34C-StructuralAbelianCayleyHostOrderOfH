import MixedGroup
import BinaryFlag

namespace E34C

def mixedCons (a : ℕ) (l : List ℕ) : MixedGroup (a::l) ≃+ ZMod a × MixedGroup l :=
  { (Fin.consEquiv fun i : Fin (a::l).length => ZMod ((a::l).get i)).symm with
    map_add' := by intros; rfl }

def factorSingle (n : ℕ) : MixedGroup [n] ≃+ ZMod n where
  toFun f := f 0
  invFun x i := Fin.cases x (fun j => Fin.elim0 j) i
  left_inv f := by
    funext i
    exact Fin.cases rfl (fun j => Fin.elim0 j) i
  right_inv _ := rfl
  map_add' _ _ := rfl

def factorTwos (r : ℕ) : MixedGroup (List.replicate r 2) ≃+ Binary r := by
  let e : MixedGroup (List.replicate r 2) ≃+
      (Fin (List.replicate r 2).length → ZMod 2) :=
    AddEquiv.piCongrRight fun i => by
      have h : (List.replicate r 2).get i = 2 := by simp
      rw [h]
  let g : Fin (List.replicate r 2).length ≃ Fin r := finCongr (by simp)
  let e' : (Fin (List.replicate r 2).length → ZMod 2) ≃+ Binary r :=
    { Equiv.piCongrLeft' (fun _ => ZMod 2) g with map_add' := by intros; rfl }
  exact e.trans e'

def highElementaryEquiv : MixedGroup [2,2,2,2,2] ≃+ ZMod 1 × Binary 5 :=
  (factorTwos 5).trans AddEquiv.uniqueProd.symm

def highMixedEquiv : MixedGroup [4,2,2,2] ≃+ ZMod 4 × Binary 3 :=
  (mixedCons 4 [2,2,2]).trans ((AddEquiv.refl _).prodCongr (factorTwos 3))

end E34C
