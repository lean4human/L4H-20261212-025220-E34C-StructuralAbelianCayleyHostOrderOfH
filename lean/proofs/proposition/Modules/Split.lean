import Bounded

namespace E34C

def scan {A : Type} (check : List A → Bool) (pre rest : List A) : Bool :=
  (subsets rest).any fun t => check (pre ++ t)

theorem scan_cons {A : Type} (check : List A → Bool) (p r : List A) (a : A) :
    scan check p (a :: r) = (scan check p r || scan check (p ++ [a]) r) := by
  simp [scan, subsets, List.any_append, List.any_map, List.append_assoc, Function.comp_def]

end E34C
