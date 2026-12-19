import Split
import Mathlib.Data.ZMod.Basic

open E34C

namespace E34C.Z24

def vs : List (ZMod 24) := (List.range 24).map fun x => x
def check := checkConnection vs ZMod.val

theorem all_mem : ∀ a : ZMod 24, a ∈ vs := by decide
theorem nodup : vs.Nodup := by decide
theorem reps : connectionReps vs ZMod.val = [1,2,3,4,5,6,7,8,9,10,11,12] := by decide

end E34C.Z24
