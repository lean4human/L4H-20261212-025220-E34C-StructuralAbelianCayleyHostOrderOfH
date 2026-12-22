import H5B46T4Tree0Bundle

namespace E34C.High1x5
open H5B46T4Defs
theorem H5B46T4 : verify [1, 2, 4, 8, 15] = false := by
  change encodedSearch all diff 19 choices p0 rest0 = false
  rw [step1,step2,step3,step4,step5]
  change encodedSearch all diff 19 choices state16 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree16
end E34C.High1x5
