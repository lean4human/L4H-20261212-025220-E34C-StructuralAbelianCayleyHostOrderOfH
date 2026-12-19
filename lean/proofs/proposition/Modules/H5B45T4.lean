import H5B45T4Tree12Bundle

namespace E34C.High1x5
open H5B45T4Defs
theorem H5B45T4 : verify [1, 2, 4, 8, 7] = false := by
  change encodedSearch all diff 19 choices p0 rest0 = false
  rw [step1,step2,step3,step4,step5]
  change encodedSearch all diff 19 choices state195 [some (1, 4), some (1, 0), some (1, 1), some (1, 2), some (1, 3), some (2, 4), some (2, 0), some (2, 1), some (2, 2), some (2, 3)] = false
  exact tree195
end E34C.High1x5
