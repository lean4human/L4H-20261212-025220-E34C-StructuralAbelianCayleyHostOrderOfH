import Z24Base

open E34C
namespace E34C.Z24
theorem chunk0 : scan check [] [9,10,11,12] = false := by decide
theorem chunk1 : scan check [1] [9,10,11,12] = false := by decide
theorem chunk2 : scan check [2] [9,10,11,12] = false := by decide
theorem chunk3 : scan check [1,2] [9,10,11,12] = false := by decide
theorem chunk4 : scan check [3] [9,10,11,12] = false := by decide
theorem chunk5 : scan check [1,3] [9,10,11,12] = false := by decide
theorem chunk6 : scan check [2,3] [9,10,11,12] = false := by decide
theorem chunk7 : scan check [1,2,3] [9,10,11,12] = false := by decide
theorem chunk8 : scan check [4] [9,10,11,12] = false := by decide
theorem chunk9 : scan check [1,4] [9,10,11,12] = false := by decide
theorem chunk10 : scan check [2,4] [9,10,11,12] = false := by decide
theorem chunk11 : scan check [1,2,4] [9,10,11,12] = false := by decide
theorem chunk12 : scan check [3,4] [9,10,11,12] = false := by decide
theorem chunk13 : scan check [1,3,4] [9,10,11,12] = false := by decide
theorem chunk14 : scan check [2,3,4] [9,10,11,12] = false := by decide
theorem chunk15 : scan check [1,2,3,4] [9,10,11,12] = false := by decide
end E34C.Z24

open E34C
namespace E34C.Z24
theorem chunk16 : scan check [5] [9,10,11,12] = false := by decide
theorem chunk17 : scan check [1,5] [9,10,11,12] = false := by decide
theorem chunk18 : scan check [2,5] [9,10,11,12] = false := by decide
theorem chunk19 : scan check [1,2,5] [9,10,11,12] = false := by decide
theorem chunk20 : scan check [3,5] [9,10,11,12] = false := by decide
theorem chunk21 : scan check [1,3,5] [9,10,11,12] = false := by decide
theorem chunk22 : scan check [2,3,5] [9,10,11,12] = false := by decide
theorem chunk23 : scan check [1,2,3,5] [9,10,11,12] = false := by decide
theorem chunk24 : scan check [4,5] [9,10,11,12] = false := by decide
theorem chunk25 : scan check [1,4,5] [9,10,11,12] = false := by decide
theorem chunk26 : scan check [2,4,5] [9,10,11,12] = false := by decide
theorem chunk27 : scan check [1,2,4,5] [9,10,11,12] = false := by decide
theorem chunk28 : scan check [3,4,5] [9,10,11,12] = false := by decide
theorem chunk29 : scan check [1,3,4,5] [9,10,11,12] = false := by decide
theorem chunk30 : scan check [2,3,4,5] [9,10,11,12] = false := by decide
theorem chunk31 : scan check [1,2,3,4,5] [9,10,11,12] = false := by decide
end E34C.Z24
